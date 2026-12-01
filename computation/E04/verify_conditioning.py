"""Independently enumerate labelled trees and weight permutations for the E04 tests.

    python3 -B verify_conditioning.py

Only the two functions under test are imported from the research implementation.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import factorial, isclose, log2, prod

from conditional_balance import analyze as single
from robust_balance import analyze as partial


def graft(tree, leaf):
    yield (leaf, tree)
    if isinstance(tree, tuple):
        for side in (0, 1):
            for child in graft(tree[side], leaf):
                yield (child, tree[1-side])


def attributes(tree, n):
    depths = [0] * n
    clades, factors = set(), []

    def walk(node, depth):
        if isinstance(node, int):
            ids = frozenset([node])
            depths[node-1] = depth
        else:
            ids = walk(node[0], depth+1) | walk(node[1], depth+1)
            factors.append(len(ids)-1)
        clades.add(ids)
        return ids

    assert len(walk(tree, 0)) == n
    return tuple(depths), frozenset(clades), factorial(n-1) // prod(factors)


@cache
def universe(n):
    trees = [1]
    for i in range(2, n+1):
        trees = [child for tree in trees for child in graft(tree, i)]
    return [(tree, *attributes(tree, n)) for tree in trees]


def valid(clades, obs):
    triples, must, banned = obs
    return (all(frozenset(c) in clades for c in must)
            and all(frozenset(c) not in clades for c in banned)
            and all(any(x in c and y in c and z not in c for c in clades)
                    for x,y,z in triples))


def tail(counts, d, high):
    return F(sum(c for x,c in counts.items() if (x <= d if high else x >= d)),
             sum(counts.values()))


def path(w, d):
    return sum(x*y for x,y in zip(w,d))


@cache
def perm_law(w, sorted_depths):
    return Counter(path(p, sorted_depths) for p in permutations(w))


def reference(data, shape_data, w, model, high):
    shape = Counter()
    for _, ds, _, histories in shape_data:
        shape[sum(ds)] += histories if model == "yule" else 1
    scores = {}
    for tree, ds, clusters, _ in data:
        d, s = path(w, ds), sum(ds)
        a = tail(perm_law(w, tuple(sorted(ds))), d, high)
        t = tail(shape, s, high)
        e = (F(s, len(w)) - F(d, sum(w))) * (1 if high else -1)
        # Probability that at least one of two independent uniform draws is
        # below the observed common cutoff.
        cutoff = min(a, t)
        combined = 2*cutoff - cutoff*cutoff
        scores[clusters] = {"weighted_depth": d, "shape_p": t, "placement_p": a,
                            "joint_p": combined, "effect_in_test_direction": e}
    return scores


def check_superuniform(masses):
    cumulative, total = 0, sum(masses.values())
    for p, frequency in sorted(masses.items()):
        cumulative += frequency
        assert F(cumulative, total) <= p


def check_single():
    comparisons = 0
    for w in ((1,3), (1,1,1,1), (1,1,2,5), (1,2,3,4,6)):
        data = universe(len(w))
        for model in ("pda","yule"):
            pooled = Counter()
            for _, ds, _, histories in data:
                pooled[path(w, ds)] += histories if model == "yule" else 1
            for high in (True, False):
                ref = reference(data, data, w, model, high)
                pvalues = {key: Counter() for key in ("joint_p", "shape_p", "placement_p", "pooled_J_p")}
                for tree, ds, clusters, histories in data:
                    comparisons += 1
                    report = single(tree,w,model,"high" if high else "low")
                    row = ref[clusters]
                    for key in ("joint_p","shape_p","placement_p"):
                        assert report[key] == row[key]
                    d = row["weighted_depth"]
                    assert report["D"] == d and report["S"] == sum(ds)
                    assert report["pooled_J_p"] == tail(pooled,d,high)
                    residual = F(d,sum(w)) - F(sum(ds),len(w))
                    assert report["placement_bits"] == residual
                    entropy = sum((i/sum(w))*log2(sum(w)/i) for i in w)
                    divergence = sum((i/sum(w))*log2((i/sum(w))*2**h) for i,h in zip(w,ds))
                    assert isclose(report["topology_bits_approx"] + report["abundance_bits_approx"]
                                   + float(residual), divergence, abs_tol=1e-12)
                    assert isclose(report["J_approx"], entropy/(d/sum(w)), abs_tol=1e-12)
                    for key,law in (("global_range_position", pooled),
                                    ("fixed_tree_range_position", perm_law(w,tuple(sorted(ds))))):
                        # C cancels from (C/D - C/maxD)/(C/minD - C/maxD).
                        lo,hi = F(1,max(law)),F(1,min(law))
                        expected = None if lo == hi else (F(1,d)-lo)/(hi-lo)
                        assert report[key] == expected
                    for key,dist in pvalues.items():
                        dist[report[key]] += histories if model == "yule" else 1
                for dist in pvalues.values():
                    check_superuniform(dist)
    return comparisons


def check_partial(w, obs, model, high, conditional, alpha=F(1,20), beta=F(0), delta=0):
    all_trees = universe(len(w))
    data = [b for b in all_trees if valid(b[2], obs)]
    report = partial(w, *obs, model=model, direction="high" if high else "low",
                     shape_reference="compatible" if conditional else "external",
                     alpha=alpha, coverage_error=beta, effect_threshold=delta)
    assert report["feasible"] == bool(data) and report["compatible_trees"] == len(data)
    if not data:
        assert "ranges" not in report
        return report
    rows = reference(data, data if conditional else all_trees, w, model, high)
    assert report["depth_profiles"] == len({tuple(sorted(ds)) for _,ds,_,_ in data})
    for key, bounds in report["ranges"].items():
        values = [r[key] for r in rows.values()]
        assert (bounds["min"], bounds["max"]) == (min(values), max(values))
        for which in ("min", "max"):
            _, clusters, _ = attributes(bounds[which+"_tree"],len(w))
            assert rows[clusters][key] == bounds[which]
    depth = report["ranges"]["weighted_depth"]
    assert (report["J"]["lower_denominator"], report["J"]["upper_denominator"]) == (depth["max"],depth["min"])
    assert report["J"]["lower_tree"] == depth["max_tree"] and report["J"]["upper_tree"] == depth["min_tree"]
    p_max = max(v["placement_p"] for v in rows.values())
    corrected = min(F(1),p_max+beta)
    e_min = min(v["effect_in_test_direction"] for v in rows.values())
    assert report["placement_p_with_coverage_correction"] == corrected
    assert report["placement_significant_in_all_trees"] == (p_max<=alpha)
    assert report["robust_directed_placement_with_coverage_correction"] == (corrected<=alpha and e_min>delta)
    if conditional:
        assert report["ranges"]["shape_p"]["max"] == 1
    return report


def main():
    comparisons = check_single()
    nobs = 0
    for w,obs in (
        ((1,1), ([],[],[])),
        ((4,2,2,1), ([(1,2,3)],[],[])),
        ((1,3,4,5,2), ([],[[1,3]],[[2,4]])),
        ((1,7,6,4), ([(1,2,3),(1,3,2)],[],[])),
    ):
        for high in (True,False):
            for model in ("pda","yule"):
                for conditional in (True,False):
                    check_partial(w,obs,model,high,conditional,beta=F(1,7))
                    nobs += 1

    # The observed polytomy has exactly three refinements. Generate all 10,395
    # labelled trees anyway and filter by its four required descendant sets.
    obs = ([],[(2,3,4,5,6,7),(3,4,5,6,7),(5,6,7),(6,7)],[])
    scenarios = [
        ((6,7,4,5,3,1,2), F(1,420),F(1,140),F(17,28)),
        ((5,6,2,7,4,1,3), F(17,360),F(317,2520),F(11,28)),
        ((6,7,2,4,5,1,3), F(1,60),F(5,84),F(4,7)),
    ]
    for w,p_lo,p_hi,e_min in scenarios:
        result = check_partial(w,obs,"pda",True,True)
        assert result["compatible_trees"] == 3
        assert result["ranges"]["effect_in_test_direction"]["min"] == e_min
        bounds = result["ranges"]["placement_p"]
        assert (bounds["min"],bounds["max"]) == (p_lo,p_hi)
    w = scenarios[0][0]
    # A 0.05 coverage-error budget removes significance even though all
    # individual tests reject at 0.05; the effect threshold is strictly exceeded.
    assert not check_partial(w,obs,"yule",True,False,beta=F(1,20))["robust_directed_placement_with_coverage_correction"]
    assert not check_partial(w,obs,"pda",True,True,delta=F(17,28))["robust_directed_placement_with_coverage_correction"]
    print(f"PASS: {comparisons} complete-tree analyses; joint and marginal p-values "
          "superuniform at all attainable thresholds under both nulls.")
    print(f"PASS: {nobs} partial-tree/model/direction/reference cases, plus three "
          "seven-leaf abundance orders, coverage correction and strict effect threshold.")


if __name__ == "__main__":
    main()
