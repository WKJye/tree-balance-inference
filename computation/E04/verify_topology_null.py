"""Independent checks via PDA edge insertions and Yule pair-merging histories."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod
from random import Random

from profile_bounds import profile_bounds
from topology_null import distribution, moments


def insertions(tree, new):
    yield tree, new
    if isinstance(tree, tuple):
        left, right = tree
        for new_left in insertions(left, new):
            yield new_left, right
        for new_right in insertions(right, new):
            yield left, new_right


def depth(tree, weights, level=0):
    if isinstance(tree, int):
        return weights[tree] * level
    return sum(depth(child, weights, level + 1) for child in tree)


def exhaustive(weights, model):
    n = len(weights)
    out = Counter()
    if model == "pda":
        trees = [0]
        for label in range(1, n):
            trees = [new for old in trees for new in insertions(old, label)]
        for tree in trees:
            out[depth(tree, weights)] += 1
        normalizer = prod(range(1, 2*n-2, 2))
    else:
        def coalesce(lineages, cost):
            if len(lineages) == 1:
                out[cost] += 1
                return
            for i, j in combinations(range(len(lineages)), 2):
                merged = lineages[i] + lineages[j]
                rest = [w for k, w in enumerate(lineages) if k != i and k != j]
                coalesce(rest + [merged], cost + merged)

        coalesce(list(weights), 0)
        normalizer = prod(comb(k, 2) for k in range(2, n+1))
    assert sum(out.values()) == normalizer
    return {d: Fraction(c, normalizer) for d, c in out.items()}, normalizer


def describe(tree):
    """Clades, depth histogram, labelled leaf depths and ranked-history count."""
    levels = {}
    clades = set()
    subtree_factors = []

    def visit(node, depth):
        if isinstance(node, int):
            group = frozenset([node])
            levels[node] = depth
        else:
            group = visit(node[0], depth + 1) | visit(node[1], depth + 1)
            subtree_factors.append(len(group) - 1)
        clades.add(group)
        return group

    visit(tree, 0)
    hist = Counter(levels.values())
    profile = tuple(hist[i] for i in range(max(hist) + 1))
    histories = factorial(len(levels) - 1) // prod(subtree_factors)
    return clades, profile, levels, histories


def check_profiles():
    rng = Random(2604)
    cases = tree_comparisons = 0
    for n in range(2, 7):
        labels = list(range(1, n + 1))
        weights = [Fraction(1 + (i * 7) % 12, 2 + i % 3) for i in labels]
        trees = [1]
        for label in labels[1:]:
            trees = [new for tree in trees for new in insertions(tree, label)]
        data = [describe(tree) for tree in trees]
        queries = [([],[],[]), ([],[labels],[]), ([],[],[[1]])]
        if n >= 3:
            queries += [([(1,2,3)],[],[]), ([(1,2,3),(1,3,2)],[],[]),
                        ([],[[1,2],[2,3]],[])]
            for _ in range(8):
                groups = [rng.sample(labels, rng.randint(1,n)) for _ in range(2)]
                queries.append(([rng.sample(labels,3)], groups[:1], groups[1:]))
        for triples, required, forbidden in queries:
            cases += 1
            tree_comparisons += len(trees)
            must, ban = set(map(frozenset, required)), set(map(frozenset, forbidden))

            def compatible(clades):
                return must <= clades and not ban & clades and all(
                    any(a in c and b in c and z not in c for c in clades)
                    for a, b, z in triples)

            reference = {}
            for clades, histogram, levels, histories in data:
                if compatible(clades):
                    d = sum(levels[i] * weights[i-1] for i in labels)
                    count, ranking, lo, hi = reference.get(histogram, (0, 0, d, d))
                    reference[histogram] = (count + 1, ranking + histories, min(d, lo), max(d, hi))
            observed = profile_bounds(weights, triples, required, forbidden)
            assert observed.keys() == reference.keys()
            for histogram, row in observed.items():
                assert (row.pda_count,row.yule_histories,row.min_depth,row.max_depth) == reference[histogram]
                for tree, target in ((row.min_tree,row.min_depth), (row.max_tree,row.max_depth)):
                    clades, h, levels, _ = describe(tree)
                    assert compatible(clades) and h == histogram
                    assert target == sum(levels[i] * weights[i-1] for i in labels)
    print(f"PASS: profile bounds, counts, ranked histories and witnesses in {cases} "
          f"observation sets ({tree_comparisons} tree/observation comparisons).")


def main():
    cases = [(1, 2), (1, 2, 3), (1, 1, 1, 1), (1, 1, 2, 4), (1, 2, 4, 7, 9),
             (1, 1, 2, 3, 4, 5), ("1/2", "3/4", 1, "1/2", 2, 1),
             (1, 1, 2, 2, 3, 3, 6)]
    counts = Counter()
    for raw in cases:
        weights = tuple(map(Fraction, raw))
        for model in ("pda", "yule"):
            actual = distribution(weights, model)
            reference, total = exhaustive(weights, model)
            assert actual == reference
            report = moments(weights, model)
            mean = sum(d * p for d, p in reference.items())
            variance = sum((d - mean) ** 2 * p for d, p in reference.items())
            assert mean == report["mean_D"] and variance == report["var_D"]
            assert variance == report["variance_between_shapes"] + report["variance_within_shapes"]
            assert all(v >= 0 for v in report.values())
            counts[model] += total
    colors = [1, 1, 1, 1]
    assert distribution(colors, "yule") == {8: Fraction(1, 3), 9: Fraction(2, 3)}
    assert distribution(colors, "pda") == {8: Fraction(1, 5), 9: Fraction(4, 5)}
    print(f"PASS: {len(cases)*2} exact PMFs and moments; {counts['pda']} PDA labelled trees "
          f"and {counts['yule']} equally weighted Yule histories.")
    check_profiles()


if __name__ == "__main__":
    main()
