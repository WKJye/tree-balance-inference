"""Exact finite-sample power for two conditional tree-balance tests.

Run python3 power_study.py. All counts, null/alternative probabilities and
boundary rejection probabilities are exact Fractions. Decimal output is for
readability. The experiment enumerates all 10,395 unordered labelled binary
trees on seven leaves by a leaf-insertion recursion independent of the DPs.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import factorial, prod


def insert(tree, label):
    yield (tree, label)
    if isinstance(tree, tuple):
        left, right = tree
        for graft in insert(left, label):
            yield (graft, right)
        for graft in insert(right, label):
            yield (left, graft)


def trees(n):
    if n == 1:
        yield 0
        return
    for smaller in trees(n-1):
        yield from insert(smaller, n-1)


def summarize(tree, weights, depth=0):
    """Return canonical shape, Sackin depth sum and weighted depth sum."""
    if isinstance(tree, int):
        return "*", depth, weights[tree] * depth
    left, right = (summarize(child, weights, depth+1) for child in tree)
    children = sorted((left[0], right[0]))
    return "(" + "".join(children) + ")", left[1] + right[1], left[2] + right[2]


def enumerate_null(weights):
    histograms = defaultdict(Counter)
    for tree in trees(len(weights)):
        shape, sackin, d = summarize(tree, weights)
        histograms[shape, sackin][d] += 1
    expected = prod(range(1, 2*len(weights)-2, 2))
    assert sum(hist.total() for hist in histograms.values()) == expected
    for (_, sackin), hist in histograms.items():
        assert sum(d*c for d, c in hist.items()) * len(weights) == sum(weights) * sackin * hist.total()
    return histograms


def boundary_rule(counts, alpha, randomized):
    """Rejection probability at each statistic, small values first."""
    total = counts.total()
    budget = alpha * total
    rule = {}
    used = 0
    for value, count in sorted(counts.items()):
        if used + count <= budget:
            rule[value] = Fraction(1)
        elif used >= budget or not randomized:
            rule[value] = Fraction(0)
        else:
            rule[value] = (budget-used) / count
        used += count
    spent = sum(count*rule[value] for value, count in counts.items()) / total
    assert spent == alpha if randomized else spent <= alpha
    return rule


def study(weights, alpha, shape_factor, placement_factor, randomized, histograms):
    """Integrate both marginals, including independent boundary randomizations."""
    shapes, depths = Counter(), Counter()
    for (_, sackin), hist in histograms.items():
        shapes[sackin] += hist.total()
        depths.update(hist)
    shape_rule = boundary_rule(shapes, alpha, randomized)
    joint_rule = boundary_rule(depths, alpha, randomized)
    alpha_shape = alpha / 2
    alpha_place = (alpha - alpha_shape) / (1 - alpha_shape)
    shape_combined = boundary_rule(shapes, alpha_shape, randomized)
    largest_i = max(shapes)
    shape_weights = {
        key: hist.total() * shape_factor ** (largest_i-key[1])
        for key, hist in histograms.items()
    }
    shape_normalizer = sum(shape_weights.values())
    results = dict.fromkeys(("mean_I", "mean_residual", "shape", "placement", "joint_D", "union"), Fraction(0))
    total_prob = Fraction(0)
    for key, hist in histograms.items():
        _, sackin = key
        shape_prob = shape_weights[key] / shape_normalizer
        local = boundary_rule(hist, alpha, randomized)
        place_combined = boundary_rule(hist, alpha_place, randomized)
        largest_d = max(hist)
        tilted = {d: count * placement_factor ** (largest_d-d) for d, count in hist.items()}
        local_normalizer = sum(tilted.values())
        for d, count in tilted.items():
            prob = shape_prob * count / local_normalizer
            total_prob += prob
            results["mean_I"] += prob * sackin
            results["mean_residual"] += prob * (d - Fraction(sum(weights)*sackin, len(weights)))
            results["shape"] += prob * shape_rule[sackin]
            results["placement"] += prob * local[d]
            results["joint_D"] += prob * joint_rule[d]
            ps, pa = shape_combined[sackin], place_combined[d]
            results["union"] += prob * (ps + (1-ps)*pa)
    assert total_prob == 1
    if randomized and shape_factor == 1:
        assert results["shape"] == alpha
    if randomized and placement_factor == 1:
        assert results["placement"] == alpha
    if randomized and shape_factor == placement_factor == 1:
        assert results["joint_D"] == results["union"] == alpha
    if placement_factor == 1:
        assert results["mean_residual"] == 0
    return results


def cumulative_counts(values):
    """Inclusive left-tail counts, as exact numbers of permutations."""
    counts = Counter(values)
    running = 0
    distribution = {}
    for value in sorted(counts):
        running += counts[value]
        distribution[value] = running
    return distribution


def tree_depths(tree, depth=0):
    if isinstance(tree, int):
        return {tree: depth}
    left, right = tree
    return tree_depths(left, depth+1) | tree_depths(right, depth+1)


def uncertain_power(rows, rank_rows, outer):
    """Exact unconditional rejection rates on one common permutation orbit."""
    total = len(rows)
    regions = []
    for ranks in rank_rows:
        single = [20 * r <= total for r in ranks]
        regions.append((*single, all(single), 20 * outer[max(ranks)] <= total, any(single)))
    columns = list(zip(*regions))
    null_counts = tuple(sum(col) for col in columns)
    assert null_counts == (240, 238, 238, 112, 220, 384)
    print("Common orbit, counts (T1, T2, T3, all, outer, unadjusted any):", null_counts)
    for truth in (None, 0, 1, 2):
        if truth is None:
            label, masses = "Uniform", [1] * total
        else:
            label = f"T{truth+1} tilt"
            observed = [row[truth] for row in rows]
            lo, hi = min(observed), max(observed)
            # Multiplying (4/5)^D by 5^hi/4^lo yields integer masses.
            masses = [5**(hi-d) * 4**(d-lo) for d in observed]
        normalizer = sum(masses)
        probabilities = [Fraction(sum(m for m, keep in zip(masses, col) if keep), normalizer)
                         for col in columns]
        assert probabilities[3] <= probabilities[4]
        print(label, " ".join(f"{float(p):.6f}" for p in probabilities))


def uncertain_examples():
    """Exhaust common permutations on each of two families of three resolutions."""
    def refinements(a, b, c):
        return (((a, b), c), ((a, c), b), ((b, c), a))

    seven_labels = list(permutations(range(1,8)))
    m = len(seven_labels)
    first = [(1,(2,t)) for t in refinements(3, 4, (5,(6,7)))]
    second = refinements((1,2), (3,4), (5,(6,7)))
    studies = (
        (first, [("robust", (6,7,4,5,3,1,2), (36,12,26), 12),
                 ("threshold changes", (5,6,2,7,4,1,3), (552,238,634), 396),
                 ("outer-only rejection", (6,7,2,4,5,1,3), (84,166,300), 136)]),
        (second, [("sign changes", (4,5,6,7,1,2,3), (5040,192,1152), 5040)]),
    )
    for candidates, cases in studies:
        profiles = []
        for tree in candidates:
            locations = tree_depths(tree)
            profiles.append(tuple(locations[i] for i in range(1,8)))
        rows = [tuple(sum(a*b for a,b in zip(w,depths)) for depths in profiles)
                for w in seven_labels]
        cdfs = [cumulative_counts(column) for column in zip(*rows)]
        rank_rows = [tuple(cdf[d] for cdf,d in zip(cdfs,row)) for row in rows]
        outer = cumulative_counts(max(row) for row in rank_rows)
        for maximum, count in outer.items():
            assert count <= maximum
        if candidates is first:
            uncertain_power(rows, rank_rows, outer)
        for label, weights, expected_ranks, expected_outer in cases:
            index = seven_labels.index(weights)
            row, ranks = rows[index], rank_rows[index]
            residuals = [Fraction(d, sum(weights)) - Fraction(sum(depths), len(weights))
                         for d, depths in zip(row, profiles)]
            assert (ranks, outer[max(ranks)]) == (expected_ranks, expected_outer)
            pvalues = [str(Fraction(rank,m)) for rank in ranks]
            print(f"{label}: D={row}; R in [{min(residuals)}, {max(residuals)}]; "
                  f"p={pvalues}; outer p={Fraction(outer[max(ranks)],m)}.")


def main():
    weights = tuple(range(1, 8))
    alpha = Fraction(1, 20)
    histograms = enumerate_null(weights)
    depths, shape_counts = Counter(), Counter()
    for (_, i), hist in histograms.items():
        depths.update(hist)
        shape_counts[i] += hist.total()
    assert len(histograms) == 11
    assert shape_counts[max(shape_counts)] == factorial(len(weights)) // 2
    print(f"n={len(weights)}, labelled trees={depths.total()}, shapes={len(histograms)}, alpha={alpha}")
    mean_i = Fraction(sum(i * c for i, c in shape_counts.items()), depths.total())
    info_shape = sum(c * (i - mean_i)**2 for i, c in shape_counts.items()) / depths.total()
    mean_weight = Fraction(sum(weights), len(weights))
    info_placement = sum(c * (d - mean_weight*i)**2 for (_, i), hist in histograms.items()
                         for d, c in hist.items()) / depths.total()
    assert (info_shape, info_placement) == (Fraction(5444, 1089), Fraction(652, 11))
    print(f"Null information: shape {info_shape}, placement {info_placement}.")
    for randomized in (True, False):
        print("Randomized boundary" if randomized else "Inclusive-tail p <= alpha")
        print("r     q     E[I]      E[D-mean(w)I]  shape     placement  joint_D   union")
        for r, q in ((1, 1), (2, 1), (1, Fraction(5,4)), (2, Fraction(5,4))):
            row = study(weights, alpha, Fraction(r), Fraction(q), randomized, histograms)
            print(f"{str(r):5s} {str(q):5s} " + " ".join(f"{float(x):10.6f}" for x in row.values()))
    lo, hi = min(depths), max(depths)
    extreme = sum(c for d,c in depths.items() if 20 * lo * (hi-d) >= 19 * d * (hi-lo))
    print(f"D support endpoints {lo}, {hi}; P0(extrema-rescaled J >= 0.95) = "
          f"{extreme}/{depths.total()} = {float(Fraction(extreme,depths.total())):.6f}")
    uncertain_examples()


if __name__ == "__main__":
    main()
