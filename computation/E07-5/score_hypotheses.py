"""Exact size and power for four composite score nulls on a three-leaf star."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb, prod

from compare_assays import NAMES, P, compositions, scores


def randomized_cutoff(histogram, alpha):
    """High statistic rejects, with randomization at the discrete cutoff."""
    budget = alpha * sum(histogram.values())
    for statistic, weight in sorted(histogram.items(), reverse=True):
        if budget <= weight:
            return statistic, budget / weight
        budget -= weight
    raise ValueError("histogram must be nonempty and 0 < alpha <= 1")


def rejection(statistic, cutoff):
    threshold, chance = cutoff
    return chance if statistic == threshold else int(statistic > threshold)


def equal_leaf_bound(s):
    return s * (9 - s) / (27 - 27*s + 8*s*s)


def leaf_test_stratum(counts):
    root, *leaves = counts
    return (root, tuple(x > 0 for x in leaves)), sum(x*x for x in leaves)


def compare(n=24, alpha=Q(1,20)):
    # Root mass under the least favourable boundary for B* and J1c is 1/4.
    root_hist = {k: comb(n,k) * 3**(n-k) for k in range(n+1)}
    root_cutoff = randomized_cutoff(root_hist, alpha)
    strata = defaultdict(Counter)
    rows = []
    for counts in compositions(n, 4):
        remaining = n
        multiplicity = 1
        for count in counts:
            multiplicity *= comb(remaining, count)
            remaining -= count
        stratum, statistic = leaf_test_stratum(counts)
        # All rows have the same probability per ordered cell sequence in a
        # stratum when the population weights on its occupied leaves agree.
        strata[stratum][statistic] += multiplicity
        rows.append((counts, multiplicity, stratum, statistic))
        observed = scores(tuple(Q(k,n) for k in counts))[0]
        assert observed <= float(equal_leaf_bound(Q(n-counts[0],n))) + 1e-12
    cutoffs = {key: randomized_cutoff(hist, alpha) for key,hist in strata.items()}
    for key,hist in strata.items():
        assert sum(w*rejection(x,cutoffs[key]) for x,w in hist.items()) == alpha*sum(hist.values())

    print("root count cutoff, randomization:", root_cutoff[0], float(root_cutoff[1]))
    for case,p in enumerate(P):
        totals = [Q(0)] * 4
        for counts, multiplicity, stratum, statistic in rows:
            weight = Q(multiplicity * prod(w**k for w,k in zip(p,counts)), 20**n)
            root_rule = rejection(counts[0], root_cutoff)
            leaf_rule = rejection(statistic, cutoffs[stratum])
            for j,rule in enumerate((root_rule,leaf_rule,root_rule,leaf_rule)):
                totals[j] += weight * rule
        if case == 0:
            assert totals == [alpha]*4
        if p[1] == p[2] == p[3]:
            assert totals[1] == totals[3] == alpha
        print("case", case, *(f"{name} {float(x):.10f}" for name,x in zip(NAMES,totals)))


if __name__ == "__main__":
    compare()
