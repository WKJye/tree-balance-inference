"""Fixed-tree conditional abundance tests. The parent array uses 1-based labels, root 0.

Examples (the weights follow node order):
  python3 assignment_null.py 0 0 0 1 2 3 4 --parents 0,1,2,1,2,3,3
  python3 assignment_null.py 2 4 1 7 2 3 --parents 0,1,1,1,2,2 --samples 999 --seed 17
"""
import argparse
import json
from collections import Counter, defaultdict
from decimal import Context, Decimal
from fractions import Fraction
from functools import cache
from math import factorial, gcd, lcm, prod
from random import Random


def rational_weights(weights):
    values = list(weights)
    if any(isinstance(w, (bool, float)) for w in values):
        raise ValueError("Use integers or exact decimal/fraction strings for weights.")
    return [Fraction(w) for w in values]


def positions_by_stratum(strata):
    groups = defaultdict(list)
    for i, group in enumerate(strata):
        groups[group].append(i)
    return list(groups.values())


def group_depth_counts(depths, weights):
    """Count labelled permutations by dot product, aggregating repeated slot values."""
    levels, items = Counter(depths), weights
    masses = Counter(weights)
    if len(levels) == 1 or len(masses) == 1:
        return Counter({sum(d*w for d, w in zip(depths, weights)): factorial(len(depths))})
    if prod(v+1 for v in masses.values()) < prod(v+1 for v in levels.values()):
        levels, items = masses, depths
    values, counts = zip(*levels.items())
    states = {(counts, Fraction(0)): 1}
    for item in items:
        following = defaultdict(int)
        for (remaining, total), ways in states.items():
            for j, available in enumerate(remaining):
                if available:
                    new = remaining[:j] + (available-1,) + remaining[j+1:]
                    following[new, total+item*values[j]] += ways*available
        states = following
    return Counter({total: ways for (_, total), ways in states.items()})


def leaf_depth_null(depths, weights, strata=None):
    """Exact distribution of weighted depth under independent within-stratum shuffles.

    counts[B] counts permutations of labelled observations even at tied mass.
    """
    depths = tuple(depths)
    weights = rational_weights(weights)
    strata = [0]*len(weights) if strata is None else tuple(strata)
    if not weights or len(weights) != len(depths) or len(strata) != len(weights):
        raise ValueError("Supply one depth, weight and optional stratum per leaf.")
    if min(weights) <= 0 or any(type(d) is not int or d < 0 for d in depths):
        raise ValueError("Leaf weights must be positive, depths nonnegative integers.")
    probabilities = Counter({Fraction(0): 1})
    mean = variance = Fraction(0)
    for ids in positions_by_stratum(strata):
        d = [depths[i] for i in ids]
        w = [weights[i] for i in ids]
        n = len(ids)
        avg_d, avg_w = Fraction(sum(d), n), sum(w)/n
        mean += n*avg_d*avg_w
        if n > 1:
            variance += sum((x-avg_w)**2 for x in w)*sum((x-avg_d)**2 for x in d)/(n-1)
        block = group_depth_counts(d, w)
        new = Counter()
        for x, a in probabilities.items():
            for y, b in block.items():
                new[x+y] += a*b
        probabilities = new
    return {"counts": probabilities, "mean_B": mean, "variance_B": variance}


def depth_distribution(weights, depths, strata=None):
    """Map each possible D=sum(w_i*d_i) to its exact conditional probability."""
    counts = leaf_depth_null(depths, weights, strata)["counts"]
    total = sum(counts.values())
    return {d: Fraction(n, total) for d, n in counts.items()}


def tree_layout(parents):
    parents = tuple(parents)
    n = len(parents)
    if n < 2 or parents.count(0) != 1 or any(type(p) is not int or not 0 <= p <= n for p in parents):
        raise ValueError("Use a rooted parent array on >=2 nodes, with precisely one 0.")
    children = [[] for _ in parents]
    for i, p in enumerate(parents):
        if p:
            children[p-1].append(i)
    order = [parents.index(0)]
    depth = [0]*n
    for v in order:
        for child in children[v]:
            depth[child] = depth[v]+1
            order.append(child)
    if len(order) != n:
        raise ValueError("The parent array contains a cycle or disconnected nodes.")
    return children, order, depth


def orbit(weights, variable_groups):
    """Stream distinct weight vectors; repeated values have equal stabilizer sizes."""
    current = weights.copy()

    def visit(g):
        if g == len(variable_groups):
            yield current
            return
        ids = variable_groups[g]
        seq = sorted(weights[i] for i in ids)
        while True:
            for i, value in zip(ids, seq):
                current[i] = value
            yield from visit(g+1)
            # Lexicographic successor of a multiset permutation.
            i = len(seq)-2
            while i >= 0 and seq[i] >= seq[i+1]:
                i -= 1
            if i < 0:
                break
            j = len(seq)-1
            while seq[j] <= seq[i]:
                j -= 1
            seq[i], seq[j] = seq[j], seq[i]
            seq[i+1:] = reversed(seq[i+1:])
    yield from visit(0)


@cache
def degree_base(degree):
    """Return b,j with degree=b**j and b not a perfect power."""
    x = degree
    factors = []
    p = 2
    while p*p <= x:
        count = 0
        while x % p == 0:
            count += 1
            x //= p
        if count:
            factors.append((p, count))
        p += 1
    if x > 1:
        factors.append((x, 1))
    power = gcd(*(e for _, e in factors))
    return prod(p**(e//power) for p, e in factors), power


def score_terms(weights, children, order):
    """J as a rational linear combination of log_b(m), using integer masses."""
    subtree = weights.copy()
    depth_sum = 0
    terms = defaultdict(Fraction)
    for v in reversed(order):
        masses = [subtree[c] for c in children[v]]
        total = sum(masses)
        subtree[v] += total
        depth_sum += total
        if len(masses) >= 2:
            b, j = degree_base(len(masses))
            terms[b, total] += Fraction(total, j)
            for m in masses:
                terms[b, m] -= Fraction(m, j)
    return {k: c/depth_sum for k, c in terms.items() if c and k[1] != 1}


@cache
def log_bounds(integer, digits):
    ctx = Context(prec=digits)
    value = Decimal(integer).ln(context=ctx)
    return Fraction(ctx.next_minus(value)), Fraction(ctx.next_plus(value))


def compare_terms(left, right, digits):
    """Sign of left-right. None means unresolved at the requested precision."""
    diff = {key: left.get(key, 0)-right.get(key, 0) for key in left.keys() | right.keys()}
    diff = {key: c for key, c in diff.items() if c}
    if not diff:
        return 0
    low = high = Fraction(0)
    for (base, mass), coefficient in diff.items():
        nlo, nhi = log_bounds(mass, digits)
        dlo, dhi = log_bounds(base, digits)
        endpoints = coefficient*nlo/dhi, coefficient*nhi/dlo
        low += min(endpoints)
        high += max(endpoints)
    if low > 0 or high < 0:
        return 1 if low > 0 else -1
    if len({b for b, m in diff}) == 1:
        common = lcm(*(x.denominator for x in diff.values()))
        pos = neg = 1
        for (_, mass), coeff in diff.items():
            exp = int(common*coeff)
            if exp > 0:
                pos *= mass**exp
            else:
                neg *= mass**(-exp)
        return int(pos > neg)-int(pos < neg)
    return None


def assignment_test(parents, weights, strata=None, samples=None, seed=None, digits=32):
    """One-sided (high/low J) and doubled-smaller-tail tests. Inclusive ties.

    For unresolved mixed-log comparisons, each p is an enclosing pair. Use
    the upper endpoint for a conservative valid test. Non-None samples selects
    uniform Monte Carlo permutations and plus-one p-values.
    """
    children, order, depth = tree_layout(parents)
    w = rational_weights(weights)
    leaves = [i for i, c in enumerate(children) if not c]
    strata = [bool(c) for c in children] if strata is None else list(strata)
    if len(w) != len(children) or len(strata) != len(w) or min(w) < 0 or min(w[i] for i in leaves) <= 0:
        raise ValueError("Use one nonnegative weight per node, positive leaves, and matching strata.")
    if type(digits) is not int or digits < 4:
        raise ValueError("Use a decimal working precision >=4.")
    if samples is not None and (type(samples) is not int or samples < 1):
        raise ValueError("samples must be a positive integer.")
    groups = positions_by_stratum(strata)
    if any(any(not children[i] for i in ids) and any(not w[i] for i in ids) for ids in groups):
        raise ValueError("A permutation would place zero mass at a leaf; separate the strata.")
    variable = [ids for ids in groups if len({w[i] for i in ids}) > 1]
    arities = {len(c) for c in children if c}
    leafy = len(arities) == 1 and min(arities) >= 2 and all(not w[i] for i in order if children[i])
    counts = Counter()
    result = {}
    if leafy and samples is None:
        lw = [w[i] for i in leaves]
        ld = [depth[i] for i in leaves]
        ls = [strata[i] for i in leaves]
        null = leaf_depth_null(ld, lw, ls)
        observed = sum(x*y for x, y in zip(ld, lw))
        for b, count in null["counts"].items():
            counts[int(observed > b)-int(observed < b)] += count
        total = sum(counts.values())
        result.update(method="exact_depth", observed_B=observed, mean_B=null["mean_B"],
                      variance_B=null["variance_B"], depth_pmf=[
                          [b, Fraction(n,total)] for b,n in sorted(null["counts"].items())])
    else:
        scale = lcm(*(a.denominator for a in w))
        integers = [int(a*scale) for a in w]
        divisor = gcd(*integers)
        integers = [a//divisor for a in integers]
        if leafy:
            observed = sum(x*y for x, y in zip(integers, depth))

            def compare(candidate):
                value = sum(x*y for x, y in zip(candidate, depth))
                return int(observed > value)-int(observed < value)
        else:
            observed = score_terms(integers, children, order)
            result["observed_terms"] = [[b, m, c] for (b, m), c in sorted(observed.items())]

            def compare(candidate):
                return compare_terms(score_terms(candidate, children, order), observed, digits)

        if samples is None:
            for candidate in orbit(integers, variable):
                counts[compare(candidate)] += 1
            result["method"] = "exact_orbit"
        else:
            rng = Random(seed)
            counts[0] = 1  # the actual observation
            for _ in range(samples):
                candidate = integers.copy()
                for ids in variable:
                    values = [integers[i] for i in ids]
                    rng.shuffle(values)
                    for i, value in zip(ids, values):
                        candidate[i] = value
                counts[compare(candidate)] += 1
            result.update(method="monte_carlo_plus_one", samples=samples, seed=seed)
        total = sum(counts.values())

    for key, sign in (("high_J", 1), ("low_J", -1)):
        known = counts[0]+counts[sign]
        result[key] = (Fraction(known, total), Fraction(known+counts[None], total))
    result["two_sided"] = tuple(min(1, 2*min(lo, hi))
                                for lo, hi in zip(result["low_J"], result["high_J"]))
    result.update(unknown_comparisons=counts[None], tie_count=counts[0], comparison_count=total)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", nargs="+")
    parser.add_argument("--parents", required=True, help="1-based CSV parent array; 0 for root")
    parser.add_argument("--strata", help="CSV exchangeability-stratum names in node order")
    parser.add_argument("--samples", type=int, help="uniform permutations; default exact orbit or depth law")
    parser.add_argument("--seed", type=int)
    parser.add_argument("--digits", type=int, default=32)
    args = parser.parse_args()
    try:
        answer = assignment_test([int(x) for x in args.parents.split(",")], args.weights,
                                 args.strata.split(",") if args.strata else None,
                                 args.samples, args.seed, args.digits)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(answer, ensure_ascii=False, indent=2, default=str))
