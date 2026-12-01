"""Exact abundance-conditioned law on labelled full binary rooted trees.

distribution(weights, model) returns a probability mass function for the
weighted external path length D. J1 = C / D with a fixed numerator. The
moments function avoids constructing that distribution. Python standard library.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache, reduce
from itertools import product
import json
from math import comb, gcd, lcm


def inputs(weights, model):
    if model not in ("pda", "yule"):
        raise ValueError("model must be 'pda' or 'yule'")
    weights = tuple(weights)
    if any(isinstance(w, (bool, float)) for w in weights):
        raise ValueError("use integer, Fraction or rational/decimal string weights")
    weights = tuple(map(Fraction, weights))
    if len(weights) < 2 or min(weights) <= 0:
        raise ValueError("at least two strictly positive leaf weights are required")
    return weights


def distribution(weights, model="yule"):
    """Exact dict {D: probability} in the original units, using weight multiplicities."""
    weights = inputs(weights, model)
    denominator = lcm(*(w.denominator for w in weights))
    integral = [int(w * denominator) for w in weights]
    common = reduce(gcd, integral)
    unit = Fraction(common, denominator)
    histogram = Counter(w // common for w in integral)
    values = tuple(sorted(histogram))
    initial = tuple(histogram[w] for w in values)

    @cache
    def count(state):
        n = sum(state)
        if n == 1:
            return {0: 1}
        mass = sum(c * w for c, w in zip(state, values))
        anchor = next(i for i, c in enumerate(state) if c)
        # Select the side containing one designated label of the anchor type.
        ranges = [range(int(i == anchor), c + 1) for i, c in enumerate(state)]
        counts = Counter()
        for left in product(*ranges):
            if left == state:
                continue
            right = tuple(c - a for c, a in zip(state, left))
            ways = 1
            for i, (c, a) in enumerate(zip(state, left)):
                fixed = int(i == anchor)
                ways *= comb(c - fixed, a - fixed)
            if model == "yule":
                ways *= comb(n - 2, sum(left) - 1)
            left_counts, right_counts = count(left), count(right)
            for x, ca in left_counts.items():
                for y, cb in right_counts.items():
                    counts[mass + x + y] += ways * ca * cb
        return counts

    counts = count(initial)
    normalizer = sum(counts.values())
    pmf = {depth * unit: Fraction(c, normalizer) for depth, c in sorted(counts.items())}
    count.cache_clear()
    return pmf


def moments(weights, model="yule"):
    """Exact E[D] and Var[D] from known unweighted Sackin/depth-variance formulas."""
    weights = inputs(weights, model)
    n = len(weights)
    mean_w = sum(weights) / n
    weight_ss = sum((w - mean_w) ** 2 for w in weights)
    if model == "yule":
        h = sum(Fraction(1, k) for k in range(1, n + 1))
        h2 = sum(Fraction(1, k * k) for k in range(1, n + 1))
        mean_s = 2 * n * (h - 1)
        var_s = 7 * n * n - n - 2 * n * h - 4 * n * n * h2
        mean_v = Fraction(2 * (n + 1), n) * h + Fraction(1, n) - 5
    else:
        # (2n-2)!! / (2n-3)!!
        ratio = Fraction(4 ** (n - 1), comb(2 * n - 2, n - 1))
        mean_s = n * (ratio - 1)
        var_s = (Fraction(n * (10 * n * n - 3 * n - 1), 3)
                 - comb(n + 1, 2) * ratio - n * n * ratio ** 2)
        mean_v = (Fraction((2 * n - 1) * (n - 1), 3 * n)
                  - Fraction(n - 1, 2 * n) * ratio)
    topology = mean_w ** 2 * var_s
    assignment = weight_ss * mean_v * n / (n - 1)
    return {"mean_D": mean_w * mean_s, "var_D": topology + assignment,
            "variance_between_shapes": topology, "variance_within_shapes": assignment}


def numerator_terms(weights):
    """Nonzero coefficients of log2(mass) in C, in the original weight units."""
    weights = tuple(map(Fraction, weights))
    total = sum(weights)
    terms = Counter({total: total})
    for w in weights:
        terms[w] -= w
    return {w: a for w, a in sorted(terms.items()) if a and w != 1}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("weights", nargs="+", help="leaf weights, e.g. 1 2 5/2 3")
    parser.add_argument("--model", choices=("pda", "yule"), default="yule")
    parser.add_argument("--moments-only", action="store_true", help="skip the probability table")
    args = parser.parse_args()
    try:
        weights = inputs(args.weights, args.model)
        out = {"model": args.model, **moments(weights, args.model),
               "C_log2_terms": {str(m): a for m, a in numerator_terms(weights).items()}}
        if not args.moments_only:
            pmf = distribution(weights, args.model)
            mean_inv = sum(p / d for d, p in pmf.items())
            out.update({"depth_pmf": {str(d): p for d, p in pmf.items()},
                        "mean_J_over_C": mean_inv,
                        "variance_J_over_C_squared": sum(p / (d*d) for d, p in pmf.items()) - mean_inv**2})
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(out, default=str, indent=2))


if __name__ == "__main__":
    main()
