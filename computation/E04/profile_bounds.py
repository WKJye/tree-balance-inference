"""Exact depth-profile probabilities and weighted-depth bounds given partial observations.

Leaves have labels 1..n and given positive weights. The candidate family consists
of unordered, fully binary rooted trees; internal masses are zero.
    python3 profile_bounds.py 1 7 6 4 --triple 1,2,3
"""
import argparse
from dataclasses import asdict, dataclass
from fractions import Fraction
from functools import cache
from itertools import zip_longest
import json
from math import comb
from topology_null import inputs


@dataclass
class ProfileTrees:
    pda_count: int
    yule_histories: int
    min_depth: Fraction
    max_depth: Fraction
    min_tree: object
    max_tree: object


def profile_bounds(weights, triples=(), required=(), forbidden=()):
    """Return dict {leaf-depth histogram: ProfileTrees}; {} means incompatible.

    Histogram bin d counts leaves at depth d, including the zero-depth bin.
    A triple (a,b,c) is ab|c. Required/forbidden clades are iterables of labels.
    """
    weights = inputs(weights, "pda")
    n = len(weights)
    full = (1 << n) - 1

    def bit(i):
        if type(i) is not int or not 1 <= i <= n:
            raise ValueError(f"leaf labels must be integers from 1 to {n}")
        return 1 << (i - 1)

    def clade(labels):
        mask = 0
        for label in labels:
            mask |= bit(label)
        if not mask:
            raise ValueError("a clade must be nonempty")
        return mask

    must = {clade(group) for group in required}
    banned = {clade(group) for group in forbidden}
    relations = set()
    for a, b, c in triples:
        pair, outside = bit(a) | bit(b), bit(c)
        if pair.bit_count() != 2 or pair & outside:
            raise ValueError("a rooted triple requires three distinct labels")
        relations.add((pair | outside, pair))

    mass = [Fraction(0)] * (full + 1)
    for mask in range(1, full + 1):
        leaf = mask & -mask
        mass[mask] = mass[mask ^ leaf] + weights[leaf.bit_length() - 1]

    @cache
    def solve(mask):
        if mask in banned or any((c & mask) not in (0, c, mask) for c in must):
            return {}
        if mask.bit_count() == 1:
            leaf = mask.bit_length()
            return {(1,): ProfileTrees(1, 1, Fraction(0), Fraction(0), leaf, leaf)}
        out = {}
        active_pairs = [pair for scope, pair in relations if (scope & mask) == scope]
        anchor = mask & -mask
        available = mask ^ anchor
        rest = available
        size = mask.bit_count()
        while rest:
            a, b = mask ^ rest, rest
            rest = (rest - 1) & available
            if any((pair & a) not in (0, pair) for pair in active_pairs):
                continue
            left, right = solve(a), solve(b)
            interleavings = comb(size - 2, a.bit_count() - 1)
            for h, l in left.items():
                for g, r in right.items():
                    profile = (0,) + tuple(i + j for i, j in zip_longest(h, g, fillvalue=0))
                    trees = l.pda_count * r.pda_count
                    histories = l.yule_histories * r.yule_histories * interleavings
                    lo = mass[mask] + l.min_depth + r.min_depth
                    hi = mass[mask] + l.max_depth + r.max_depth
                    best = out.get(profile)
                    if best is None:
                        out[profile] = ProfileTrees(trees, histories, lo, hi,
                                                    (l.min_tree, r.min_tree),
                                                    (l.max_tree, r.max_tree))
                    else:
                        best.pda_count += trees
                        best.yule_histories += histories
                        if lo < best.min_depth:
                            best.min_depth, best.min_tree = lo, (l.min_tree, r.min_tree)
                        if hi > best.max_depth:
                            best.max_depth, best.max_tree = hi, (l.max_tree, r.max_tree)
        return out

    result = solve(full)
    solve.cache_clear()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", nargs="+")
    for flag in ("triple", "require", "forbid"):
        parser.add_argument("--" + flag, action="append", default=[], help="comma-separated leaf labels")
    args = parser.parse_args()
    try:
        def groups(values):
            return [list(map(int, v.split(","))) for v in values]
        result = profile_bounds(args.weights, groups(args.triple), groups(args.require), groups(args.forbid))
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    t = sum(entry.pda_count for entry in result.values())
    h = sum(entry.yule_histories for entry in result.values())
    rows = [{"profile": p, **asdict(row), "pda_given_observations": Fraction(row.pda_count, t),
             "yule_given_observations": Fraction(row.yule_histories, h)}
            for p, row in sorted(result.items())]
    print(json.dumps({"feasible": bool(result), "compatible_count": t, "compatible_histories": h,
                      "profiles": rows}, default=str, indent=2))


if __name__ == "__main__":
    main()
