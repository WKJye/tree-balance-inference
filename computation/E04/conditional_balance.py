"""Abundance-conditioned balance for a leaf-weighted full binary tree.

Leaf labels in the JSON tree are 1..n. 'high' tests smaller depths (higher J).
All tests use inclusive tails. Decimal entropies are only descriptive.
    python3 conditional_balance.py '[[1,2],[3,[4,5]]]' 8 4 3 2 1 --model yule
"""
import argparse
from fractions import Fraction
import json
from math import fsum, log2

from assignment_null import depth_distribution
from topology_null import distribution, inputs, numerator_terms


def depths_of(tree, n):
    depths = [None] * n
    stack = [(tree, 0)]
    while stack:
        node, d = stack.pop()
        if type(node) is int:
            if not 1 <= node <= n or depths[node-1] is not None:
                raise ValueError("Each label must occur once, in 1..n.")
            depths[node-1] = d
        elif isinstance(node, (list, tuple)) and len(node) == 2:
            stack.extend((child, d+1) for child in node)
        else:
            raise ValueError("Use a full binary tree with integer leaf labels.")
    if None in depths:
        raise ValueError("The tree must contain every supplied leaf label.")
    return depths


def tail(law, observed, direction):
    if direction not in ("high", "low"):
        raise ValueError("Direction must be high or low J.")
    return sum((p for d, p in law.items()
                if (d <= observed if direction == "high" else d >= observed)), Fraction())


def joint_p(shape_p, placement_p):
    return 1 - (1 - min(shape_p, placement_p)) ** 2


def entropy(weights):
    total = sum(weights)
    return -fsum(float(p) * (log2(p.numerator) - log2(p.denominator))
                 for p in (w/total for w in weights))


def range_position(path, shortest, longest):
    if shortest == longest:
        return None
    return shortest * (longest-path) / (path * (longest-shortest))


def analyze(tree, weights, model="yule", direction="high"):
    weights = inputs(weights, model)
    n, mass = len(weights), sum(weights)
    depths = depths_of(tree, n)
    sackin = sum(depths)
    depth = sum(w*d for w, d in zip(weights, depths))
    mean_depth = Fraction(sackin, n)
    residual = depth/mass - mean_depth
    shape_law = distribution([1] * n, model)
    assignment_law = depth_distribution(weights, depths)
    pooled_law = distribution(weights, model)
    p_shape = tail(shape_law, sackin, direction)
    p_assign = tail(assignment_law, depth, direction)
    h = entropy(weights)
    return {
        "model": model, "direction": direction, "depths": depths,
        "S": sackin, "D": depth, "L": depth/mass, "mean_depth": mean_depth,
        "J_approx": h / float(depth/mass),
        "numerator_log2_terms": list(numerator_terms(weights).items()),
        "topology_bits_approx": float(mean_depth)-log2(n),
        "abundance_bits_approx": log2(n)-h, "placement_bits": residual,
        "global_range_position": range_position(depth, min(pooled_law), max(pooled_law)),
        "fixed_tree_range_position": range_position(depth, min(assignment_law), max(assignment_law)),
        "shape_p": p_shape, "placement_p": p_assign,
        "joint_p": joint_p(p_shape, p_assign), "pooled_J_p": tail(pooled_law, depth, direction),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree")
    parser.add_argument("weights", nargs="+")
    parser.add_argument("--model", choices=("yule", "pda"), default="yule")
    parser.add_argument("--direction", choices=("high", "low"), default="high")
    args = parser.parse_args()
    try:
        result = analyze(json.loads(args.tree), args.weights, args.model, args.direction)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(result, default=str, indent=2))
