"""Exact worst-case one-sided balance tests for partially known binary leaf trees.

Requires positive labelled leaf masses; all leaves belong to one exchangeability
stratum. An effect is positive in the selected direction. An empty compatible
family has no inference. The default reference conditions Yule/PDA on the
specified constraints; 'external' uses its original shape law.
Treat the combined p as calibrated only under both the chosen shape law and
conditional exchangeability of abundances given the observed labelled tree.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json

from assignment_null import depth_distribution
from conditional_balance import entropy, joint_p, tail
from profile_bounds import profile_bounds
from topology_null import inputs, distribution, numerator_terms


def analyze(weights, triples=(), required=(), forbidden=(), *, model="yule", direction="high",
            shape_reference="compatible", alpha="0.05", coverage_error=0, effect_threshold=0):
    w = inputs(weights, model)
    if direction not in ("high", "low") or shape_reference not in ("compatible", "external"):
        raise ValueError("Choose high/low and compatible/external.")
    thresholds = (alpha, coverage_error, effect_threshold)
    if any(isinstance(value, (bool, float)) for value in thresholds):
        raise ValueError("Use exact thresholds such as '0.05' or Fraction(1, 20).")
    alpha, beta, delta = map(Fraction, thresholds)
    if not 0 < alpha < 1 or not 0 <= beta < 1 or delta < 0:
        raise ValueError("Require 0<alpha<1, 0<=coverage_error<1 and nonnegative effect_threshold.")
    table = profile_bounds(w, triples, required, forbidden)
    if not table:
        return {"feasible": False, "compatible_trees": 0}
    shape_weights = Counter()
    for hist, row in table.items():
        sackin = sum(d * k for d, k in enumerate(hist))
        shape_weights[sackin] += row.pda_count if model == "pda" else row.yule_histories
    total = sum(shape_weights.values())
    shape_law = ({s: Fraction(k, total) for s, k in shape_weights.items()}
                 if shape_reference == "compatible" else distribution([1] * len(w), model))
    n, mass = len(w), sum(w)
    summaries = {}

    def record(key, value, witness):
        bound = summaries.setdefault(key, {"min": value, "max": value,
                                           "min_tree": witness, "max_tree": witness})
        if value < bound["min"]:
            bound.update(min=value, min_tree=witness)
        if value > bound["max"]:
            bound.update(max=value, max_tree=witness)

    for hist, row in table.items():
        depths = [d for d, k in enumerate(hist) for _ in range(k)]
        s = sum(depths)
        place_law = depth_distribution(w, depths)
        ps = tail(shape_law, s, direction)
        for depth, tree in ((row.min_depth, row.min_tree), (row.max_depth, row.max_tree)):
            pa = tail(place_law, depth, direction)
            shallow = Fraction(s, n) - depth / mass
            record("weighted_depth", depth, tree)
            record("effect_in_test_direction", shallow if direction == "high" else -shallow, tree)
            record("shape_p", ps, tree)
            record("placement_p", pa, tree)
            record("joint_p", joint_p(ps, pa), tree)

    d = summaries["weighted_depth"]
    j = {"numerator_log2_terms": list(numerator_terms(w).items()),
         "lower_denominator": d["max"], "lower_tree": d["max_tree"],
         "upper_denominator": d["min"], "upper_tree": d["min_tree"]}
    h = entropy(w)
    j["approximate_interval"] = [h / float(d["max"] / mass), h / float(d["min"] / mass)]
    placement_p = min(Fraction(1), summaries["placement_p"]["max"] + beta)
    return {"feasible": True, "model": model, "direction": direction,
            "shape_reference": shape_reference,
            "compatible_trees": sum(x.pda_count for x in table.values()),
            "depth_profiles": len(table), "J": j, "ranges": summaries,
            "alpha": alpha, "coverage_error_bound": beta, "effect_threshold": delta,
            "placement_p_with_coverage_correction": placement_p,
            "placement_significant_in_all_trees": summaries["placement_p"]["max"] <= alpha,
            "robust_directed_placement_with_coverage_correction":
                placement_p <= alpha and summaries["effect_in_test_direction"]["min"] > delta}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", nargs="+")
    for flag in ("triple", "require", "forbid"):
        parser.add_argument("--"+flag, action="append", default=[], help="Comma-separated leaf labels, repeatable.")
    parser.add_argument("--model", choices=("yule", "pda"), default="yule")
    parser.add_argument("--direction", choices=("high", "low"), default="high")
    parser.add_argument("--shape-reference", choices=("compatible", "external"), default="compatible")
    parser.add_argument("--alpha", default="0.05")
    parser.add_argument("--coverage-error", default="0")
    parser.add_argument("--effect-threshold", default="0")
    args = parser.parse_args()
    try:
        def groups(values):
            return [list(map(int, x.split(","))) for x in values]
        result = analyze(args.weights, groups(args.triple), groups(args.require), groups(args.forbid),
                         model=args.model, direction=args.direction, shape_reference=args.shape_reference,
                         alpha=args.alpha, coverage_error=args.coverage_error, effect_threshold=args.effect_threshold)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(result, default=str, indent=2))
