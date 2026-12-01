"""Conditional abundance tests over all compatible zero-mass refinements of clone trees.

Original positive internal clones retain their vertices and may exchange their
own abundances within a declared stratum. Root and zero-weight sites are fixed
by default; leaves and positive nonroot internals use separate strata.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path
from random import Random
import sys

from assignment_null import compare_terms, degree_base, orbit, positions_by_stratum, rational_weights, tree_layout

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E03"))
from refinement import Refinements


def certified_signature(endpoint):
    if not endpoint["true_witness_proved"]:
        return None
    terms = defaultdict(Fraction)
    for d, mass, coeff in endpoint["log_terms"]:
        b, j = degree_base(d)
        terms[b, mass] += Fraction(coeff, j*endpoint["weighted_depth"])
    return {k: c for k, c in terms.items() if c}


def order_ge(a, b):
    """Pair of 0/1 bounds on the inclusive event a >= b."""
    ai, at = a
    bi, bt = b
    if ai[0] >= bi[1]:
        return 1, 1
    if ai[1] < bi[0]:
        return 0, 0
    if at is not None and bt is not None:
        sign = compare_terms(at, bt, 40)
        if sign is not None:
            event = int(sign >= 0)
            return event, event
    return 0, 1


def robust_clone_test(parents, weights, strata=None, *, soft=None, binary=(), bits=36,
                      samples=None, seed=None):
    """Uniform envelope of fixed-tree p-values and tests of the lower/upper endpoint.

    The same group transformation acts on original vertices for every tree.
    Two p-value endpoints represent numerical certification uncertainty. For
    whole-orbit tests take the reported upper endpoint to obtain a valid p.
    In Monte Carlo mode these bound the common-draw plus-one statistics, not
    the unsampled exhaustive p-values. Global effect bounds need exact orbit.
    """
    parents = tuple(parents)
    weights = rational_weights(weights)
    children, _, _ = tree_layout(parents)
    if len(weights) != len(parents) or min(weights) < 0:
        raise ValueError("The tree needs one nonnegative own abundance at every observed vertex.")
    if strata is None:
        strata = [(("fixed",i) if not p or not w else "internal" if c else "leaf")
                  for i,(p,w,c) in enumerate(zip(parents,weights,children))]
    else:
        strata = list(strata)
    if len(strata) != len(parents):
        raise ValueError("Supply a stratum for every original vertex.")
    groups = positions_by_stratum(strata)
    if any(any(not children[i] for i in g) and any(not weights[i] for i in g) for g in groups):
        raise ValueError("The role strata would permit a zero-weight terminal vertex.")
    if samples is not None and (type(samples) is not int or samples < 1):
        raise ValueError("samples must be a positive integer.")
    variable = [ids for ids in groups if len({weights[i] for i in ids}) > 1]
    soft = None if soft is None else tuple(soft)
    binary = tuple(binary)

    def endpoints(w):
        answer = Refinements(parents,w,soft=soft,binary=binary,bits=bits).solve()
        pairs = [(answer[key]["interval"], certified_signature(answer[key]))
                 for key in ("minimum","maximum")]
        return answer, pairs

    observed, (obs_l, obs_u) = endpoints(weights)

    def random_rows():
        rng = Random(seed)
        yield weights  # actual observation in the plus-one construction
        for _ in range(samples):
            row = weights.copy()
            for ids in variable:
                vals = [weights[i] for i in ids]
                rng.shuffle(vals)
                for i, w in zip(ids, vals):
                    row[i] = w
            yield row

    # In addition to two robust envelopes, test the *same* scalar of the
    # reconstruction set (min or max) at every transformed observation.
    event_counts = {event:[0,0] for event in (
        "all_high", "all_low", "some_high_envelope", "some_low_envelope",
        "minimum_high", "maximum_low")}
    sum_low = sum_high = Fraction(0)
    total = 0
    rows = orbit(weights, variable) if samples is None else random_rows()
    for row in rows:
        total += 1
        identical = row == weights
        lower, upper = (obs_l, obs_u) if identical else endpoints(row)[1]
        events = {"all_high":order_ge(lower,obs_u), "all_low":order_ge(obs_l,upper),
                  "some_high_envelope":order_ge(upper,obs_l), "some_low_envelope":order_ge(obs_u,lower),
                  "minimum_high":order_ge(lower,obs_l), "maximum_low":order_ge(obs_u,upper)}
        if identical:
            for key in ("some_high_envelope","some_low_envelope","minimum_high","maximum_low"):
                events[key] = (1,1)
            # Under the identity all fixed-tree tail indicators equal one,
            # irrespective of any difference between the endpoints.
            events["all_high"] = events["all_low"] = (1,1)
        for key, pair in events.items():
            for i in (0,1):
                event_counts[key][i] += pair[i]
        if samples is None:
            sum_low += lower[0][0]
            sum_high += upper[0][1]
    fractions = {key:[Fraction(a,total), Fraction(b,total)] for key,(a,b) in event_counts.items()}
    label = "fixed_tree_p_range_outer" if samples is None else "fixed_tree_plus_one_range_outer"
    result = {"observed_minimum":observed["minimum"], "observed_maximum":observed["maximum"],
              "assignments_including_observed":total, "mode":"exact_orbit" if samples is None else "monte_carlo",
              label:{"high_J":[fractions["all_high"][0],fractions["some_high_envelope"][1]],
                     "low_J":[fractions["all_low"][0],fractions["some_low_envelope"][1]]},
              "high_J_minimum_statistic_p_interval":fractions["minimum_high"],
              "low_J_maximum_statistic_p_interval":fractions["maximum_low"]}
    if samples is None:
        result["centered_effect_outer"] = [obs_l[0][0]-sum_high/total, obs_u[0][1]-sum_low/total]
    else:
        result.update(samples=samples,seed=seed)
    return result


def self_test():
    from assignment_null import score_terms
    parents = [0,1,2,3,1,2,3,4,4,4]
    weights = [3,4,2,1,24,10,4,1,1,1]
    groups = [list(range(1,4)),list(range(4,10))]
    # Independent fixed-tree score comparisons for the star and three binary resolutions.
    trees = [(parents, weights)]
    for pair in ((7,8),(7,9),(8,9)):
        tree = parents+[4]
        for i in pair:
            tree[i] = 11
        trees.append((tree,weights+[0]))
    p_each = []
    for tree, measured in trees:
        kids, order, _ = tree_layout(tree)
        obs = score_terms(measured,kids,order)
        hits = total = 0
        for row in orbit(measured,groups):
            relation = compare_terms(score_terms(row,kids,order),obs,48)
            assert relation is not None
            hits += relation >= 0
            total += 1
        p_each.append(Fraction(hits,total))
    result = robust_clone_test(parents,weights,soft=[4],bits=32)
    assert result["assignments_including_observed"] == 720
    lo, hi = result["fixed_tree_p_range_outer"]["high_J"]
    assert p_each == [Fraction(1,720)]*4 and lo <= min(p_each) and max(p_each) <= hi
    assert hi == Fraction(1,240)
    assert result["high_J_minimum_statistic_p_interval"] == [Fraction(1,720)]*2
    assert result["low_J_maximum_statistic_p_interval"] == [Fraction(1)]*2
    assert result["centered_effect_outer"][0] > Fraction(44,100)
    mc = robust_clone_test(parents,weights,soft=[4],bits=20,samples=11,seed=7)
    assert mc["assignments_including_observed"] == 12 and "centered_effect_outer" not in mc
    assert mc["fixed_tree_plus_one_range_outer"]["high_J"][1] >= Fraction(1,12)
    print("Positive ancestral clones: 4 explicit resolutions x 720 assignments agree;",
          "each p_high=1/720, certified common upper bound=1/240.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", nargs="*")
    parser.add_argument("--parents")
    parser.add_argument("--strata", help="CSV stratum label for each observed node")
    parser.add_argument("--soft", help="CSV nodes permitting partial resolution; default all")
    parser.add_argument("--binary", default="", help="CSV nodes requiring binary resolution")
    parser.add_argument("--bits", type=int, default=36)
    parser.add_argument("--samples", type=int)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        if args.parents is None:
            parser.error("--parents is required")
        def ids(raw):
            return tuple(int(x) for x in raw.split(",") if x)
        try:
            result = robust_clone_test(ids(args.parents),args.weights,
                args.strata.split(",") if args.strata else None,
                soft=None if args.soft is None else ids(args.soft),binary=ids(args.binary),
                bits=args.bits,samples=args.samples,seed=args.seed)
        except (ValueError, ZeroDivisionError) as exc:
            parser.error(str(exc))
        print(json.dumps(result,default=str,indent=2))
