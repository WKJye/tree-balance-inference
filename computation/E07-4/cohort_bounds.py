"""Finite-cohort sensitivity to each patient's interval of admissible scores.

Run without arguments for the synthetic example, or pass a JSON array of
patients with lo, hi, group (0/1), y, time, event (0/1). Endpoint flags
left_closed, right_closed are optional. Supply --bracket LOW HIGH to verify
a candidate range for the unadjusted Breslow Cox coefficient.
"""
import argparse
from bisect import bisect_left, bisect_right
from collections import deque
from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import combinations
import json
from math import sqrt
from pathlib import Path


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F
    left_closed: bool = True
    right_closed: bool = True

    def __post_init__(self):
        if self.lo > self.hi or (self.lo == self.hi and not (self.left_closed and self.right_closed)):
            raise ValueError("empty patient interval")


def linear_range(coefficients, intervals):
    lower = upper = F(0)
    for a, x in zip(coefficients, intervals, strict=True):
        left, right = a*x.lo, a*x.hi
        lower += min(left, right)
        upper += max(left, right)
    return lower, upper


def feasible_orders(intervals):
    """Generate each attainable weak order once, with a rational witness."""
    n = len(intervals)
    ends = sorted({x for iv in intervals for x in (iv.lo, iv.hi)})
    grid = sorted(set(ends) | {lo + (hi-lo)*j/(n+1) for lo, hi in zip(ends, ends[1:])
                                for j in range(1, n+1)})
    first = [(bisect_left if x.left_closed else bisect_right)(grid, x.lo) for x in intervals]
    last = [(bisect_right if x.right_closed else bisect_left)(grid, x.hi)-1 for x in intervals]

    def witness(blocks):
        previous = -1
        values = [None]*len(intervals)
        for block in blocks:
            slot = max(previous+1, max(first[i] for i in block))
            if slot > min(last[i] for i in block):
                return None
            for i in block:
                values[i] = grid[slot]
            previous = slot
        return values

    def insert(i, blocks):
        point = witness(blocks)
        if point is None:
            return
        if i == n:
            yield point
            return
        for k in range(len(blocks)):
            yield from insert(i+1, blocks[:k] + [blocks[k]+[i]] + blocks[k+1:])
        for k in range(len(blocks)+1):
            yield from insert(i+1, blocks[:k] + [[i]] + blocks[k:])

    yield from insert(0, [])


def midranks(values):
    return [F(1 + 2*sum(w < v for w in values) + sum(w == v for w in values), 2) for v in values]


def sign(x):
    return (x > 0) - (x < 0)


def rank_values(x, y):
    """Signed squares of Spearman rho and Kendall tau-b. None denotes undefined."""
    n = len(x)
    ranks = [[v-F(n+1, 2) for v in midranks(col)] for col in (x, y)]
    cov = sum(a*b for a, b in zip(*ranks))
    var_prod = sum(a*a for a in ranks[0])*sum(b*b for b in ranks[1])
    sx, sy, sxy = 0, 0, 0
    for i, j in combinations(range(n), 2):
        a, b = sign(x[i]-x[j]), sign(y[i]-y[j])
        sx += a*a
        sy += b*b
        sxy += a*b
    return (cov*abs(cov)/var_prod if var_prod else None,
            F(sxy*abs(sxy), sx*sy) if sx*sy else None)


def rank_outer(intervals, y):
    """Quadratic-time outer bounds from pair signs, using rational signed squares."""
    n = len(y)
    y_rank = [v-F(n+1,2) for v in midranks(y)]
    var_y = sum(v*v for v in y_rank)
    low_rank = [F(0)]*n
    high_rank = [F(0)]*n
    cov_lo = cov_hi = F(0)
    concord_lo = concord_hi = distinct_lo = distinct_hi = distinct_y = 0
    for i,j in combinations(range(n),2):
        a,b = intervals[i], intervals[j]
        lo = sign(a.lo-b.hi)
        hi = sign(a.hi-b.lo)
        if lo == 0 and not (a.left_closed and b.right_closed):
            lo = 1
        if hi == 0 and not (a.right_closed and b.left_closed):
            hi = -1
        pair_weight = (y_rank[i]-y_rank[j])/2
        cov_lo += min(pair_weight*lo, pair_weight*hi)
        cov_hi += max(pair_weight*lo, pair_weight*hi)
        low_rank[i] += F(lo,2)
        high_rank[i] += F(hi,2)
        low_rank[j] -= F(hi,2)
        high_rank[j] -= F(lo,2)
        outward = sign(y[i]-y[j])
        concord_lo += min(outward*lo,outward*hi)
        concord_hi += max(outward*lo,outward*hi)
        distinct_lo += lo*hi > 0
        distinct_hi += lo != 0 or hi != 0
        distinct_y += outward != 0
    left,right = max(x.lo for x in intervals),min(x.hi for x in intervals)
    can_tie_all = left<right or (left==right and all(
        (x.lo<left or x.left_closed) and (x.hi>left or x.right_closed) for x in intervals))
    undefined = not var_y or can_tie_all

    def result(lower, upper, denom_lo, denom_hi):
        out = {"undefined_possible":bool(undefined), "bounds_signed_square":None}
        if distinct_hi and distinct_y:
            # Bounds refer to completions in which the statistic is defined.
            lo = lower*abs(lower)
            hi = upper*abs(upper)
            out["bounds_signed_square"] = [
                str(max(F(-1), F(lo,denom_lo if lo<0 else denom_hi))),
                str(min(F(1), F(hi,denom_lo if hi>0 else denom_hi)))]
        return out

    var_lo = sum(min(l*l,h*h) for l,h in zip(low_rank,high_rank) if l*h>0)
    var_lo = max(var_lo, F(n*(n-1),4))
    var_hi = F(n*(n*n-1),12)
    return (result(cov_lo,cov_hi,var_lo*var_y,var_hi*var_y),
            result(concord_lo,concord_hi,max(n-1,distinct_lo)*distinct_y,distinct_hi*distinct_y))


def risk_sets(times, event):
    groups = []
    for t in sorted({t for t, d in zip(times, event) if d}):
        risk = [i for i, u in enumerate(times) if u >= t]
        deaths = [i for i, (u, d) in enumerate(zip(times, event)) if u == t and d]
        groups.append((risk, deaths))
    return groups


def cox_regime(x, groups):
    all_high = all(x[i] == max(x[j] for j in risk) for risk, deaths in groups for i in deaths)
    all_low = all(x[i] == min(x[j] for j in risk) for risk, deaths in groups for i in deaths)
    if all_high and all_low:
        return "flat"
    if all_high:
        return "+infinity"
    if all_low:
        return "-infinity"
    return "finite"


def cox_zero(intervals, groups):
    coefficients = [F(0)] * len(intervals)
    for risk, deaths in groups:
        for i in deaths:
            coefficients[i] += 1
        for i in risk:
            coefficients[i] -= F(len(deaths), len(risk))
    return linear_range(coefficients, intervals)


def exp_bounds(v):
    """Enclose exp(v) using directed rational-to-decimal rounding and a one-ulp pad."""
    if v == 0:
        return F(1), F(1)
    with localcontext() as ctx:
        ctx.prec = 45
        ctx.rounding = ROUND_FLOOR
        lo = Decimal(v.numerator)/Decimal(v.denominator)
        ctx.rounding = ROUND_CEILING
        hi = Decimal(v.numerator)/Decimal(v.denominator)
        return F(lo.exp().next_minus()), F(hi.exp().next_plus())


def g_candidates(c, iv, beta, center):
    # (c-x) exp(beta*(x-center)) reaches its extrema at endpoints or c-1/beta.
    candidates = [iv.lo, iv.hi]
    if beta and iv.lo < c-1/beta < iv.hi:
        candidates.append(c-1/beta)
    for x in candidates:
        a, b = exp_bounds(beta*(x-center))
        yield tuple(sorted((a*(c-x), b*(c-x))))


def g_bounds(c, iv, beta, center):
    bounds = list(g_candidates(c, iv, beta, center))
    return min(a for a, b in bounds), max(b for a, b in bounds)


def score_outer(intervals, groups, beta):
    """Proved enclosure of the univariate Breslow score at the proposed coefficient."""
    if not beta:
        return cox_zero(intervals, groups)
    lower = upper = F(0)
    for risk, deaths in groups:
        center = max(intervals[j].hi for j in risk) if beta > 0 else min(intervals[j].lo for j in risk)
        weights = []
        for j in risk:
            a, b = sorted((beta*(intervals[j].lo-center), beta*(intervals[j].hi-center)))
            weights.append((exp_bounds(a)[0], exp_bounds(b)[1]))
        denom = (sum(a for a, _ in weights), sum(b for _, b in weights))
        if denom[0] <= 0:
            raise ArithmeticError("exponential underflow; rescale the coefficient or increase exponent range")
        for i in deaths:
            a = sum(g_bounds(intervals[i].lo, intervals[j], beta, center)[0] for j in risk if i != j)
            b = sum(g_bounds(intervals[i].hi, intervals[j], beta, center)[1] for j in risk if i != j)
            ratios = [u/v for u in (a,b) for v in denom]
            lower += min(ratios)
            upper += max(ratios)
    return lower, upper


def one_event_range(intervals, risk, death, bracket, tolerance=F(1, 10000)):
    """Enclose each sharp endpoint when a single event has a uniform finite bracket."""
    def probe(beta, lower_endpoint):
        # The self term vanishes. For each possible event exposure the remaining
        # coordinates can independently take the extrema of g on their intervals.
        c = intervals[death].lo if lower_endpoint else intervals[death].hi
        extreme = min if lower_endpoint else max
        left = right = F(0)
        for j in risk:
            if j == death:
                continue
            bounds = list(g_candidates(c, intervals[j], beta, F(0)))
            left += extreme(a for a, b in bounds)
            right += extreme(b for a, b in bounds)
        return left, right

    left, right = bracket
    if probe(left,True)[0] <= 0 or probe(right,False)[1] >= 0:
        return None
    res = []
    for lower_endpoint in (True, False):
        a,b = left,right
        while b-a > tolerance:
            mid = (a+b)/2
            lo,hi = probe(mid,lower_endpoint)
            if lo > 0:
                a = mid
            elif hi < 0:
                b = mid
            elif lo == hi == 0:
                a = b = mid
            else:
                # At an ambiguous rounded sign, the last proven enclosure stands.
                break
        res.append((a,b))
    return res


def sign_certificate(intervals, groups, beta, positive, max_splits):
    """Cover the full box with boxes on which the signed score is strictly positive."""
    work = deque([intervals])
    margin = None
    splits = 0
    while work:
        box = work.popleft()
        low, high = score_outer(box,groups,beta)
        bound = low if positive else -high
        if bound > 0:
            margin = bound if margin is None else min(margin,bound)
            continue
        if splits == max_splits or (high <= 0 if positive else low >= 0):
            return None
        side = max(range(len(box)), key=lambda i: box[i].hi-box[i].lo)
        iv = box[side]
        if iv.lo == iv.hi:
            return None
        mid = (iv.lo+iv.hi)/2
        # Closed children cover the parent even when an original boundary is open.
        for child in (Interval(iv.lo,mid), Interval(mid,iv.hi)):
            work.append([*box[:side],child,*box[side+1:]])
        splits += 1
    return margin


EXAMPLE = [
    {"lo":".10","hi":".25","group":0,"y":1,"time":2,"event":0},
    {"lo":".20","hi":".35","group":0,"y":2,"time":2,"event":0},
    {"lo":".30","hi":".48","group":1,"y":2,"time":2,"event":0},
    {"lo":".50","hi":".65","group":1,"y":3,"time":1,"event":1},
    {"lo":".68","hi":".80","group":1,"y":4,"time":2,"event":0},
]


def summarize(rows, bracket=None, max_splits=32, outer_only=False):
    if len(rows) < 2 or any(row["event"] not in (0,1) for row in rows):
        raise ValueError("need at least two patients and binary event indicators")
    group = [r["group"] for r in rows]
    if set(group) != {0,1}:
        raise ValueError("both groups 0 and 1 are needed")
    intervals = [Interval(F(r["lo"]), F(r["hi"]), r.get("left_closed",True), r.get("right_closed",True))
                 for r in rows]
    if any(x.lo < 0 or x.hi > 1 for x in intervals):
        raise ValueError("B-star scores must lie in [0, 1]")
    y = [F(r["y"]) for r in rows]
    risk = risk_sets([F(r["time"]) for r in rows], [r["event"] for r in rows])
    coeffs = [F(1 if g else -1, group.count(g)) for g in group]
    result = {"group1_minus_group0": list(map(str,linear_range(coeffs, intervals)))}
    ranks = [{"undefined_possible":False} for _ in range(2)]
    regimes = {}
    count = 0
    for x in (() if outer_only else feasible_orders(intervals)):
        count += 1
        regimes.setdefault(cox_regime(x, risk), list(map(str,x)))
        for state, value in zip(ranks, rank_values(x,y)):
            if value is None:
                state["undefined_possible"] = True
                continue
            for label, better in (("min", lambda a,b: a < b), ("max", lambda a,b: a > b)):
                if label not in state or better(value, state[label][0]):
                    state[label] = (value, list(map(str,x)))
    for name, state in zip(("spearman","kendall_tau_b"), ranks):
        out = {"undefined_possible":state["undefined_possible"]}
        for label in ("min","max"):
            if label in state:
                z, witness = state[label]
                out[label] = {"signed_square":str(z),"approx":sign(z)*sqrt(abs(z)),"witness":witness}
        result[name] = out
    if outer_only:
        result["spearman"],result["kendall_tau_b"] = rank_outer(intervals,y)
    else:
        result.update(feasible_orders=count,cox_regime_witnesses=regimes)
    result["cox_score_at_zero"] = list(map(str,cox_zero(intervals,risk)))
    if bracket:
        a,b = bracket
        if not a < b:
            raise ValueError("bracket endpoints must be ordered")
        left = sign_certificate(intervals,risk,a,True,max_splits)
        right = sign_certificate(intervals,risk,b,False,max_splits)
        result["cox_trial_bracket"] = {"limits":list(map(str,bracket)),
                                       "verified_strictly_inside":left is not None and right is not None,
                                       "positive_left_margin":str(left) if left is not None else None,
                                       "negative_right_margin":str(right) if right is not None else None}
        if len(risk) == 1 and len(risk[0][1]) == 1:
            roots = one_event_range(intervals,risk[0][0],risk[0][1][0],bracket)
            if roots is not None:
                result["cox_sharp_endpoint_enclosures"] = [list(map(str, box)) for box in roots]
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", nargs="?", type=Path)
    p.add_argument("--bracket", nargs=2, type=F)
    p.add_argument("--splits", type=int, default=32, help="subdivision budget per Cox bracket endpoint")
    p.add_argument("--outer-only", action="store_true", help="use quadratic-time rank enclosures")
    args = p.parse_args()
    if args.splits < 0:
        p.error("nonnegative --splits required")
    data = json.loads(args.file.read_text(), parse_float=F) if args.file else EXAMPLE
    print(json.dumps(summarize(data,args.bracket,args.splits,args.outer_only), ensure_ascii=False, indent=2))
