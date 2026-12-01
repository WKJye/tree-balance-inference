"""Compare feasible weak orders with a Cartesian grid, and check Cox edge cases."""
from fractions import Fraction as F
from itertools import product
from math import exp, log
from random import Random

from cohort_bounds import (EXAMPLE, Interval, cox_regime, cox_zero, feasible_orders,
                           midranks, one_event_range, rank_outer, rank_values, risk_sets,
                           score_outer, sign_certificate, summarize)


def check_orders():
    rng = Random(704)
    for _ in range(40):
        intervals = []
        for i in range(3):
            a,b = sorted(rng.choices(range(4), k=2))
            intervals.append(Interval(F(a,3),F(b,3), a==b or bool(rng.randrange(2)),
                                      a==b or bool(rng.randrange(2))))
        # Four grid steps per third accommodate all three distinct interior levels.
        grid = [F(k,12) for k in range(13)]
        choices = [[v for v in grid if ((v>x.lo or v==x.lo and x.left_closed)
                    and (v<x.hi or v==x.hi and x.right_closed))] for x in intervals]
        expected = {tuple(midranks(row)) for row in product(*choices)}
        witnesses = list(feasible_orders(intervals))
        actual = [tuple(midranks(row)) for row in witnesses]
        assert len(actual)==len(set(actual)) and set(actual)==expected
        y = rng.choices(range(3), k=3)
        for which, summary in enumerate(rank_outer(intervals,y)):
            exact = {rank_values(w,y)[which] for w in witnesses}
            assert (None in exact)==summary["undefined_possible"]
            exact.discard(None)
            if exact:
                lo,hi = map(F,summary["bounds_signed_square"])
                assert lo <= min(exact) <= max(exact) <= hi
            else:
                assert summary["bounds_signed_square"] is None
    common = [Interval(F(0),F(1)),Interval(F(1),F(1))]
    assert len(list(feasible_orders(common)))==2
    common[0] = Interval(F(0),F(1),True,False)
    assert len(list(feasible_orders(common)))==1
    assert rank_values([1,1],[2,3])==(None,None)


def check_cox():
    # One finite coefficient, a flat fit, and each separation direction.
    grp = risk_sets([1,2],[1,0])
    assert cox_regime([0,1],grp)=="-infinity"
    assert cox_regime([1,0],grp)=="+infinity"
    assert cox_regime([1,1],grp)==cox_regime([0,1],[])=="flat"
    # Two events tied at time 1 and a third event at time 2.
    risk = risk_sets([1,1,2,3],[1,1,1,0])
    x = [0,1,0,1]
    point = [Interval(F(v),F(v)) for v in x]
    assert cox_regime(x,risk)=="finite" and cox_zero(point,risk)==(F(-1,2),)*2
    for b in map(F,[-5,1,2]):
        # At the first risk set there are two zeros and two ones, and at the
        # second set one each. The analytic score is 1-3*exp(b)/(1+exp(b)).
        lo,hi = score_outer(point,risk,b)
        oracle = 1-3*exp(float(b))/(1+exp(float(b)))
        assert abs(float(lo)-oracle)<1e-14 and abs(float(hi)-oracle)<1e-14
    assert sign_certificate(point,risk,F(-5),True,0)>0
    assert sign_certificate(point,risk,F(0),False,0)>0
    # Endpoints alone miss the largest coefficient when one survivor varies.
    iv = [Interval(F(1,2),F(1,2)),Interval(F(0),F(3,10)),Interval(F(3,5),F(3,5))]
    (a,b),(c,d) = one_event_range(iv,[0,1,2],0,(F(0),F(25)))
    edges = [log(v/.1)/(v+.1) for v in [.2,.5]]
    assert float(a)<min(edges)<float(b)
    assert max(edges)<float(c)<log(3.5912)/.45912<float(d)
    assert max(b-a,d-c) < F(1,10000)


if __name__=="__main__":
    check_orders()
    check_cox()
    report = summarize(EXAMPLE,(F(0),F(25)))
    assert report["feasible_orders"]==5
    assert report["group1_minus_group0"]==["29/150","37/75"]
    for field, least in [("spearman","64/95"),("kendall_tau_b","49/90")]:
        assert report[field]["min"]["signed_square"]==least
        assert report[field]["max"]["signed_square"]=="1"
        assert not report[field]["undefined_possible"]
    assert report["cox_trial_bracket"]["verified_strictly_inside"]
    assert set(report["cox_regime_witnesses"])=={"finite"}
    print("40 independent weak-order checks, exact synthetic cohort bounds, "
          "Cox ties/separation/flat and nonvertex extremum checks passed.")
