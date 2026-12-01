"""Exact projection for the two candidate topologies in the E07-3 worked example."""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E07-2"))
from verify_balance import Tree, pair_sums, ratio
from verify_single_clone_examples import power_coefficients


def binomial_tail(n, p, indices):
    a, b = p.numerator, p.denominator
    return F(sum(comb(n, j) * a**j * (b-a)**(n-j) for j in indices), b**n)


def probability_band(n, x, alpha, denominator=1000):
    """Round the equal-tail Clopper–Pearson limits outward to a rational mesh."""
    def outward_lower(x):
        if x == 0:
            return F(0)
        left, right = 0, denominator
        while right - left > 1:
            mid = (left + right) // 2
            if binomial_tail(n, F(mid, denominator), range(x, n+1)) <= alpha / 2:
                left = mid
            else:
                right = mid
        return F(left, denominator)

    return outward_lower(x), 1 - outward_lower(n-x)


def evaluation(shape, e, a, length):
    """Return the full score, pruned score and positive clearing denominator."""
    x, y = (1-e)*a, (1-e)*(1-a)
    w = (x+y)*(x+e)*(y+e)
    def split(u, v):
        return 4*u*v/(u+v)**2

    common = 2*length+1
    if shape == "fork":
        ab = x*y*(x+y + e*2*length/common)
        ax = x*e*(x+e + y*(1+length)/common)
        bx = y*e*(y+e + x*(1+length)/common)
        assert ab+ax+bx == w
        full = (ab*split(x, y) + ax*split(x, e) + bx*split(y, e))/w
        return full, 4*a*(1-a), w**3
    if shape == "chain":
        ab = x*y*(x+y + e*length/common)
        return 4*e*(1-e)*(1-ab/w), F(0), w**3
    raise ValueError(shape)


def direct_score(shape, e, a, length):
    parent = {"R": None, "A": "R", "B": "R" if shape == "fork" else "A", "H": "R"}
    tree = Tree(parent, {"A": length, "B": length, "H": F(1)})
    full = {"A": (1-e)*a, "B": (1-e)*(1-a), "H": e}
    old = {"A": a, "B": 1-a}
    return ratio(pair_sums(tree, full, "averaged")), ratio(pair_sums(tree, old, "averaged"))


def bernstein(values):
    """Bernstein coefficients on [0,1] from equispaced values of a polynomial."""
    power = power_coefficients(list(values))
    n = len(power)-1
    return [sum(power[j]*F(comb(i,j), comb(n,j)) for j in range(i+1)) for i in range(n+1)]


def tensor_coefficients(rows):
    columns = zip(*(bernstein(row) for row in rows))
    return tuple(zip(*(bernstein(column) for column in columns)))


def split_curve(values):
    """de Casteljau split at the midpoint, preserving exact rational coefficients."""
    left, right = [values[0]], [values[-1]]
    while len(values) > 1:
        values = [(a+b)/2 for a,b in zip(values, values[1:])]
        left.append(values[0])
        right.append(values[-1])
    return tuple(left), tuple(reversed(right))


def split_patch(matrix, axis):
    if axis == 0:
        halves = [split_curve(list(col)) for col in zip(*matrix)]
        return [tuple(zip(*(pair[i] for pair in halves))) for i in (0,1)]
    halves = [split_curve(list(row)) for row in matrix]
    return [tuple(pair[i] for pair in halves) for i in (0,1)]


def certified_range(shape, e_band, a_band, l_band, pruning=False, tolerance=F(1,100000)):
    def target(e, a, length):
        full, old, denom = evaluation(shape, e, a, length)
        return full-old if pruning else full, denom

    # Each patch stores numerator and denominator Bernstein coefficients, plus
    # its real parameter box. Corners are feasible, coefficient ratios bound the patch.
    patches = []
    best_low = best_high = None

    def add(numer, denom, e_box, a_box, length, depth):
        nonlocal best_low, best_high
        ratios = []
        for nr,dr in zip(numer,denom):
            for v,d in zip(nr,dr):
                assert d > 0
                ratios.append(v/d)
        corners = [(target(x,y,length)[0],(x,y,length)) for x,y in product(e_box,a_box)]
        best_low = min(corners if best_low is None else [best_low]+corners)
        best_high = max(corners if best_high is None else [best_high]+corners)
        patches.append((min(ratios),max(ratios),numer,denom,e_box,a_box,length,depth))

    # The score is affine in length/(2*length+1) for each e,a. At each endpoint
    # of length, D=w^3 clears the abundance denominators (separate degrees <=11).
    degree = 11
    e_grid = [e_band[0] + (e_band[1]-e_band[0])*j/degree for j in range(degree+1)]
    a_grid = [a_band[0] + (a_band[1]-a_band[0])*j/degree for j in range(degree+1)]
    for length in l_band:
        rows = [[target(e,a,length) for a in a_grid] for e in e_grid]
        numer = tensor_coefficients([[v*d for v,d in row] for row in rows])
        denom = tensor_coefficients([[d for v,d in row] for row in rows])
        add(numer,denom,e_band,a_band,length,0)

    while True:
        i_min = min(range(len(patches)),key=lambda i: patches[i][0])
        i_max = max(range(len(patches)),key=lambda i: patches[i][1])
        low, high = patches[i_min][0], patches[i_max][1]
        gap_low, gap_high = best_low[0]-low, high-best_high[0]
        assert min(gap_low,gap_high) >= 0
        if max(gap_low,gap_high) <= tolerance:
            return (low,best_low), (high,best_high)
        _,_,np,dp,ee,aa,length,depth = patches.pop(i_min if gap_low >= gap_high else i_max)
        axis = depth % 2
        par = ee if axis==0 else aa
        mid = sum(par)/2
        for n,d,sub in zip(split_patch(np,axis),split_patch(dp,axis),
                           [(par[0],mid),(mid,par[1])]):
            add(n,d,sub if axis==0 else ee,aa if axis==0 else sub,length,depth+1)


def family():
    alpha = F(1,80)  # Four simultaneous marginal noncoverage budgets.
    e = probability_band(200, 8, alpha)
    a = probability_band(200, 136, alpha)
    u = probability_band(200, 110, alpha)
    length = tuple(x/(1-x) for x in u)
    diagnostic = probability_band(10, 5, alpha)
    keep = [shape for shape, rate in [("fork",F(3,5)),("chain",F(2,5))]
            if diagnostic[0] <= rate <= diagnostic[1]]
    return e, a, length, keep


def main():
    e,a,length,shapes = family()
    print("e",e,"a",a,"old edge length",length,"accepted",shapes)
    assert shapes == ["fork","chain"]
    report = 4*F(136,200)*(1-F(136,200))
    for shape in shapes:
        for point in product((*e, sum(e)/2), (*a, sum(a)/2), (*length, sum(length)/2)):
            assert evaluation(shape,*point)[:2] == direct_score(shape,*point)
    for pruning in (False,True):
        all_bounds = []
        for shape in shapes:
            bounds = certified_range(shape,e,a,length,pruning)
            print(shape, "pruning" if pruning else "true",
                  [(round(float(outer),9),round(float(wit[0]),9),wit[1]) for outer,wit in bounds])
            all_bounds.append(bounds)
        low, high = min(b[0][0] for b in all_bounds), max(b[1][0] for b in all_bounds)
        if not pruning:
            assert low == min(b[0][1][0] for b in all_bounds)
            assert high == max(b[1][1][0] for b in all_bounds)
            assert all_bounds[1][1][0] < F(114,1000) < F(641,1000) < all_bounds[0][0][0]
            print("true minus reported", tuple(round(float(x-report),8) for x in (low,high)))
    # Exhaust the count outcomes of each binomial panel at representative model points.
    for n, p in [(200,F(1,25)),(200,F(17,25)),(200,F(11,20)),(10,F(3,5)),(10,F(2,5))]:
        # Exact inversion: a given true p is admitted iff both tails meet the level.
        pmf = [binomial_tail(n,p,[x]) for x in range(n+1)]
        left, cov = F(0), F(0)
        for mass in pmf:
            if left+mass >= F(1,160) and 1-left >= F(1,160):
                cov += mass
            left += mass
        assert cov >= 1-F(1,80)
        print("marginal coverage",n,str(p),round(float(cov),8))


if __name__ == "__main__":
    main()
