"""Finite-sample projected binomial intervals, exact probabilities and bias checks."""

from fractions import Fraction as Q
from math import comb


def tail(x, n, p, upper):
    terms = range(x,n+1) if upper else range(x+1)
    a, b = p.numerator, p.denominator
    return Q(sum(comb(n,j)*a**j*(b-a)**(n-j) for j in terms), b**n)


def cp_bounds(x, n, alpha, bits=28):
    """Round both binomial tail-inversion endpoints outwards on a dyadic grid."""
    def endpoint(upper_tail):
        lo, hi = Q(0), Q(1)
        for _ in range(bits):
            mid = (lo+hi)/2
            probability = tail(x,n,mid,upper_tail)
            if (upper_tail and probability < alpha/2) or (not upper_tail and probability > alpha/2):
                lo = mid
            else:
                hi = mid
        return lo if upper_tail else hi
    return 0 if x == 0 else endpoint(True), 1 if x == n else endpoint(False)


def projected(interval, a, b):
    lo, hi = interval
    left, right = max(0,(lo-a)/b), min(1,(hi-a)/b)
    if left > right:
        # A reported interval for every data set, including incompatible observations.
        return Q(0), Q(1)
    f = lambda p: 4*p*(1-p)
    return min(f(left),f(right)), f(max(left,min(Q(1,2),right)))


if __name__ == "__main__":
    n = 24
    bounds = [cp_bounds(x,n,Q(1,20)) for x in range(n+1)]
    for label, a, b in (("cells",Q(0),Q(1)), ("reads",Q(0),Q(1,2))):
        intervals = [projected(pair,a,b) for pair in bounds]
        for p in (Q(1,2), Q(4,5)):
            r, truth = a+b*p, 4*p*(1-p)
            coverage = mean_width = mean_unbiased = 0
            for x,(lo,hi) in enumerate(intervals):
                weight = comb(n,x)*r**x*(1-r)**(n-x)
                rhat = Q(x,n)
                phat = (rhat-a)/b
                varhat = rhat*(1-rhat)/((n-1)*b*b)
                mean_unbiased += weight*4*(phat*(1-phat)+varhat)
                mean_width += weight*(hi-lo)
                coverage += weight*(lo<=truth<=hi)
            assert mean_unbiased == truth and coverage >= Q(19,20)
            print(label, "p", p, "coverage", f"{float(coverage):.6f}",
                  "mean width", f"{float(mean_width):.6f}", "unbiased mean", mean_unbiased)
