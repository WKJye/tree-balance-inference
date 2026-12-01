"""Influence variance and leading multinomial bias on a fixed positive support."""

from fractions import Fraction as Q
from itertools import combinations
from math import sqrt
from pathlib import Path
from statistics import NormalDist
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E07-2"))
from verify_balance import Tree, anchored_distance, pair_sums, ratio


def directional_derivatives(tree, p, v):
    """Exact first and second derivatives along p+t*v, on the same support."""
    if set(p) != set(v) or sum(p.values()) != 1 or sum(v.values()) != 0:
        raise ValueError("p and v must represent a probability and a tangent direction")
    if len(p) < 2 or any(x <= 0 for x in p.values()):
        raise ValueError("specify at least two positive support masses")
    total = tree.subtree_masses(p)
    change = tree.subtree_masses(v)
    w = (1 - sum(x**3 for x in p.values())) / 3
    dw = -sum(p[i]**2 * v[i] for i in p)
    ddw = -2 * sum(p[i] * v[i]**2 for i in p)
    num = dn = ddn = 0
    for i, j in combinations(p, 2):
        if (i, j) not in tree.sides:
            continue
        ci, cj = tree.sides[i, j]
        a, b = total[ci], total[cj]
        da, db = change[ci], change[cj]
        z = a / (a + b)
        dz = (da - z*(da+db)) / (a+b)
        ddz = -2*dz*(da+db)/(a+b)
        beta = 4*z*(1-z)
        d_beta = 4*(1-2*z)*dz
        dd_beta = 4*(1-2*z)*ddz - 8*dz**2
        kernels = {k: anchored_distance(tree, i, j, k) for k in p}
        k0 = sum(p[k]*d for k, d in kernels.items())
        dk = sum(v[k]*d for k, d in kernels.items())
        product = p[i]*p[j]
        d_product = v[i]*p[j] + p[i]*v[j]
        g = product*k0
        dg = d_product*k0 + product*dk
        ddg = 2*v[i]*v[j]*k0 + 2*d_product*dk
        num += g*beta
        dn += dg*beta + g*d_beta
        ddn += ddg*beta + 2*dg*d_beta + g*dd_beta
    theta = num/w
    first = (dn - theta*dw)/w
    second = (ddn - theta*ddw - 2*first*dw)/w
    return theta, first, second


def multinomial_terms(tree, p):
    """Return F(p), n*asymptotic variance, n*leading bias for integer sample size n."""
    terms = []
    for i in p:
        direction = {k: int(k == i) - mass for k, mass in p.items()}
        theta, grad, curvature = directional_derivatives(tree, p, direction)
        terms.append((p[i], grad, curvature))
    return theta, sum(w*g*g for w, g, h in terms), sum(w*h for w, g, h in terms)/2


def estimate_cells(tree, counts, alpha=0.05):
    """Regular-support fit; counts must include every known positive category."""
    if not 0 < alpha < 1 or any(not isinstance(n, int) or n <= 0 for n in counts.values()):
        raise ValueError("require 0 < alpha < 1 and all known positive categories observed")
    if len(counts) < 2 or not set(counts).issubset(tree.parent):
        raise ValueError("need at least two supported tree nodes")
    n = sum(counts.values())
    theta, var, c = multinomial_terms(tree, {i: Q(x,n) for i,x in counts.items()})
    corrected = theta - c/n
    se = sqrt(float(var/n))
    radius = NormalDist().inv_cdf(1-alpha/2)*se
    interval = (float(corrected)-radius, float(corrected)+radius) if var > 0 else None
    return {"plug_in": theta, "corrected": corrected, "se": se, "asymptotic_interval": interval}


if __name__ == "__main__":
    tree = Tree({0: None, 1: 0, 2: 0}, {1: 1, 2: 3})
    for a in (Q(1, 10), Q(1, 2), Q(4, 5)):
        p = {1: a, 2: 1-a}
        theta, variance, bias = multinomial_terms(tree, p)
        assert (theta, variance, bias) == (4*a*(1-a), 16*a*(1-a)*(1-2*a)**2, -4*a*(1-a))
    assert estimate_cells(tree, {1: 10, 2: 10})["asymptotic_interval"] is None
    assert estimate_cells(tree, {1: 16, 2: 4})["asymptotic_interval"] is not None
    # Compare the derivatives with the direct finite-tree definition for a tree
    # with ancestral self mass and unequal branch lengths.
    tree = Tree({0: None, 1: 0, 2: 0, 3: 2, 4: 2}, {1: 5, 2: 1, 3: 3, 4: 2})
    p = {1: Q(1,4), 2: Q(1,8), 3: Q(1,4), 4: Q(3,8)}
    v = {1: 1, 2: -1, 3: 1, 4: -1}
    f, g, h = directional_derivatives(tree, p, v)
    def score(t):
        return ratio(pair_sums(tree, {i: m+t*v[i] for i,m in p.items()}, "averaged"))
    t = Q(1, 10**7)
    assert f == score(0) and abs((score(t)-score(-t))/(2*t)-g) < Q(1,10**9)
    assert abs((score(t)+score(-t)-2*f)/t**2-h) < Q(1,10**9)
    print("Two-leaf bias and variance identities and full-tree derivatives verified.")
