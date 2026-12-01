"""Finite-sample joint coverage and a robust permutation test on eight synthetic patients."""

from fractions import Fraction as F
from itertools import combinations
from math import factorial


# The first four rows are in group A. All three detected clones are terminal.
COUNTS = (
    (670, 660, 670), (690, 650, 660), (620, 710, 670), (640, 680, 680),
    (1950, 30, 20), (1930, 40, 30), (1940, 35, 25), (1910, 50, 40),
)
OTHER = (0,) * 8  # Separate pooled detection audit, 6,000 cells per patient.
Q_RADIUS, E_CAP = F(1, 20), F(1, 800)
GAMMA = F(1, 100)


def patient_interval(counts, other):
    if other:
        # The zero-count confidence rule falls back to the entire parameter space.
        return F(0), F(1)
    q_floor = [max(F(0), F(k, sum(counts)) - Q_RADIUS) for k in counts]
    a = min(q_floor)
    lower = max(F(0), 4*a*(1-a) - 96*E_CAP)
    upper = min(F(1), 5*(1 - (1-E_CAP)*max(q_floor)))
    return lower, upper


def linear_bounds(coefficients, intervals):
    lo = hi = F(0)
    for weight, (a, b) in zip(coefficients, intervals):
        lo += weight * (a if weight >= 0 else b)
        hi += weight * (b if weight >= 0 else a)
    return lo, hi


def contrast(group):
    return tuple(F(1, 4) if i in group else F(-1, 4) for i in range(8))


def main():
    # Hoeffding + union bound for 8 x 3 conditional frequencies. A rational
    # Taylor lower bound for exp(10) certifies the tail comparison exactly.
    assert all(len(row) == 3 and sum(row) == 2000 for row in COUNTS)
    exponent = 2 * 2000 * Q_RADIUS**2
    exp_lower = sum(exponent**j / factorial(j) for j in range(11))
    assert 48 / exp_lower < GAMMA / 2
    assert 8 * (1-E_CAP)**6000 < GAMMA / 2

    boxes = [patient_interval(row, other) for row, other in zip(COUNTS, OTHER)]
    observed = contrast(range(4))
    difference = linear_bounds(observed, boxes)
    assert min(b[0] for b in boxes[:4]) > max(b[1] for b in boxes[4:])
    assert difference[0] > 0

    # The observed difference is positive everywhere. For each balanced
    # assignment, can either signed contrast reach the observed difference?
    assignments = tuple(combinations(range(8), 4))
    possible = []
    for group in assignments:
        candidate = contrast(group)
        for sign in (-1, 1):
            weights = [sign*x-y for x, y in zip(candidate, observed)]
            if linear_bounds(weights, boxes)[1] >= 0:
                possible.append(group)
                break
    assert possible == [(0, 1, 2, 3), (4, 5, 6, 7)]
    worst_p = F(len(possible), len(assignments))
    valid_p = min(1, GAMMA + worst_p)
    print("Simultaneous score enclosures:", boxes)
    print("Observed group mean difference, certified enclosure:", difference)
    print("Two-sided permutation p inside the enclosure:", worst_p)
    print("Measurement-adjusted p:", valid_p, float(valid_p))


if __name__ == "__main__":
    main()
