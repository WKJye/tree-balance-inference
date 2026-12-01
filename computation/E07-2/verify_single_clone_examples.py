"""Shared scoring dependencies extracted from the baseline repository."""

from fractions import Fraction as F

from math import comb

from verify_balance import Tree, pair_sums, ratio

def power_coefficients(values):
    """Newton forward interpolation at i/n; return coefficients in powers of x."""
    n = len(values) - 1
    coefficients = [F(0)] * (n + 1)
    basis = [F(1)]
    for k in range(n + 1):
        for j, value in enumerate(basis):
            coefficients[j] += values[0] * value
        values = [y - x for x, y in zip(values, values[1:])]
        # binomial(n*x,k+1) = binomial(n*x,k) * (n*x-k)/(k+1)
        following = [F(0)] * (len(basis) + 1)
        for j, value in enumerate(basis):
            following[j] -= value * k / (k + 1)
            following[j+1] += value * n / (k + 1)
        basis = following
    return coefficients
