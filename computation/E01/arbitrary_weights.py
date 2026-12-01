"""Shared scoring dependencies extracted from the baseline repository."""

import argparse

import json

from decimal import Context, Decimal, ROUND_HALF_EVEN

from fractions import Fraction

from functools import cache

from math import gcd, lcm

def log_interval(value, precision):
    """The two neighbours of a correctly rounded decimal natural logarithm."""
    context = Context(prec=precision, rounding=ROUND_HALF_EVEN)
    rounded = Decimal(value).ln(context=context)
    return Fraction(context.next_minus(rounded)), Fraction(context.next_plus(rounded))

def clades(witness):
    """Internal descendant sets uniquely determine an unordered labelled tree."""
    result = set()

    def visit(node):
        if isinstance(node, int):
            return 1 << (node - 1)
        mask = 0
        for child in node:
            mask |= visit(child)
        result.add(mask)
        return mask

    visit(witness)
    return result

class ScoreTable:
    def __init__(self, weights, bits):
        self.weights = weights
        self.n = len(weights)
        self.all_leaves = (1 << self.n) - 1
        self.scale = 1 << bits
        self.mass = [0] * (1 << self.n)
        for mask in range(1, 1 << self.n):
            lowest = mask & -mask
            self.mass[mask] = self.mass[mask ^ lowest] + weights[lowest.bit_length() - 1]
        self.terms = {}
        self.log_interval = cache(log_interval)
        self.precision = (self.scale * self.mass[-1]).bit_length() // 3 + 16

    def term(self, mass, arity):
        """Integer within 1 of scale * mass * ln(mass)/ln(arity)."""
        if mass == 1:
            return 0
        key = (mass, arity)
        if key in self.terms:
            return self.terms[key]
        precision = self.precision
        while True:
            low, high = self.log_interval(mass, precision)
            base_low, base_high = self.log_interval(arity, precision)
            low *= self.scale * mass / base_high
            high *= self.scale * mass / base_low
            rounded = round((low + high) / 2)
            if low >= rounded - 1 and high <= rounded + 1:
                self.terms[key] = rounded
                return rounded
            precision *= 2

    def optimize_linear(self, num, den, minimize, reference=None, distance_charge=0):
        """Optimize the linear score, optionally charging for each differing clade."""
        mass = self.mass

        @cache
        def tree(mask):
            size = mask.bit_count()
            if size == 1:
                return 0, 0
            best = None
            chosen_arity = None
            for arity in range(2, size + 1):
                value = den * self.term(mass[mask], arity) - num * mass[mask]
                if reference is not None:
                    value += den * distance_charge * (-1 if mask in reference else 1)
                value += forest(mask, arity, arity)[0]
                if best is None or (value < best if minimize else value > best):
                    best, chosen_arity = value, arity
            return best, chosen_arity

        @cache
        def forest(mask, count, arity):
            # Each block contributes its best tree and its charge at the parent.
            if count == 1:
                return tree(mask)[0] - den * self.term(mass[mask], arity), mask
            anchor = mask & -mask
            available = mask ^ anchor
            best = None
            chosen_block = None
            # Enumerate the nonempty remainder. The complementary first block
            # contains the smallest leaf, so each unordered partition occurs once.
            remainder = available
            while remainder:
                if remainder.bit_count() >= count - 1:
                    block = mask ^ remainder
                    value = forest(block, 1, arity)[0] + forest(remainder, count - 1, arity)[0]
                    if best is None or (value < best if minimize else value > best):
                        best, chosen_block = value, block
                remainder = (remainder - 1) & available
            return best, chosen_block

        def recover(mask):
            arity = tree(mask)[1]
            if not arity:
                return mask.bit_length(), 0, 0
            numerator = self.term(mass[mask], arity)
            path_length = mass[mask]
            children = []
            remainder = mask
            for count in range(arity, 0, -1):
                block = forest(remainder, count, arity)[1]
                subtree, sub_numerator, sub_length = recover(block)
                children.append(subtree)
                numerator += sub_numerator - self.term(mass[block], arity)
                path_length += sub_length
                remainder ^= block
            return tuple(children), numerator, path_length

        residual = tree(self.all_leaves)[0]
        witness, numerator, path_length = recover(self.all_leaves)
        difference = 0
        if reference is not None:
            residual += den * distance_charge * len(reference)
            difference = len(clades(witness) ^ reference)
        assert residual == den * (numerator + distance_charge * difference) - num * path_length
        forest.cache_clear()
        tree.cache_clear()
        return residual, Fraction(numerator, path_length), witness

    def extremum(self, minimize):
        total = self.mass[-1]
        max_length = (self.n - 1) * total
        denominator = max_length * max_length + 1
        lo, hi = -3 * denominator, (self.scale + 3) * denominator
        evaluations = 0
        # Unscaled integer-numerator ratios differ by at least 1/max_length².
        while hi - lo > 1:
            mid = (lo + hi) // 2
            residual, ratio, witness = self.optimize_linear(mid, denominator, minimize)
            evaluations += 1
            if residual == 0:
                break
            if residual > 0:
                lo = mid
            else:
                hi = mid
        else:
            feasible_side = hi if minimize else lo
            _, ratio, witness = self.optimize_linear(feasible_side, denominator, minimize)
            evaluations += 1
        # Distinct labelled trees differ in at least one clade. If the witness
        # still wins after giving every competitor this advantage per clade,
        # its true score is strictly separated even after the log errors.
        reference = clades(witness)
        witness_length = sum(self.mass[mask] for mask in reference)
        numerator_error = 3 * self.n - 3
        charge = numerator_error * (witness_length + max_length) // witness_length + 1
        margin_residual, _, _ = self.optimize_linear(
            ratio.numerator, ratio.denominator, minimize, reference=reference,
            distance_charge=-charge if minimize else charge,
        )
        assert margin_residual <= 0 if minimize else margin_residual >= 0
        certified_unique = margin_residual == 0
        certified_residual = Fraction(margin_residual, ratio.denominator)
        ratio /= self.scale
        error = Fraction(3 * self.n - 3, self.scale * total)
        return {
            "interval": (max(Fraction(0), ratio - error), min(Fraction(1), ratio + error)),
            "surrogate_optimum": ratio,
            "witness": witness,
            "true_unique_proved": certified_unique,
            "clade_penalty": charge,
            "penalized_residual": certified_residual,
            "witness_additive_error": Fraction(0) if certified_unique else min(Fraction(1), 2 * error),
            "linear_evaluations": evaluations + 1,
        }
