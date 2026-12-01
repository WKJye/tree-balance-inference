"""Shared scoring dependencies extracted from the baseline repository."""

import argparse

from dataclasses import dataclass

from fractions import Fraction

from heapq import heapify, heappop, heappush

import json

from math import gcd, lcm

from pathlib import Path

import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E01"))

from arbitrary_weights import ScoreTable, clades

@dataclass
class Choice:
    tree: object
    numerator: int
    depth: int

class Branch:
    def __init__(self, labels, masses, flexible, binary, bits, term):
        self.labels = labels
        self.masses = masses
        self.degree = d = len(masses)
        self.binary = binary and d >= 3
        self.flexible = flexible and d >= 3 and not self.binary
        self.table = None
        total = sum(masses)
        star = tuple(range(1, d+1))
        numerator = term(total, d) - sum(term(m, d) for m in masses) if d >= 2 else 0
        self.star = Choice(star, numerator, total)
        self.choices = [self.star]
        if self.binary:
            binary_num = term(total, 2) - sum(term(m, 2) for m in masses)
            self.forced = {}
            for minimize in (False, True):
                sign = -1 if minimize else 1
                heap = [(sign*m, j, j) for j, m in enumerate(masses, 1)]
                heapify(heap)
                depth = 0
                label = d
                while len(heap) > 1:
                    a, _, left = heappop(heap)
                    b, _, right = heappop(heap)
                    label += 1
                    depth += sign*(a+b)
                    heappush(heap, (a+b, label, (left, right)))
                self.forced[minimize] = Choice(heap[0][2], binary_num, depth)
        if self.flexible and d == 3:
            binary = term(total, 2) - sum(term(m, 2) for m in masses)
            for single in range(3):
                pair = tuple(j+1 for j in range(3) if j != single)
                pair_mass = total - masses[single]
                self.choices.append(Choice((single+1, pair), binary, total+pair_mass))
        if self.flexible and d > 3:
            self.table = ScoreTable(masses, bits)

    def choose(self, p, q, minimize, reference=None, penalty=0):
        if self.binary:
            choice = self.forced[minimize]
            return q*choice.numerator - p*choice.depth, choice
        if self.table is not None:
            residual, ratio, witness = self.table.optimize_linear(
                p, q, minimize, reference=reference, distance_charge=penalty)
            depth = sum(self.table.mass[mask] for mask in clades(witness))
            numerator = ratio * depth
            assert numerator.denominator == 1
            return residual, Choice(witness, numerator.numerator, depth)

        def residual(choice):
            value = q * choice.numerator - p * choice.depth
            if reference is not None:
                value += q * penalty * len(clades(choice.tree) ^ reference)
            return value

        select = min if minimize else max
        best = select(self.choices, key=residual)
        return residual(best), best

class Refinements:
    def __init__(self, parents, weights, *, soft=None, binary=(), bits=32):
        parents, weights = list(parents), list(weights)
        self.n = n = len(parents)
        if n < 2 or len(weights) != n:
            raise ValueError("Supply at least two nodes and one own mass per node.")
        if type(bits) is not int or bits < 1:
            raise ValueError("bits must be a positive integer.")
        if any(isinstance(x, (float, bool)) for x in weights):
            raise ValueError("Use exact integers, Fractions or decimal/fraction strings.")
        weights = [Fraction(x) for x in weights]
        if min(weights) < 0 or not max(weights):
            raise ValueError("Own masses must be nonnegative with positive total.")
        den = lcm(*(w.denominator for w in weights))
        scaled = [w.numerator * (den // w.denominator) for w in weights]
        common = gcd(*scaled)
        self.weights = [w // common for w in scaled]
        self.parents = parents
        if any(type(p) is not int or not 0 <= p <= n for p in parents) or parents.count(0) != 1:
            raise ValueError("Use one root (0) and parent labels from 1 to n.")
        children = [[] for _ in range(n)]
        for i, p in enumerate(parents):
            if p:
                children[p-1].append(i)
        order = [parents.index(0)]
        for i in order:
            order.extend(children[i])
        if len(order) != n:
            raise ValueError("The observed tree must be connected.")
        if any(not children[i] and not self.weights[i] for i in range(n)):
            raise ValueError("Every observed leaf needs positive own mass.")
        soft = set(range(1, n+1)) if soft is None else set(soft)
        binary = set(binary)
        if any(type(v) is not int or not 1 <= v <= n for v in soft | binary):
            raise ValueError("Unknown flexible or binary-vertex label.")
        self.bits, self.scale = bits, 1 << bits
        term = ScoreTable([1, 1], bits).term
        mass = self.weights.copy()
        self.sites = []
        for v in reversed(order):
            if not children[v]:
                continue
            sizes = [mass[j] for j in children[v]]
            labels = [j+1 for j in children[v]]
            self.sites.append((v+1, Branch(labels, sizes, v+1 in soft, v+1 in binary, bits, term)))
            mass[v] += sum(sizes)
        self.den_min = sum(s.star.depth for _, s in self.sites)
        self.den_max = sum(s.star.depth * (s.degree-1 if s.flexible or s.binary else 1)
                           for _, s in self.sites)
        self.error = sum(3*(s.degree-1) if s.flexible else s.degree+1
                         for _, s in self.sites if s.degree >= 2)

    def oracle(self, p, q, minimize, refs=None, penalty=0):
        residual = 0
        choices = []
        for i, (_, site) in enumerate(self.sites):
            ref = refs[i] if refs is not None and site.flexible else None
            value, choice = site.choose(p, q, minimize, ref, penalty)
            residual += value
            choices.append(choice)
        return residual, choices

    def triple_sweep(self, minimize):
        """Exact rational surrogate at all sites by one sorted threshold sweep."""
        switches = []
        winners = []
        for i, (_, site) in enumerate(self.sites):
            initial = site.forced[minimize] if site.binary else site.star
            if site.flexible:
                select = max if minimize else min
                binary = select(site.choices[1:], key=lambda item: item.depth)
                threshold = Fraction(binary.numerator - site.star.numerator,
                                     binary.depth - site.star.depth)
                initial, after = (site.star, binary) if minimize else (binary, site.star)
                switches.append((threshold, i, after))
            winners.append(initial)
        numerator = sum(x.numerator for x in winners)
        depth = sum(x.depth for x in winners)
        for threshold, i, after in sorted(switches, key=lambda x: x[0]):
            if numerator <= threshold*depth:
                break
            old = winners[i]
            numerator += after.numerator-old.numerator
            depth += after.depth-old.depth
            winners[i] = after
        return winners

    def encode_witness(self, choices):
        """Build the parent array and the exact log expression of the selected tree."""
        parents = self.parents.copy()
        terms = {}
        perfect = True
        for (v, site), choice in zip(self.sites, choices):
            # Long combs can occur at a single obligatory binary site.
            stack = [(v, choice.tree)]
            splits = []
            local_mass = dict(zip(site.labels, site.masses))
            while stack:
                here, children = stack.pop()
                child_ids = []
                for node in children:
                    if isinstance(node, int):
                        label = site.labels[node-1]
                        parents[label-1] = here
                    else:
                        parents.append(here)
                        label = len(parents)
                        stack.append((label, node))
                    child_ids.append(label)
                splits.append((here, child_ids))
            for label, child_ids in reversed(splits):
                masses = [local_mass[j] for j in child_ids]
                d, s = len(masses), sum(masses)
                local_mass[label] = s
                if d >= 2:
                    terms[d, s] = terms.get((d, s), 0) + s
                    for mass in masses:
                        terms[d, mass] = terms.get((d, mass), 0) - mass
                if d < 2 or len(set(masses)) > 1:
                    perfect = False
        expr = [[d, m, c] for (d, m), c in sorted(terms.items()) if m != 1 and c]
        return parents, expr, perfect

    def extremum(self, minimize):
        small = all(s.table is None for _, s in self.sites)
        if small:
            choices = self.triple_sweep(minimize)
        else:
            grid = self.den_max**2 + 1
            lo, hi = -self.error*grid, (self.scale+self.error)*grid
            while hi-lo > 1:
                mid = (lo+hi)//2
                residual, choices = self.oracle(mid, grid, minimize)
                if residual == 0:
                    break
                if residual > 0:
                    lo = mid
                else:
                    hi = mid
            else:
                _, choices = self.oracle(hi if minimize else lo, grid, minimize)
        depth = sum(x.depth for x in choices)
        numerator = sum(x.numerator for x in choices)
        r = Fraction(numerator, depth)
        refs = [clades(c.tree) if s.flexible else None for c, (_, s) in zip(choices, self.sites)]
        k = self.error * (depth+self.den_max)//depth+1
        margin, _ = self.oracle(r.numerator, r.denominator, minimize, refs,
                                -k if minimize else k)
        unique_reduced = margin == 0
        unique = unique_reduced and not any(s.binary for _, s in self.sites)
        gap = Fraction(self.error, self.scale*self.den_min)
        lo = max(Fraction(), r/self.scale-gap)
        hi = min(Fraction(1), r/self.scale+gap)
        parents, terms, perfect = self.encode_witness(choices)
        endpoint = (not minimize and perfect) or (minimize and not terms)
        if endpoint:
            lo = hi = Fraction(int(perfect))
        witness_exact = unique_reduced or endpoint
        if small:
            # True binary alternatives at a trichotomy have identical entropy
            # numerators. Ties between pairs of equal mass do not spoil this test.
            certified = True
            for (_, site), choice in zip(self.sites, choices):
                if not site.flexible:
                    continue
                binary = (max if minimize else min)(site.choices[1:], key=lambda x: x.depth)
                delta = binary.numerator-site.star.numerator
                extra = binary.depth-site.star.depth
                positive = delta-8 >= self.scale*hi*extra
                negative = delta+8 <= self.scale*lo*extra
                choose_binary = choice is not site.star
                certified &= negative if choose_binary == minimize else positive
            witness_exact |= certified
        return dict(interval=[lo, hi], parents=parents, log_terms=terms, weighted_depth=depth,
                    true_witness_proved=witness_exact, true_unique_proved=unique,
                    witness_additive_error=0 if witness_exact else min(1, 2*gap))

    def solve(self):
        return dict(integer_weights=self.weights, bits=self.bits,
                    minimum=self.extremum(True), maximum=self.extremum(False))
