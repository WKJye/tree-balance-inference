"""Shared scoring dependencies extracted from the baseline repository."""

from fractions import Fraction as F

from itertools import combinations

from random import Random

class Tree:
    """A finite rooted tree with positive incoming lengths except at its root."""

    def __init__(self, parent, length):
        self.parent = parent
        self.length = length
        self.children = {x: [] for x in parent}
        self.path = {}
        self.height = {}
        for x, ancestor in parent.items():
            if ancestor is not None:
                self.children[ancestor].append(x)
                assert length[x] > 0
            chain = [x]
            while parent[chain[-1]] is not None:
                chain.append(parent[chain[-1]])
            self.path[x] = chain[::-1]
            self.height[x] = sum(length[v] for v in chain[:-1])
        self.root, = (x for x in parent if parent[x] is None)
        self.distance = {(x, x): 0 for x in parent}
        self.sides = {}
        for x, y in combinations(parent, 2):
            left, right = self.path[x], self.path[y]
            common = 0
            while common < min(len(left), len(right)) and left[common] == right[common]:
                common += 1
            lca = left[common - 1]
            self.distance[x, y] = self.distance[y, x] = (
                self.height[x] + self.height[y] - 2 * self.height[lca]
            )
            if common < min(len(left), len(right)):
                self.sides[x, y] = self.sides[y, x] = (left[common], right[common])

    def subtree_masses(self, p):
        total = dict.fromkeys(self.parent, F(0))
        for x, mass in p.items():
            if mass:
                for ancestor in self.path[x]:
                    total[ancestor] += mass
        return total

    def reduced(self, p, suppress, retain_root):
        """Keep the support and its connecting paths, optionally removing unary points."""
        occupied = {a for x in p if p[x] > 0 for a in self.path[x]}
        keep = {
            a for a in occupied
            if (not suppress or p.get(a, 0) or (a == self.root and retain_root)
                or sum(c in occupied for c in self.children[a]) >= 2)
        }
        parent, length = {}, {}
        for x in keep:
            ancestor = next((v for v in reversed(self.path[x][:-1]) if v in keep), None)
            parent[x] = ancestor
            if ancestor is not None:
                length[x] = self.height[x] - self.height[ancestor]
        return Tree(parent, length)

def normalize(weights):
    total = sum(weights.values())
    return {x: F(value, total) for x, value in weights.items() if value}

def evenness(a, b):
    return 4 * a * b / (a + b) ** 2

def anchored_distance(tree, x, y, anchor):
    distance = tree.distance
    perimeter = distance[x, y] + distance[x, anchor] + distance[y, anchor]
    return F(2 * distance[x, y], perimeter) if perimeter else F(0)

def pair_sums(tree, p, metric):
    """Compute (N, W) directly from distinct positive-mass pairs."""
    total = tree.subtree_masses(p)
    support = [x for x in p if p[x]]
    numerator = denominator = F(0)
    for x, y in combinations(support, 2):
        if metric == "path":
            distance = tree.distance[x, y]
        elif metric == "root":
            distance = anchored_distance(tree, x, y, tree.root)
        elif metric == "averaged":
            distance = sum(p[z] * anchored_distance(tree, x, y, z) for z in support)
        else:
            raise ValueError(metric)
        weight = p[x] * p[y] * distance
        denominator += weight
        if (x, y) in tree.sides:
            i, j = tree.sides[x, y]
            numerator += weight * evenness(total[i], total[j])
    return numerator, denominator

def ratio(sums):
    numerator, denominator = sums
    return numerator / denominator if denominator else F(0)
