"""Shared scoring dependencies extracted from the baseline repository."""

from math import fsum, inf, isclose, log

from random import Random

def evenness(masses, q):
    masses = [x for x in masses if x > 0]
    if len(masses) < 2:
        return 1.0
    total = fsum(masses)
    p = [x / total for x in masses]
    if q == 1:
        entropy = -fsum(x * log(x) for x in p)
    else:
        entropy = log(fsum(x**q for x in p)) / (1 - q)
    return entropy / log(len(p))

def score(parent, length, mass, q=1):
    """Node 0 is the root. Parent indices precede their children."""
    size = len(parent)
    depth = [0.0] * size
    children = [[] for _ in parent]
    ancestors = [[0]]
    for node in range(1, size):
        father = parent[node]
        children[father].append(node)
        depth[node] = depth[father] + length[node]
        ancestors.append(ancestors[father] + [node])
    edges = range(1, size)
    branch = list(mass)
    for child in reversed(edges):
        branch[parent[child]] += branch[child]
    mean_depth = fsum(length[e] * branch[e] for e in edges)
    if not mean_depth:
        return 1.0

    # On each open depth interval all crossing branches and their sizes are fixed.
    splits = sorted(set(depth))
    sections = []
    for left, right in zip(splits, splits[1:]):
        direct = [0.0] * size
        crossing = [[] for _ in parent]
        for e in edges:
            if depth[parent[e]] <= left < depth[e] and branch[e] > 0:
                direct[parent[e]] += branch[e]
                for j in ancestors[parent[e]]:
                    crossing[j].append(branch[e])
        sections.append((right - left, direct, [evenness(x, q) for x in crossing]))

    numerator = 0.0
    for k, outgoing in enumerate(children):
        weight = fsum(length[e] * branch[e] for e in outgoing)
        if not weight:
            continue
        for j in ancestors[k]:
            start = 2 * depth[k] - depth[j]
            stop = start + length[j] if j else inf
            ancestor_weight = fsum(
                branch[e] * max(0.0, min(depth[e], stop) - max(depth[k], start))
                for e in outgoing
            )
            if ancestor_weight:
                integral = fsum(width * direct[k] * local[j]
                                for width, direct, local in sections)
                numerator += ancestor_weight * integral / weight
    return numerator / mean_depth
