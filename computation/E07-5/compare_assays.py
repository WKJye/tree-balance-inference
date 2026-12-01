"""Enumerate the data laws on an internally weighted star; no Monte Carlo."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, fsum, log, prod, sqrt
from pathlib import Path
import sys

from regular_estimation import Tree, pair_sums, ratio

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E07-1"))
from verify import score as generalized_score


LENGTHS = (1, 2, 4)
NAMES = ("B*", "J1", "J1c", "generalized")
P = ((5, 5, 5, 5), (5, 11, 3, 1), (11, 3, 3, 3))   # masses in twentieths


def entropy_score(xs, singleton):
    xs = [float(x) for x in xs if x > 0]
    if len(xs) < 2:
        return singleton
    total = sum(xs)
    return -fsum(x/total*log(x/total) for x in xs) / log(len(xs))


@lru_cache(maxsize=None)
def scores(mass):
    p = tuple(float(x) for x in mass)
    leaves = p[1:]
    j1 = entropy_score(leaves, 0)
    w = (1 - sum(x**3 for x in p))/3
    numerator = 0
    for i,j in combinations(range(3), 2):
        a,b = leaves[i], leaves[j]
        if not a*b:
            continue
        k = 3 - i - j
        d = LENGTHS[i] + LENGTHS[j]
        kernel = 1 - leaves[k]*LENGTHS[k]/(d+LENGTHS[k])
        numerator += a*b*kernel*4*a*b/(a+b)**2
    mean_depth = sum(l*x for l,x in zip(LENGTHS, leaves))
    areas, left = [], 0
    for index, right in enumerate(LENGTHS):
        active = leaves[index:]
        areas.append((right-left)*sum(active)*entropy_score(active, 1))
        left = right
    generalized = sum(areas)/mean_depth if mean_depth else 1
    return (numerator/w if w else 0, j1, sum(leaves)*j1, generalized)


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for x in range(n+1):
        for rest in compositions(n-x, k-1):
            yield (x, *rest)


def projected_leaves(values):
    """Euclidean projection onto x >= 0, sum x <= 1, for nonnegative input."""
    if sum(values) > 1:
        ordered = sorted(values, reverse=True)
        active = max(i for i in range(1, len(values)+1)
                     if ordered[i-1] > (sum(ordered[:i])-1)/i)
        shift = (sum(ordered[:active])-1)/active
        values = tuple(max(Q(0), x-shift) for x in values)
    return (1-sum(values), *values)


def cell_rows(n):
    for counts in compositions(n, 4):
        multiplicity, remaining = 1, n
        for k in counts:
            multiplicity *= comb(remaining, k)
            remaining -= k
        weights = [multiplicity * prod(w**k for w,k in zip(p, counts)) for p in P]
        fitted = scores(tuple(Q(k,n) for k in counts))
        loo = [0.0]*4
        for i,k in enumerate(counts):
            if k:
                reduced = tuple(Q(c-int(j==i),n-1) for j,c in enumerate(counts))
                for j,value in enumerate(scores(reduced)):
                    loo[j] += k/n*value
        corrected = [n*value-(n-1)*mean for value,mean in zip(fitted,loo)]
        yield weights, fitted, corrected


def bulk_fit(counts, ds):
    return scores(projected_leaves(tuple(Q(2*k,d) for k,d in zip(counts,ds))))


def bulk_rows(d):
    # For each terminal-specific heterozygous marker the read probability is p_i/2.
    for counts in product(range(d+1), repeat=3):
        weights = [
            prod(comb(d,k)*w**k*(40-w)**(d-k) for k,w in zip(counts,p[1:])) for p in P
        ]
        fitted = bulk_fit(counts, (d,d,d))
        corrected = list(fitted)
        for locus, alt in enumerate(counts):
            ds = tuple(d-int(i==locus) for i in range(3))
            mean = [0.0]*4
            for call, count in ((0,d-alt),(1,alt)):
                if count:
                    reduced = tuple(k-int(i==locus)*call for i,k in enumerate(counts))
                    for j,value in enumerate(bulk_fit(reduced,ds)):
                        mean[j] += count/d*value
            for j in range(4):
                corrected[j] += (d-1)*(fitted[j]-mean[j])
        yield weights, fitted, corrected


def run(rows, denom, label):
    truth = [scores(tuple(Q(w,20) for w in p)) for p in P]
    mass = [0]*3
    errors = defaultdict(list)
    hist = [defaultdict(lambda:[0]*3) for _ in NAMES]
    for weights, fitted, corrected in rows:
        for k,w in enumerate(weights):
            mass[k] += w
            for j in range(4):
                for kind,estimate in (("raw", fitted[j]), ("jk", corrected[j])):
                    residual = estimate-truth[k][j]
                    errors[k,j,kind,1].append(w/denom*residual)
                    errors[k,j,kind,2].append(w/denom*residual**2)
        for j,f in enumerate(fitted):
            # Explicit quantization defines ties even for transcendental scores.
            bucket = hist[j][round(abs(f-truth[0][j]), 12)]
            for k,w in enumerate(weights):
                bucket[k] += w
    assert mass == [denom]*3
    print(label, "case score target raw_bias raw_RMSE jack_bias jack_RMSE P(reject)")
    for j,metric in enumerate(NAMES):
        rejection = [Q(0)]*3
        budget = Q(denom,20)
        for stat,bucket in sorted(hist[j].items(), reverse=True):
            if not budget:
                break
            inclusion = min(1, budget/bucket[0])
            for k in range(3):
                rejection[k] += inclusion*bucket[k]
            budget -= inclusion*bucket[0]
        assert rejection[0]/denom == Q(1,20)
        for k in range(3):
            values = [truth[k][j]]
            for kind in ("raw","jk"):
                values.extend((fsum(errors[k,j,kind,1]), sqrt(fsum(errors[k,j,kind,2]))))
            print(k, metric, *(f"{x:.5f}" for x in values), f"{float(rejection[k]/denom):.5f}")


if __name__ == "__main__":
    tree = Tree({0:None,1:0,2:0,3:0}, dict(enumerate(LENGTHS,1)))
    for counts in compositions(5,4):
        p = tuple(Q(x,5) for x in counts)
        score = scores(p)
        assert abs(score[0]-ratio(pair_sums(tree,dict(enumerate(p)),"averaged"))) < 1e-12
        assert abs(score[3]-generalized_score([-1,0,0,0], [0,*LENGTHS], p)) < 1e-12
    run(cell_rows(24), 20**24, "24 iid cells")
    run(bulk_rows(12), 40**36, "3 loci, 12 reads per locus")
