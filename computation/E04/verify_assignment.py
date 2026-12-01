"""Independent small-orbit permutation and counting checks for assignment_null.py."""
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial
from random import Random

from assignment_null import assignment_test, depth_distribution, leaf_depth_null


def permutations_within(values, groups):
    ids = defaultdict(list)
    for i, g in enumerate(groups):
        ids[g].append(i)
    for transformed in product(*(permutations(values[i] for i in g) for g in ids.values())):
        arr = list(values)
        for slots, item in zip(ids.values(), transformed):
            for i, w in zip(slots,item):
                arr[i] = w
        yield tuple(arr)


def direct_score(parents, weights):
    root = parents.index(0)

    def visit(i):
        descendants = [visit(j) for j, p in enumerate(parents) if p == i+1]
        parts = [m for m, a, b in descendants]
        t = sum(parts)
        num = sum((a for m, a, b in descendants), Decimal(0))
        if len(parts) > 1:
            num += sum(m*(Decimal(t)/m).ln() for m in parts)/Decimal(len(parts)).ln()
        return t+weights[i], num, t+sum(b for m, a, b in descendants)

    mass, a, b = visit(root)
    return a/b


def verify():
    rng = Random(7401)
    tests = 0
    for n in range(2,8):
        for _ in range(6):
            weights = [Fraction(rng.randrange(1,6),rng.randrange(1,4)) for _ in range(n)]
            depths = [rng.randrange(1,4) for _ in range(n)]
            groups = [rng.randrange(1+(n%3)) for _ in range(n)]
            orig = Counter(sum(d*w for d,w in zip(depths, row))
                           for row in permutations_within(weights, groups))
            result = leaf_depth_null(depths,weights,groups)
            N = sum(orig.values())
            avg = sum(x*n for x,n in orig.items())/N
            var = sum((x-avg)**2*n for x,n in orig.items())/N
            assert result["counts"] == orig and result["mean_B"] == avg and result["variance_B"] == var
            assert depth_distribution(weights,depths,groups) == {x:Fraction(n,N) for x,n in orig.items()}
            tests += 1

    examples = [
        ([0,1,2,1,2,3,3], [0,0,0,1,2,3,4], "iiillll"),
        ([0,1,1,1,2,2], [2,4,1,7,2,3], "iillll"),
        ([0,1,1,1,2,2], [2,4,1,7,2,3], "iiiabb"),
        ([0,1,1,1,1,2,2], [1,4,3,5,3,2,8], "iilllll"),
        ([0,1,2,3], [2,3,5,7], "xxxx"),
        ([0,1,1,1], [1,1,2,3], "illl"),
    ]
    with localcontext() as ctx:
        ctx.prec = 80
        for parents, weights, groups in examples:
            obs = direct_score(parents,weights)
            null = [direct_score(parents,a) for a in permutations_within(weights,groups)]
            eps = Decimal("1e-67")
            for prec in (4,32):
                ans = assignment_test(parents,weights,groups,digits=prec)
                for tail, check in [("high_J", lambda x:x>=obs-eps), ("low_J",lambda x:x<=obs+eps)]:
                    p = Fraction(sum(map(check,null)),len(null))
                    lo, hi = ans[tail]
                    assert lo <= p <= hi
            mc = assignment_test(parents,weights,groups,samples=7,seed=9)
            assert mc["comparison_count"] == 8
            assert mc["high_J"][1] >= Fraction(1,8) and mc["low_J"][1] >= Fraction(1,8)

    queries = 0
    for m in range(1,7):
        a = [rng.randrange(1,8) for _ in range(m)]
        r = 1 << (m-1).bit_length()
        L = r.bit_length()
        K = 1+sum(a)
        weights = [1+K+i for i in a]+[1]*(3*r-m)
        pmf = depth_distribution(weights,[L]*r+[L+1]*(2*r))
        sums = Counter(sum(v for j,v in enumerate(a) if mask >> j & 1) for mask in range(1<<m))
        for target in range(K):
            restored = sum(pmf.get((L+1)*sum(weights)-(r+j*K+target),0)
                           *Fraction(comb(3*r,r),comb(3*r-m,r-j)) for j in range(m+1))
            assert restored == sums[target]
            queries += 1
    # Quantify an actual inconclusive comparison at 4 decimal digits.
    parents = [0,1,1,1,2,2]
    weights = [2,3,1001,1002,1003,1004]
    coarse = assignment_test(parents,weights,digits=4)
    fine = assignment_test(parents,weights,digits=32)
    assert coarse["unknown_comparisons"] == 44 and not fine["unknown_comparisons"]
    for key in ("high_J", "low_J"):
        assert coarse[key][0] <= fine[key][0] <= fine[key][1] <= coarse[key][1]
    # Recover the reported six-leaf power table from the exact distribution.
    pmf = depth_distribution(range(1,7), [1,2,3,4,5,5])
    size = sum(p for b,p in pmf.items() if b >= 82)
    assert size == Fraction(17,360) and (Fraction(1,20)-size)/pmf[81] == Fraction(1,8)
    for s in (Fraction(1),Fraction(5,4),Fraction(3,2),Fraction(2)):
        mass = {b:p*s**int(b-min(pmf)) for b,p in pmf.items()}
        above = sum(p for b,p in mass.items() if b >= 82)
        print("odds", s, "power", round(float(above/sum(mass.values())),6),
              "randomized power", round(float((above+mass[81]/8)/sum(mass.values())),6))
    print(f"{tests} stratified depth laws, {len(examples)} tree models at two precisions, "
          f"and {queries} subset-sum counts verified.")


if __name__ == "__main__":
    verify()
