"""Check finite-topology projections against the independent E07-2 pair sum."""

from fractions import Fraction
from pathlib import Path
from random import Random
import sys

import z3
from generic_projection import candidate_score, project

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E07-2"))
from verify_balance import Tree, normalize, pair_sums, ratio


def verify():
    rng = Random(31055)
    nodes = ["R", "A", "B", "C", "D"]
    survivors = nodes[:3]
    hidden = nodes[3:]
    report = Fraction(1, 3)
    checks = 0
    for trial in range(30):
        parent = {x: nodes[rng.randrange(i)] if i else None for i, x in enumerate(nodes)}
        length = {x: Fraction(rng.randint(1, 10), rng.randint(1, 5)) for x in nodes[1:]}
        raw = {x: rng.randint(0, 3) for x in nodes}
        if not any(raw[x] for x in survivors):
            raw["R"] = 1
        if trial == 0:
            raw = {"R": 0, "A": 0, "B": 1, "C": 0, "D": 0}
        p = normalize(raw)
        q = normalize({x: raw[x] for x in survivors})
        tree = Tree(parent, length)
        full = ratio(pair_sums(tree, p, "averaged"))
        retained = ratio(pair_sums(tree, q, "averaged"))

        records = []
        for x in nodes:
            record = {"id": x, "parent": parent[x], "mass": [0, 1]}
            if x in length:
                record["length"] = str(length[x])
            records.append(record)
        # Enforce known values through joint constraints. The score encoder
        # must still handle zero-mass terms in its general symbolic formula.
        candidate = {"nodes": records, "hidden": hidden, "linear": [
            {"mass": {x: 1}, "bounds": str(p.get(x, 0))} for x in nodes
        ]}
        data = {"epsilon": [0, 1], "q": {x: [0, 1] for x in survivors},
                "reported": str(report), "candidates": [candidate]}
        expected = {"score": full, "pruning_error": full-retained, "reported_error": full-report}
        for target, exact in expected.items():
            solver, numerator, denominator = candidate_score(candidate, data, target, timeout=0)
            assert solver.check() == z3.sat
            solver.add(z3.Or(denominator <= 0, numerator != exact*denominator))
            assert solver.check() == z3.unsat, (trial, target, exact)
            checks += 1

    data["epsilon"] = 2
    assert project(data, "score", Fraction(1, 16)) == {"status": "empty"}
    print(f"{checks} exact score and error checks passed. Infeasible mass constraint detected.")


if __name__ == "__main__":
    verify()
