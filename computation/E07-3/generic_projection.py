"""Certified projections on a finite union of candidate rooted trees (optional z3-solver)."""

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def rational(value):
    return F(str(value))


def interval(value):
    a, b = value if isinstance(value, list) else (value, value)
    lo = rational(a) if a is not None else None
    hi = rational(b) if b is not None else None
    if lo is not None and hi is not None and lo > hi:
        raise ValueError(f"reversed bounds: {value}")
    return lo, hi


def candidate_score(data, common, target, timeout):
    import z3

    solver = z3.Then("simplify", "solve-eqs", "qfnra-nlsat").solver()
    if timeout:
        solver.set(timeout=timeout)
    zero = z3.RealVal(0)
    one = z3.RealVal(1)

    def restrict(expr, bounds):
        lo, hi = interval(bounds)
        if lo is not None:
            solver.add(expr >= lo)
        if hi is not None:
            solver.add(expr <= hi)

    def variable(index, bounds):
        lo, hi = interval(bounds)
        if lo is not None and lo == hi:
            return z3.RealVal(str(lo))
        expr = z3.Real(index)
        restrict(expr, bounds)
        return expr

    nodes = data["nodes"]
    parent = {node["id"]: node["parent"] for node in nodes}
    if len(parent) != len(nodes) or list(parent.values()).count(None) != 1:
        raise ValueError("each candidate needs unique node IDs and a single root")
    root = next(x for x in parent if parent[x] is None)
    paths, mass, edge, active = {}, {}, {}, []
    for j, node in enumerate(nodes):
        x = node["id"]
        path, here = [], x
        while here is not None:
            if here not in parent or here in path:
                raise ValueError("cycle or missing parent")
            path.append(here)
            here = parent[here]
        paths[x] = path[::-1]
        bounds = node.get("mass", 0)
        mass[x] = variable(f"p{j}", bounds)
        solver.add(mass[x] >= 0)
        if interval(bounds)[1] != 0:
            active.append(x)
        if x != root:
            edge[x] = variable(f"d{j}", node["length"])
            solver.add(edge[x] > 0)
    hidden = set(data.get("hidden", []))
    if not hidden <= parent.keys() or hidden.intersection(common["q"]):
        raise ValueError("unknown hidden node or hidden ID also declared as a survivor")
    if not set(common["q"]) <= parent.keys() or not set(active) <= hidden.union(common["q"]):
        raise ValueError("every potentially positive node must be declared as surviving or hidden")
    e = sum((mass[x] for x in hidden), zero)
    solver.add(sum(mass.values()) == 1, e < 1)
    restrict(e, common["epsilon"])
    for x, bounds in common["q"].items():
        lo, hi = interval(bounds)
        if lo is not None:
            solver.add(mass[x] >= lo*(1-e))
        if hi is not None:
            solver.add(mass[x] <= hi*(1-e))

    distances, sides = {}, {}
    for x, y in combinations(parent, 2):
        left, right = paths[x], paths[y]
        k = 0
        while k < min(len(left), len(right)) and left[k] == right[k]:
            k += 1
        dist = sum((edge[z] for z in left[k:] + right[k:]), zero)
        distances[x, y] = distances[y, x] = dist
        sides[x, y] = sides[y, x] = (left[k], right[k]) if k < min(len(left), len(right)) else ()
    for x in parent:
        distances[x, x] = zero
    for obs in data.get("path_lengths", []):
        restrict(distances[tuple(obs["pair"])], obs["bounds"])
    for obs in data.get("linear", []):
        expr = sum((rational(c)*mass[x] for x, c in obs.get("mass", {}).items()), zero)
        expr += sum((rational(c)*edge[x] for x, c in obs.get("length", {}).items()), zero)
        restrict(expr, obs["bounds"])

    # Keep positive denominators explicit in every feasibility check. This
    # avoids introducing uninterpreted divisions at a boundary with zero mass.
    certain = {node["id"] for node in nodes if (interval(node.get("mass", 0))[0] or 0) > 0}
    certain.update(x for x, bounds in common["q"].items() if (interval(bounds)[0] or 0) > 0)
    if len(hidden) == 1 and (interval(common["epsilon"])[0] or 0) > 0:
        certain.update(hidden)

    def score(support):
        if len(support) < 2:
            return zero, one
        total = sum(mass[x] for x in support)
        cube_gap = total**3 - sum(mass[x]**3 for x in support)
        subtree = {v: sum((mass[x] for x in support if v in paths[x]), zero) for v in parent}
        top, bottom = zero, one
        for x, y in combinations(support, 2):
            if not sides[x, y]:
                continue
            a, b = (subtree[v] for v in sides[x, y])
            balance_den = (a+b)**2 if x in certain or y in certain else z3.If(a+b > 0, (a+b)**2, one)
            d = distances[x, y]
            kernel_num, kernel_den = mass[x]+mass[y], one
            for z in support:
                if z not in (x, y):
                    perim = d + distances[x, z] + distances[y, z]
                    kernel_num = kernel_num*perim + 2*d*mass[z]*kernel_den
                    kernel_den *= perim
            term_num = mass[x]*mass[y]*4*a*b*kernel_num
            term_den = balance_den*kernel_den
            top, bottom = top*term_den + term_num*bottom, bottom*term_den
        if len(certain.intersection(support)) < 2:
            cube_gap = z3.If(cube_gap > 0, cube_gap, one)
        return 3*top, bottom*cube_gap

    top, bottom = score(active)
    if target == "pruning_error":
        ref_num, ref_den = score([x for x in active if x not in hidden])
        top, bottom = top*ref_den - ref_num*bottom, bottom*ref_den
    elif target == "reported_error":
        top -= rational(common["reported"])*bottom
    return solver, z3.simplify(top), z3.simplify(bottom)


def project(data, target, tolerance, timeout=0):
    import z3

    if tolerance <= 0 or timeout < 0 or not data["candidates"]:
        raise ValueError("positive tolerance, nonnegative timeout and nonempty candidate list required")
    if target not in ("score", "pruning_error", "reported_error"):
        raise ValueError("unknown projection target")
    if target == "reported_error" and not 0 <= rational(data["reported"]) <= 1:
        raise ValueError("reported score must belong to [0,1]")
    candidates = [candidate_score(item, data, target, timeout) for item in data["candidates"]]

    def feasible(cond):
        unknown = False
        for solver, num, den in candidates:
            solver.push()
            solver.add(cond(num, den))
            status = solver.check()
            solver.pop()
            if status == z3.sat:
                return True
            unknown |= status == z3.unknown
        return None if unknown else False

    nonempty = feasible(lambda num, den: z3.BoolVal(True))
    if nonempty is False:
        return {"status": "empty"}
    lo, hi = (F(0), F(1)) if target == "score" else (F(-1), F(1))
    if nonempty is None:
        return {"status": "feasibility_undecided", "outer": [str(lo), str(hi)]}

    def bracket(minimum):
        a, b = lo, hi
        while b-a > tolerance:
            mid = (a+b)/2
            answer = feasible(lambda num, den: num < mid*den if minimum else num > mid*den)
            if answer is None:
                break
            move_upper = answer if minimum else not answer
            if move_upper:
                b = mid
            else:
                a = mid
        return a, b

    lower, upper = bracket(True), bracket(False)
    done = max(lower[1]-lower[0], upper[1]-upper[0]) <= tolerance
    return {"status": "certified" if done else "partial", "infimum": [str(x) for x in lower],
            "supremum": [str(x) for x in upper], "outer": [str(lower[0]), str(upper[1])]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--target", choices=("score", "pruning_error", "reported_error"), default="score")
    parser.add_argument("--tolerance", type=F, default=F(1, 1000))
    parser.add_argument("--timeout-ms", type=int, default=0, help="per feasibility check; 0 has no time limit")
    args = parser.parse_args()
    try:
        result = project(json.loads(args.input.read_text(), parse_float=F), args.target,
                         args.tolerance, args.timeout_ms)
    except ModuleNotFoundError as exc:
        if exc.name != "z3":
            raise
        parser.error("this projection entry point requires z3-solver")
    print(json.dumps(result, ensure_ascii=False, indent=2))
