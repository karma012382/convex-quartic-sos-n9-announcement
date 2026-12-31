"""Exact integer verification of the certificates for m = 7, 8, 9 (see PROOF.md, Section 3).

usage: python -I -B -X utf8 verify.py [7|8|9 ...] [--force-fail]
Exit code 0 if every check passes, 1 otherwise."""
import importlib.util
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("contractions", HERE / "contractions.py")
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)

KAPPA = {7: (31, 100), 8: (1, 3), 9: (35, 100)}
BOUND = {7: (1, 500), 8: (115, 10000), 9: (3, 10000)}


def blocks(m):
    S = c.monomials(1, True, 2)
    M4 = c.monomials(4, False, 2)
    if m < 9:
        return [("sphere", S, 0), ("upper", M4, 0), ("lower", M4, 0)]
    M2, P4, P6 = c.monomials(2, False, 2), c.ports(4), c.ports(6)
    return [("sphere", S, 0), ("upper", M2, 0), ("lower", M2, 0), ("upper", P4, 1),
            ("lower", P4, 1), ("upper", P6, 1), ("lower", P6, 1)]


def check(m, fail):
    data = json.loads((HERE / f"certificate_n{m}.json").read_text(encoding="utf-8"))
    a, b = KAPPA[m]
    bad = 0
    bad += data["m"] != m
    bad += not all(9 * u * v * (b - a) ** 2 <= (u + 2) * (v + 2) * (b + a) ** 2
                   for u in range(1, m) for v in range(1, m - u + 1))
    graphs, terms = data["graphs"], [list(t) for t in data["terms"]]
    column = {}
    for j, g in enumerate(graphs):
        n = next(q for q in range(1, 8) if q * q == len(g))
        column[c.key_from_matrix(g, n)] = j
    bad += len(column) != 119 or len(graphs) != 119 or len(terms) != 118
    bad += graphs[0] != [4] or graphs[1] != [0, 4, 4, 0]
    B = blocks(m)
    bad += not all(type(w) is int and w > 0 and 0 <= j < len(B) and len(v) == len(B[j][1])
                   and all(type(x) is int for x in v) for w, j, v in terms)
    if fail:
        terms[0][0] += 1
    rows = [[0] * 119 for _ in terms]
    for bi, (kind, basis, sym) in enumerate(B):
        use = [i for i, t in enumerate(terms) if t[1] == bi]
        for p in range(len(basis) if use else 0):
            for q in range(p + 1):
                co = [(i, terms[i][2][p] * terms[i][2][q] * (1 if p == q else 2)) for i in use]
                co = [(i, x) for i, x in co if x]
                if not co:
                    continue
                if kind == "sphere":
                    val = c.sphere_value(c.sphere_pair(basis[p], basis[q], 12), m, 12)
                else:
                    val = c.matrix_value(basis[p], basis[q], m, a, b, kind, sym)
                for key, x in val.items():
                    if x:
                        for i, e in co:
                            rows[i][column[key]] += x * e
    cells = sum(x != y for r, z in zip(rows, data["rows"]) for x, y in zip(r, z))
    total = [sum(t[0] * r[j] for t, r in zip(terms, rows)) for j in range(119)]
    rest = sum(x != 0 for x in total[2:])
    A, C = total[1], -total[0]
    s, t = BOUND[m]
    good = A > 0 and C > 0 and t * C > s * A
    bad += (cells > 0) + (rest > 0) + (not good)
    ratio = 10 ** 12 * C // A if A > 0 else None
    print(f"m={m} entries={118 * 119} different={cells} nonzero_columns={rest} "
          f"C/A>{s}/{t}:{good} floor(10^12*C/A)={ratio} BAD={int(bad)}", flush=True)
    return int(bad)


def main():
    fail = "--force-fail" in sys.argv
    ms = [int(x) for x in sys.argv[1:] if x != "--force-fail"] or [7, 8, 9]
    bad = sum(check(m, fail) for m in ms)
    code = int(bad > 0)
    print(f"FloatOps=0 BAD={bad} EXIT={code}")
    return code


if __name__ == "__main__":
    sys.exit(main())
