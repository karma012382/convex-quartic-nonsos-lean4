"""Exact integer checks for the quartic forms in 136, 125, 112, 81 and 79 variables.

This file treats f = 3 R^2 - 2 g on quaternionic matrices X, where R(X) is the sum of
|X_ij|^2 and g(X) = Re tr((X*X)^2). It then runs verify_tensor.py and verify_identity.py for
the third-order tensors and verify_fourth_order.py for the fourth-order tensors.
The monomial prod x_n^e_n is the integer sum e_n 8^n, so monomials multiply by addition.
Polynomials are dictionaries from monomials to integers. A quaternion polynomial has
keys (c, monomial) with c = 0, 1, 2, 3 for 1, i, j, k.
It also compares the packed rows of ConvexNonSOS112/Rows.lean with the data file.
Every operation is on integers or fractions. Only verify_fourth_order.py needs NumPy.
"""
import argparse
import ast
import json
import re
import runpy
from collections import Counter, defaultdict
from hashlib import sha256
from math import factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROGRAMS = ("verify.py", "verify_tensor.py", "verify_identity.py", "verify_fourth_order.py")
FILES = [".gitattributes", ".zenodo.json", "CITATION.cff", "ConvexNonSOS112/Blocks.lean",
         "ConvexNonSOS112/Core.lean", "ConvexNonSOS112/Main.lean",
         "ConvexNonSOS112/Multiplier.lean", "ConvexNonSOS112/Rows.lean",
         "ConvexNonSOS112/Value.lean", "ConvexNonSOS136/Main.lean",
         "CubeConvex.lean", "LICENSE", "MANUSCRIPT.pdf", "MANUSCRIPT.tex", "README.md",
         "data/README.md", "data/cert79.json", "data/cert81.json",
         "data/convex112_dual.json", "data/convex79_dual.json", "data/convex81_dual.json",
         "data/dual79.json", "lake-manifest.json", "lakefile.toml", "lean-toolchain",
         "verify.py", "verify_fourth_order.py", "verify_identity.py", "verify_tensor.py"]

# TABLE[a][b] = (c, s) means unit_a * unit_b = s * unit_c.
TABLE = [[(0, 1), (1, 1), (2, 1), (3, 1)],
         [(1, 1), (0, -1), (3, 1), (2, -1)],
         [(2, 1), (3, -1), (0, -1), (1, 1)],
         [(3, 1), (2, 1), (1, -1), (0, -1)]]


def add_into(out, p, factor=1):
    for key, c in p.items():
        out[key] += factor * c


def clean(p):
    return {key: c for key, c in p.items() if c}


def qmul(p, q):
    out = defaultdict(int)
    for (a, u), x in p.items():
        for (b, v), y in q.items():
            c, s = TABLE[a][b]
            out[c, u + v] += s * x * y
    return out


def matmul(A, B):
    rows = defaultdict(list)
    for (i, j), y in B.items():
        rows[i].append((j, y))
    out = {}
    for (i, j), x in A.items():
        for k, y in rows[j]:
            add_into(out.setdefault((i, k), defaultdict(int)), qmul(x, y))
    return out


def star(A):
    return {(j, i): {(c, u): x if c == 0 else -x for (c, u), x in p.items()}
            for (i, j), p in A.items()}


def add_square(out, terms, factor):
    terms = list(terms.items())
    for i, (u, x) in enumerate(terms):
        out[u + u] += factor * x * x
        x *= 2 * factor
        for v, y in terms[:i]:
            out[u + v] += x * y


def components(p):
    """The four real components of a quaternion polynomial, without zero terms."""
    parts = [{}, {}, {}, {}]
    for (c, u), x in p.items():
        if x:
            parts[c][u] = x
    return parts


def norm_into(out, A, factor=1):
    """Add factor * (sum of the squares of all real components of A)."""
    for p in A.values():
        for part in components(p):
            add_square(out, part, factor)


def rectangular(r, k):
    """Real unit matrices of H^(r x k), each with its squared norm 1."""
    return [({(i, j): {(c, 0): 1}}, 1) for i in range(r) for j in range(k) for c in range(4)]


def skew(m):
    """Orthogonal basis of the skew-Hermitian matrices, squared norms 1 and 2."""
    out = []
    for i in range(m):
        out += [({(i, i): {(c, 0): 1}}, 1) for c in (1, 2, 3)]
        for j in range(i + 1, m):
            out += [({(i, j): {(c, 0): 1}, (j, i): {(c, 0): -1 if c == 0 else 1}}, 2)
                    for c in range(4)]
    return out


def generic(basis):
    """The matrix X with one real variable for each basis element."""
    X = {}
    for n, (B, _) in enumerate(basis):
        for ij, p in B.items():
            entry = X.setdefault(ij, {})
            for (c, _), s in p.items():
                entry[c, 8 ** n] = s
    return X


def quartics(X, basis):
    square = {2 * 8 ** n: w for n, (_, w) in enumerate(basis)}
    R2, g = defaultdict(int), defaultdict(int)
    add_square(R2, square, 1)
    norm_into(g, matmul(star(X), X))
    return square, clean(R2), clean(g)


def pairing(P, Q, basis):
    """P(d)Q in orthonormal coordinates. Every weight is 1 or 2, so 16 clears them."""
    total = 0
    for u in P.keys() & Q.keys():
        scale, rest = 16, u
        while rest:
            n = (rest.bit_length() - 1) // 3
            e = rest >> 3 * n
            rest -= e << 3 * n
            scale = scale * factorial(e) // basis[n][1] ** e
        total += scale * P[u] * Q[u]
    assert total % 16 == 0
    return total // 16


def combine(a, P, b, Q):
    out = defaultdict(int)
    add_into(out, P, a)
    add_into(out, Q, b)
    return clean(out)


def squares(X, basis, square, first, second, left, right, scalar):
    """Sum over the basis of |first*x_n*w*X + second*X B* X - U B - B V|^2 / w,
    where U = left*XX* - scalar*R*I and V = right*X*X - scalar*R*I."""
    U, V = matmul(X, star(X)), matmul(star(X), X)
    U = {ij: defaultdict(int, {k: left * c for k, c in p.items()}) for ij, p in U.items()}
    V = {ij: defaultdict(int, {k: right * c for k, c in p.items()}) for ij, p in V.items()}
    for A in (U, V):
        for (i, j), p in A.items():
            if i == j:
                add_into(p, {(0, u): c for u, c in square.items()}, -scalar)
    twice, long_parts = defaultdict(int), Counter()
    for n, (B, w) in enumerate(basis):
        short, long = {}, {}
        for ij, p in X.items():
            add_into(short.setdefault(ij, defaultdict(int)),
                     {(c, u + 8 ** n): x for (c, u), x in p.items()}, first * w)
        for ij, p in matmul(matmul(X, star(B)), X).items():
            add_into(short.setdefault(ij, defaultdict(int)), p, second)
        for A in (matmul(U, B), matmul(B, V)):
            for ij, p in A.items():
                add_into(long.setdefault(ij, defaultdict(int)), p)
        # Expand (a - b)^2 = a^2 - 2ab + b^2 and collect equal polynomials b up to sign.
        for ij in short.keys() | long.keys():
            for a, b in zip(components(short.get(ij, {})), components(long.get(ij, {}))):
                add_square(twice, a, 2 // w)
                for u, x in a.items():
                    x *= -4 // w
                    for v, y in b.items():
                        twice[u + v] += x * y
                if b:
                    sign = 1 if b[max(b)] > 0 else -1
                    long_parts[frozenset((u, sign * x) for u, x in b.items())] += 2 // w
    for terms, times in long_parts.items():
        add_square(twice, dict(terms), times)
    assert all(c % 2 == 0 for c in twice.values())
    return {u: c // 2 for u, c in twice.items() if c}


def skew_checks(m):
    basis = skew(m)
    X = generic(basis)
    square, R2, g = quartics(X, basis)
    f = combine(3, R2, -2, g)
    H = combine(1, R2, 2, g)
    n, q = len(basis), 2 * m * m - 15 * m - 2
    yield f"skew {m} dimension", n == m * (2 * m + 1)
    value = pairing(H, f, basis)
    yield f"skew {m} pairing", value == -8 * n * q
    if m == 8:
        print(f"m=8 variables={n} monomials={len(f)} [R^2+2g,R^2]={pairing(H, R2, basis)}"
              f" [R^2+2g,g]={pairing(H, g, basis)} [R^2+2g,f]={value}")
        yield "separation on 136 variables", value == -6528 and len(f) == 31492
        yield "R^2+g does not separate", pairing(combine(1, R2, 1, g), f, basis) == 186048
    else:
        a, b = m + 1, 2 * m + 1
        K = squares(X, basis, square, 4 * a * b, -2 * a * b, 3 * b, 3 * b, 3)
        yield f"skew {m} identity", K == combine(12 * a * b * (2 * a * b + 3), R2,
                                                 -12 * a * b * b * (m + 4), g)
        yield f"skew {m} sum of squares", q < 0 and (
            combine(6 * a * b * b * (m + 4), f, q * 6 * a * b, R2) == K)
        if m == 7:
            print(f"m=7 variables={n} monomials in K={len(K)}")


def rectangular_checks(r, k, identity):
    basis = rectangular(r, k)
    X = generic(basis)
    square, R2, g = quartics(X, basis)
    f = combine(3, R2, -2, g)
    n, q = r * k, (r - 3) * (k - 3) - 7
    value = pairing(combine(1, R2, 1, g), f, basis)
    yield f"rectangular {r}x{k} pairing", value == -128 * n * q
    if (r, k) == (2, 2):
        yield "three pairings on 2x2", (pairing(R2, R2, basis), pairing(R2, g, basis),
                                        pairing(g, g, basis)) == (2304, 1792, 2816)
        yield "R^2+2g is negative on a sum of squares", pairing(
            combine(1, R2, 2, g), combine(9, R2, -8, g), basis) == -6400
    if r == 2:
        cs = combine(1, R2, -1, g)
        yield f"Cauchy-Schwarz form 2x{k}", f == combine(1, R2, 2, cs)
    if identity:
        K = squares(X, basis, square, 4 * n, -2 * n, 2 * r, 2 * k, 1)
        yield f"rectangular {r}x{k} identity", K == combine(16 * n * (2 * n + 1), R2,
                                                            -16 * n * (n + r + k), g)
    else:
        print(f"{r}x{k} variables={4 * n} [R^2+g,f]={value}")


def quaternion_checks():
    for m in range(1, 9):
        yield from skew_checks(m)
    for r, k, identity in [(1, 1, True), (1, 3, True), (2, 2, True), (2, 3, True),
                           (3, 3, True), (5, 6, True), (5, 7, False)]:
        yield from rectangular_checks(r, k, identity)


def manifest_checks():
    listed = ROOT.joinpath("SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    yield "manifest", listed == [
        sha256(ROOT.joinpath(p).read_bytes()).hexdigest() + "  " + p for p in FILES]


def lean_rows_checks(fail=False):
    """Compare the packed rows in ConvexNonSOS112/Rows.lean with data/convex112_dual.json.

    Lean proves that the functional takes the packed values. That the packed rows are the
    rows of the data file, in the same order, is checked here and not in Lean. A row
    [i, j, k, l, v] is the 48-bit number i 2^41 + j 2^34 + k 2^27 + l 2^20 + (v + 2^19).
    """
    source = ROOT.joinpath("ConvexNonSOS112", "Rows.lean").read_text(encoding="utf-8")
    table = source[source.index("def rowChunks"):source.index("def cellOf")]
    rows = []
    for count, packed in re.findall(r"\((\d+), 0x([0-9a-f]+)\)", table):
        packed = int(packed, 16)
        for _ in range(int(count)):
            row, packed = packed % 2 ** 48, packed >> 48
            rows.append([*(row >> s & 127 for s in (41, 34, 27, 20)), row % 2 ** 20 - 2 ** 19])
        yield f"chunk of {count} rows is complete", packed == 0
    if fail:
        rows[0], rows[1] = rows[1], rows[0]
    data = json.loads(ROOT.joinpath("data", "convex112_dual.json").read_text(encoding="utf-8"))
    print(f"112 variables: rows in Lean={len(rows)} rows in the data file={len(data['terms'])}")
    yield "same rows in the same order", rows == data["terms"] and len(rows) == 12842


def float_ops():
    """Count float literals, true divisions, float conversions and floating-point array
    functions in the four programs. Division is allowed only between fractions."""
    names = {"float", "complex", "float16", "float32", "float64", "sqrt", "linalg", "mean",
             "random", "true_divide", "divide", "time", "perf_counter"}
    count = 0
    for program in PROGRAMS:
        tree = ast.parse(ROOT.joinpath(program).read_text(encoding="utf-8"))
        for t in ast.walk(tree):
            count += (isinstance(t, ast.Constant) and type(t.value).__name__ in names
                      or isinstance(t, (ast.BinOp, ast.AugAssign)) and isinstance(t.op, ast.Div)
                      or isinstance(t, ast.Name) and t.id in names
                      or isinstance(t, ast.Attribute) and t.attr in names)
    return count


def layers(fail):
    """Pairs (name, checks). A generator runs only when its checks are read."""
    third, identity, fourth = [
        runpy.run_path(str(ROOT.joinpath(name))) for name in PROGRAMS[1:]]
    data = ROOT.joinpath("data")
    yield "distribution", manifest_checks()
    yield "136 variables", quaternion_checks()
    yield "125 variables", third["checks_125"](fail)
    yield "112 variables", third["checks_112"](data.joinpath("convex112_dual.json"), fail)
    yield "112 variables, rows in Lean", lean_rows_checks(fail)
    yield "third-order identity", identity["checks_identity"](fail)
    yield "81 variables, not a sum of squares", fourth["checks_dual81"](
        data.joinpath("convex81_dual.json"), fail)
    yield "79 variables, not a sum of squares", fourth["checks_dual79"](
        data.joinpath("convex79_dual.json"), data.joinpath("dual79.json"), fail)
    yield "48 variables, counterexample", fourth["checks_48"](fail)
    orbits = fourth["Orbits"]()
    yield "81 variables, convexity", fourth["checks_certificate"](
        data.joinpath("cert81.json"), fourth["F81"], 1, fourth["RESIDUAL81"], orbits, fail)
    yield "79 variables, convexity", fourth["checks_certificate"](
        data.joinpath("cert79.json"), fourth["F79"], 4, fourth["RESIDUAL79"], orbits, fail)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--force-fail", action="store_true",
                        help="change the data of every layer in memory and require that "
                             "each layer reports it")
    fail = parser.parse_args().force_fail
    if fail:
        TABLE[1][2] = (3, -1)
    total = bad = missed = 0
    for name, layer in layers(fail):
        results = list(layer)
        failed = [label for label, ok in results if not ok]
        print(f"{name}: checks={len(results)} BAD={len(failed)}", flush=True)
        if failed:
            print("  failed:", ", ".join(failed))
        total += len(results)
        bad += len(failed)
        missed += name != "distribution" and not failed
    code = int(bad > 0)
    if fail and missed:
        print("the negative control missed", missed, "of the ten mathematical layers")
        code = 2
    print(f"Checks={total} FloatOps={float_ops()} BAD={bad} EXIT={code}")
    return code


if __name__ == "__main__":
    raise SystemExit(main())
