"""Exact integer checks for the tensor form F = 9q - 4(P1 + P2 + P3 - 2T) of the paper.

Coordinates of a 5 x 5 x 5 tensor are index triples s = (a, b, c). The first part treats
all 125 coordinates and the functional Lambda. The second part treats the 112 coordinates
with a > 0, or a = 0, b < 3 and c < 4, and the functional stored in data/convex112_dual.json.
Only the Python standard library is used and every operation is on integers.
"""
import json
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

N = 5
CUBE = list(product(range(N), repeat=3))
KEPT = [s for s in CUBE if s[0] > 0 or (s[1] < 3 and s[2] < 4)]
NAMES = ("q", "P1", "P2", "P3", "T")
F_ROW = (9, -4, -4, -4, 8)
DUAL_VALUES = (190605272, 129608744, 121960000, 121263376, -28024880)


def contractions(coordinates):
    """For q, P1, P2, P3, T list the products of four coordinates that they sum."""
    keep = set(coordinates)
    for s, u in product(CUBE, repeat=2):
        (a, b, c), (d, e, f) = s, u
        for n, four in enumerate((
                (s, s, u, u),
                (s, u, (d, b, c), (a, e, f)),
                (s, u, (a, e, c), (d, b, f)),
                (s, u, (a, b, f), (d, e, c)),
                (s, (a, e, f), (d, b, f), (d, e, c)))):
            if keep.issuperset(four):
                yield n, tuple(sorted(four))


def apply(functional, coordinates):
    values = [0] * 5
    for n, monomial in contractions(coordinates):
        values[n] += functional(monomial)
    return tuple(values)


# ---- 125 coordinates: the pairing functional ----

@lru_cache(None)
def pairings(i, j, k, l):
    """Which of 12|34, 13|24, 14|23 join equal indices."""
    tests = (i == j and k == l, i == k and j == l, i == l and j == k)
    return tuple(n for n, ok in enumerate(tests) if ok)


def make_lambda(distinct):
    @lru_cache(None)
    def value(monomial):
        axes = [pairings(*(s[x] for s in monomial)) for x in range(3)]
        return sum(distinct if len(set(p)) == 3 else 5 for p in product(*axes))
    return value


def expansion(kinds, distinct):
    """Coefficient of a product of the projections I0, S, K in the matrix of Lambda."""
    e = [{"I": (N, 1, 1), "S": (0, 1, 1), "K": (0, 1, -1)}[k] for k in kinds]
    total = 5 * sum(e[0]) * sum(e[1]) * sum(e[2])
    return total + (distinct - 5) * sum(
        e[0][p] * e[1][q] * e[2][r] for p, q, r in permutations(range(3)))


def tensor(size, seed):
    """A fixed integer tensor with entries between -3 and 3."""
    out = {}
    for s in product(*map(range, size)):
        seed = (seed * 1103515245 + 12345) % (1 << 31)
        out[s] = (seed >> 16) % 7 - 3
    return out


def mix(x, X, y, Y):
    return {s: x * X[s] + y * Y[s] for s in X}


def gram(X, Y, axis):
    """The matrix X_(i) Y_(i)^T of the unfoldings along one axis."""
    out = defaultdict(int)
    for s, x in X.items():
        for i in {t[axis] for t in Y}:
            out[s[axis], i] += x * Y[s[:axis] + (i,) + s[axis + 1:]]
    return out


def q_and_Q(X):
    q = sum(x * x for x in X.values()) ** 2
    p = sum(v * v for i in range(3) for v in gram(X, X, i).values())
    t = sum(X[a, b, c] * X[a, e, f] * X[d, b, f] * X[d, e, c]
            for a, b, c in X for d, e, f in X)
    return q, p - 2 * t


def second(n, X, Y):
    """4 H_G(X, Y) for G = q (n = 0) or G = Q (n = 1)."""
    return (q_and_Q(mix(1, X, 1, Y))[n] + q_and_Q(mix(1, X, -1, Y))[n]
            - 2 * q_and_Q(X)[n] - 2 * q_and_Q(Y)[n])


def positive_form(X, Y):
    """4 times the right side of (6.1), the sum of |W_i|^2 + 4 |D_i U_i|^2."""
    total = 0
    for i in range(3):
        total += 4 * sum(v * v for v in gram(X, Y, i).values())
        U = defaultdict(int)
        for s, x in X.items():
            for t, y in Y.items():
                if s[i] == t[i]:
                    r, c = s[:i] + s[i + 1:], t[:i] + t[i + 1:]
                    U[r[0], r[1], c[0], c[1]] += x * y
        total += sum((U[j, k, l, m] - U[l, k, j, m] - U[j, m, l, k] + U[l, m, j, k]) ** 2
                     for j, k, l, m in list(U))
    return total


def checks_125(fail=False):
    distinct = -8 if fail else -9
    values = apply(make_lambda(distinct), CUBE)
    total = sum(c * v for c, v in zip(F_ROW, values))
    print(f"125 variables: Lambda(q,P1,P2,P3,T)={values} Lambda(F)={total}")
    base = 5 * (N * N + 2 * N) ** 3
    closed = (base - 84 * N ** 4, base - 28 * (N ** 5 + N ** 4 + N ** 3),
              base - 14 * (N ** 6 + 3 * N ** 4 + 2 * N ** 3))
    for name, value, formula, number in zip(
            NAMES, values, closed[:1] + closed[1:2] * 3 + closed[2:],
            (161875, 105875, 105875, 105875, -34125)):
        yield f"Lambda({name})", value == formula == number
    yield "Lambda(F)", total == -86625
    yield "projection coefficients", [
        expansion(k, distinct) for k in ("III", "IIS", "ISS", "SSS", "IKK", "SKK")
    ] == [1295, 210, 0, 40, 140, 0]
    for n, size in enumerate([(2, 2, 2), (2, 3, 4), (3, 3, 3), (4, 3, 2)]):
        X, Y = tensor(size, 2 * n + 1), tensor(size, 2 * n + 2)
        U, V = mix(1, X, 1, Y), mix(1, X, -1, Y)
        (q0, Q0), (q1, Q1), (q2, Q2) = map(q_and_Q, (X, U, V))
        name = "x".join(map(str, size))
        yield f"(6.1) on {name}", second(1, X, Y) == positive_form(X, Y)
        yield f"(6.2) on {name}", 3 * q0 >= 2 * Q0
        yield f"rotation on {name}", all(
            8 * second(m, X, Y) == 6 * (a + b) - second(m, U, V)
            for m, a, b in ((0, q1, q2), (1, Q1, Q2)))
        yield f"H_F on {name}", 9 * second(0, X, Y) >= 4 * second(1, X, Y)


# ---- 112 coordinates: the stored functional ----

def positive_definite(A):
    """Fraction-free elimination. All pivots positive and all divisions exact."""
    A, last = [list(row) for row in A], 1
    for k, row in enumerate(A):
        pivot = row[k]
        if pivot <= 0:
            return False
        for other in A[k + 1:]:
            head = other[k]
            for j in range(k + 1, len(A)):
                other[j], rest = divmod(pivot * other[j] - head * row[j], last)
                if rest:
                    return False
        last = pivot
    return True


def checks_112(path, fail=False):
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    terms = data["terms"]
    if fail:
        terms[0][4] = -terms[0][4]
    index = {25 * a + 5 * b + c: (a, b, c) for a, b, c in KEPT}
    yield "header", (data["dim"], data["rank"], len(terms)) == (len(KEPT), 6328, 12842)
    valid = all(
        len(t) == 5 and all(type(v) is int for v in t) and t[4] != 0
        and t[0] <= t[1] <= t[2] <= t[3] and index.keys() >= set(t[:4]) for t in terms)
    yield "rows", valid
    if not valid:
        return
    keys = [tuple(t[:4]) for t in terms]
    yield "sorted without repetition", keys == sorted(set(keys))
    moments = {tuple(index[i] for i in t[:4]): t[4] for t in terms}
    values = apply(lambda m: moments.get(m, 0), KEPT)
    total = sum(c * v for c, v in zip(F_ROW, values))
    print(f"112 variables: L(q,P1,P2,P3,T)={values} L(F)={total}")
    for name, value, number in zip(NAMES, values, DUAL_VALUES):
        yield f"L({name})", value == number
    yield "L(F)", total == -80072
    yield "L(3000F+q)", 3000 * total + values[0] == -49610728

    def parity(monomial):
        mask = 0
        for s in monomial:
            for axis, i in enumerate(s):
                mask ^= 1 << (N * axis + i)
        return mask
    yield "parity of the stored products", not any(map(parity, moments))
    blocks = defaultdict(list)
    for pair in combinations_with_replacement(KEPT, 2):
        blocks[parity(pair)].append(pair)
    matrices = defaultdict(int)
    for pairs in blocks.values():
        matrices[tuple(tuple(moments.get(tuple(sorted(x + y)), 0) for y in pairs)
                       for x in pairs)] += 1
    order = sum(len(A) * times for A, times in matrices.items())
    yield "blocks", (order, len(blocks), len(matrices), max(map(len, matrices))) == (
        6328, 1287, 32, 112)
    rank = sum(len(A) * times for A, times in matrices.items() if positive_definite(A))
    yield "positive definite", rank == 6328
    print(f"112 variables: order={order} blocks={len(blocks)} distinct matrices={len(matrices)}"
          f" largest={max(map(len, matrices))} positive definite rank={rank}")
