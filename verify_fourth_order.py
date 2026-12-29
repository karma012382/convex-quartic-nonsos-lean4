"""Exact integer checks for the quartic forms on real 3 x 3 x 3 x 3 tensors.

The form is a*q + b*sum P_i + c*sum P_ij + d*sum T_ij with (a, b, c, d) = (45, 28, -52, 4)
in 81 variables and (1519, 988, -1821, 138) in 79 variables. Section 7 of the paper and
data/README.md define the forms and every array of the certificates.

NumPy is used only for arrays of 64-bit integers. Every other operation is on Python
integers and fractions.
"""
import json
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import comb, gcd, lcm, prod
from pathlib import Path

import numpy as np

F81 = (45, 28, -52, 4)
F79 = (1519, 988, -1821, 138)
RESIDUAL81 = Fraction(140791290112988063, 1353169046203269120000)
RESIDUAL79 = Fraction(90137558147571883, 2706338092406538240000)

# ---- colourings, contractions and dual functionals ----

# The three ways to pair four positions.
PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
COLOURS = list(product(range(3), repeat=4))
TYPES = ((4,), (3, 1), (2, 2), (2, 1, 1))
KIND = {c: TYPES.index(tuple(sorted((c.count(k) for k in set(c)), reverse=True)))
        for c in COLOURS}
CELLS = COLOURS  # the index (a, b, c, d) of a coordinate, numbered 27a + 9b + 3c + d


def canonical(c):
    """Rename the colours in the order of their first appearance."""
    names = {}
    return tuple(names.setdefault(k, len(names)) for k in c)


# One representative for each of the 14 contractions q, P_i (4), P_ij (3), T_ij (6).
NETWORKS = sorted({canonical(c) for c in COLOURS})


def contraction_values(moments):
    """Values of the functional on q, sum P_i, sum P_ij and sum T_ij."""
    values = [0] * 4
    for c in NETWORKS:
        for ends in product(product(range(3), repeat=2), repeat=4):
            cell = [0] * 4
            for axis in range(4):
                for pair, index in zip(PAIRINGS[c[axis]], ends[axis]):
                    for position in pair:
                        cell[position] = 3 * cell[position] + index
            values[KIND[c]] += moments.get(tuple(sorted(cell)), 0)
    return tuple(values)


def eliminate(A):
    """Fraction-free elimination of a symmetric integer matrix. Returns (rank, definite),
    or None if the matrix is not positive semidefinite."""
    A, last, rank = [list(map(int, row)) for row in A], 1, 0
    live = list(range(len(A)))
    if any(A[i][j] != A[j][i] for i in live for j in live[:i]):
        return None
    while live:
        k = next((i for i in live if A[i][i]), None)
        if k is None:
            return None if any(A[i][j] for i in live for j in live) else (rank, False)
        row, pivot = A[k], A[k][k]
        if pivot < 0:
            return None
        live.remove(k)
        for n, i in enumerate(live):
            other, head = A[i], A[i][k]
            for j in live[n:]:
                value, rest = divmod(pivot * other[j] - head * row[j], last)
                if rest:
                    return None
                other[j] = A[j][i] = value
        last = pivot
        rank += 1
    return rank, rank == len(A)


def sign_blocks(coordinates, moments):
    """The matrix of moments, split by the parities of the indices on every axis."""
    blocks = defaultdict(list)
    for x, y in combinations_with_replacement(coordinates, 2):
        key = tuple(frozenset({i} ^ {j}) for i, j in zip(CELLS[x], CELLS[y]))
        blocks[key].append((x, y))
    return [[[moments.get(tuple(sorted(p + r)), 0) for r in B] for p in B]
            for B in blocks.values()]


def is_even(key):
    return all(sum(CELLS[x][axis] == i for x in key) % 2 == 0
               for axis in range(4) for i in range(3))


def read_moments(path):
    """The rows [i, j, k, l, value] of a data file, checked for format."""
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    rows = data["terms"] if "terms" in data else data["L"]
    keys = [tuple(r[:4]) for r in rows]
    valid = (all(len(r) == 5 and all(type(v) is int for v in r) and r[4] != 0 for r in rows)
             and keys == sorted(set(keys))
             and all(0 <= k[0] <= k[1] <= k[2] <= k[3] < 81 and is_even(k) for k in keys))
    return data, {k: r[4] for k, r in zip(keys, rows)}, valid


def checks_dual81(path, fail=False):
    data, moments, valid = read_moments(path)
    yield "rows", valid and (data["dim"], data["rank"], len(moments)) == (81, 931, 10611)
    if fail:
        key = next(iter(moments))
        moments[key] = -moments[key]

    # Colours 0, 1, 2 are the nonzero elements 1, 2, 3 of the field with four elements,
    # in which addition is the bitwise exclusive or.
    def weight(c):
        return 5 * ((c[0] + 1) ^ (c[1] + 1) ^ (c[2] + 1) ^ (c[3] + 1) == 0) - 1

    def functional(key):
        fits = [[k for k, pairs in enumerate(PAIRINGS)
                 if all(CELLS[key[p]][axis] == CELLS[key[q]][axis] for p, q in pairs)]
                for axis in range(4)]
        return sum(weight(c) for c in product(*fits))

    formula = {}
    for key in combinations_with_replacement(range(81), 4):
        value = functional(key) if is_even(key) else 0
        if value:
            formula[key] = value
    yield "stored values follow the weight rule", formula == moments
    values = contraction_values(moments)
    total = sum(f * v for f, v in zip(F81, values))
    print(f"81 variables: L(q, sum P_i, sum P_ij, sum T_ij)={values} L(f)={total}")
    yield "contractions", values == (29160, 4 * 17820, 3 * 22680, 6 * 8100)
    yield "L(f)", total == -35640

    # Coefficients of the products of the projections I0, S, K, with their ranks 1, 5, 3.
    eigenvalues = {"I": (3, 1, 1), "S": (0, 1, 1), "K": (0, 1, -1)}
    rank, table = 0, {}
    for kinds in product("ISK", repeat=4):
        if kinds.count("K") % 2 == 0:
            value = sum(weight(c) * prod(eigenvalues[k][i] for k, i in zip(kinds, c))
                        for c in COLOURS)
            table.setdefault("".join(sorted(kinds)), set()).add(value)
            rank += prod({"I": 1, "S": 5, "K": 3}[k] for k in kinds) * (value > 0)
    yield "projection coefficients", rank == 931 and table == {
        "IIII": {360}, "IIIS": {60}, "IISS": {30}, "ISSS": {0}, "SSSS": {24},
        "IIKK": {90}, "IKKS": {0}, "KKSS": {0}, "KKKK": {40}}
    blocks = sign_blocks(range(81), moments)
    ranks = [eliminate(A) for A in blocks]
    yield "moment matrix", (sum(map(len, blocks)), len(blocks)) == (3321, 256)
    yield "positive semidefinite of rank 931", None not in ranks and sum(
        r for r, _ in ranks) == 931


def checks_dual79(path, compact, fail=False):
    data, moments, valid = read_moments(path)
    other, repeated, valid2 = read_moments(compact)
    kept = [x for x in range(81) if CELLS[x] not in ((0, 0, 0, 0), (0, 0, 1, 1))]
    yield "rows", valid and valid2 and (data["dim"], data["rank"], len(moments)) == (
        79, 3160, 9747) and other["S"] == kept and set(kept) >= {x for k in moments for x in k}
    yield "both files agree", moments == repeated
    if fail:
        key = next(iter(moments))
        moments[key] = -moments[key]
    values = contraction_values(moments)
    total = sum(f * v for f, v in zip(F79, values))
    print(f"79 variables: L(q, sum P_i, sum P_ij, sum T_ij)={values} L(f)={total}")
    yield "L(q)", values[0] > 0
    yield "L(f)", total == -1250171510993116
    blocks = sign_blocks(kept, moments)
    yield "moment matrix", (sum(map(len, blocks)), len(blocks)) == (3160, 256)
    yield "positive definite", all(eliminate(A) == (len(A), True) for A in blocks)


# ---- the convexity certificates ----

X_POINTS, V_POINTS = (0, 1, 4, 5), (2, 3, 6, 7)
SPLITS = ((0, 1, 4, 5), (0, 1, 4, 2), (0, 1, 2, 3))


def matchings(points):
    """Perfect matchings in lexicographic order, each a sorted tuple of sorted pairs."""
    if not points:
        yield ()
    for i in range(1, len(points)):
        for rest in matchings(points[1:i] + points[i + 1:]):
            yield ((points[0], points[i]),) + rest


MATCHINGS = list(matchings(tuple(range(8))))
NUMBER = {m: i for i, m in enumerate(MATCHINGS)}


def number(pairs):
    return NUMBER[tuple(sorted(tuple(sorted(p)) for p in pairs))]


BINOMIAL = [np.array([comb(a + k, k + 1) for a in range(len(MATCHINGS))], np.int64)
            for k in range(4)]


def position(S):
    """A multiset a <= b <= c <= d of numbers has the position
    a + C(b+1, 2) + C(c+2, 3) + C(d+3, 4), and smaller multisets use fewer terms."""
    return sum(BINOMIAL[k][S[:, k]] for k in range(S.shape[1]))


def unions(n):
    """Tables for multisets of the numbers 0, ..., n - 1. Returns (join, quadruples), where
    join[k][t] sends the position of a multiset of size k to that of its union with t."""
    S, join = np.zeros((1, 0), np.int16), []
    for k in range(4):
        larger, table = np.zeros((comb(n + k, k + 1), k + 1), np.int16), []
        for t in range(n):
            T = np.sort(np.concatenate([np.full((len(S), 1), t, np.int16), S], axis=1), axis=1)
            table.append(position(T).astype(np.int32))
            larger[table[-1]] = T
        join.append(table)
        S = larger
    return join, S


class Orbits:
    """Quadruples of matchings up to the order of the axes, the permutations of the four
    points of X, those of the four points of V, and the exchange of X and V."""

    def __init__(self):
        quadruples = unions(len(MATCHINGS))[1]
        exchange = lambda a, b: tuple(b if p == a else a if p == b else p for p in range(8))
        generators = [exchange(P[i], P[i + 1]) for P in (X_POINTS, V_POINTS) for i in range(3)]
        generators.append((2, 3, 0, 1, 6, 7, 4, 5))
        moves = []
        for g in generators:
            image = np.array([number((g[a], g[b]) for a, b in m) for m in MATCHINGS], np.int16)
            moves.append(position(np.sort(image[quadruples], axis=1)).astype(np.int32))
        label = np.arange(len(quadruples), dtype=np.int32)
        while True:
            new = label
            for move in moves:
                new = np.minimum(new, new[move])
            new = new[new]
            if np.array_equal(new, label):
                break
            label = new
        first, self.label = np.unique(label, return_inverse=True)
        self.count = len(first)

    def of(self, four):
        """The orbit of one quadruple of matching numbers."""
        return int(self.label[sum(comb(a + k, k + 1) for k, a in enumerate(sorted(four)))])


def operator_rank(table, chosen):
    """Rank of the block operator sum_k table[k] (x) D_chosen[k] on (R^3)^4 (x) R^m, or None
    if it is not positive semidefinite. D_t has the entry 1 at (i_0..i_3), (i_4..i_7) if
    i_p = i_q for every pair {p, q} of t."""
    m, G = table.shape[1], defaultdict(dict)
    for t, c in zip(chosen, table):
        entries = [(a, b, int(c[a, b])) for a in range(m) for b in range(m) if c[a, b]]
        if entries:
            for free in product(range(3), repeat=4):
                index = [0] * 8
                for (p, q), i in zip(MATCHINGS[t], free):
                    index[p] = index[q] = i
                row = 27 * index[0] + 9 * index[1] + 3 * index[2] + index[3]
                column = 27 * index[4] + 9 * index[5] + 3 * index[6] + index[7]
                for a, b, value in entries:
                    line = G[81 * a + row]
                    line[81 * b + column] = line.get(81 * b + column, 0) + value
    G = {i: {j: v for j, v in line.items() if v} for i, line in G.items()}
    G = {i: line for i, line in G.items() if line}
    if any(G.get(j, {}).get(i) != v for i, line in G.items() for j, v in line.items()):
        return None
    last = 1
    for rank in range(len(G) + 1):
        if not G:
            return rank
        if any(line.get(i, 0) <= 0 for i, line in G.items()):
            return None
        k = min(G)
        row = G.pop(k)
        pivot = row.pop(k)
        out = {}
        for i, line in G.items():
            head = line.pop(k, 0)
            new = {}
            for j in line.keys() | (row.keys() if head else set()):
                value, rest = divmod(pivot * line.get(j, 0) - head * row.get(j, 0), last)
                if rest:
                    return None
                if value:
                    new[j] = value
            if new:
                out[i] = new
        G, last = out, pivot
    return None


# Pairwise coprime moduli. Arithmetic of 64-bit integers is exact modulo the first one.
MODULI = (1 << 64, (1 << 31) - 1, (1 << 31) - 3)


def square_coefficients(Z, orbits):
    """Coefficients of 2^s 1260^4 times the sum of the positive terms, one for each orbit.

    They are computed modulo the three moduli and recovered from an explicit bound. The
    entries of W and c are at most 2^16. So a sum of products of these entries with reduced
    numbers stays below 2^63 for the two small moduli."""
    tables = [Z[f"c{k}"] for k in range(5)]
    denominators = [int(d) for d in Z["d"]]
    common = lcm(*denominators)
    owner = Z["li"].tolist()
    # The axes of every shape in decreasing order of the number of nonzero coefficients.
    order = [sorted(range(4), key=lambda a: -np.count_nonzero(tables[shape[a]]))
             for shape in Z["lam"].tolist()]
    shapes = [tuple(shape[a] for a in axes) for shape, axes in zip(Z["lam"].tolist(), order)]
    factors = [prod(common // denominators[k] for k in shape) for shape in shapes]
    column = [int(np.abs(c).sum(axis=0).max()) for c in tables]
    bound = sum(int(np.abs(Z[f"W{j}"]).sum()) ** 2 * int(np.abs(Z[f"N{j}"]).max())
                * prod(column[k] for k in shapes[i]) * factors[i]
                for j, i in enumerate(owner))
    assert 2 * bound < prod(MODULI) and gcd(*MODULI[1:]) == 1

    # Multisets of the 91 chosen matchings, and the orbits of the quadruples.
    join, quadruples = unions(len(Z["piv"]))
    label = orbits.label[position(np.sort(Z["piv"][quadruples], axis=1))]
    by_orbit = np.argsort(label, kind="stable")
    occurring, start = np.unique(label[by_orbit], return_index=True)

    def attach(Q, shape, step):
        """Replace the first pair index of Q by a matching and join it to the multiset."""
        table = tables[shape].reshape(len(Z["piv"]), -1)
        new = np.zeros((comb(len(table) + step, step + 1),) + Q.shape[2:], np.int64)
        for t, line in enumerate(table):
            used = np.nonzero(line)[0].tolist()
            if used:
                value = sum(int(line[x]) * Q[:, x] for x in used)
                # For fixed t different multisets have different unions with t.
                new[join[step][t]] += value
        return new

    def coefficients_modulo(m):
        reduce = (lambda a: a) if m == 1 << 64 else (lambda a: a % m)
        states = {}
        for i, (axes, shape) in enumerate(zip(order, shapes)):
            Q = 0
            for j in (j for j, l in enumerate(owner) if l == i):
                W = Z[f"W{j}"]
                Q = reduce(Q + reduce(W @ reduce(Z[f"N{j}"])) @ W.T)
            # Entry (a_1 .. a_4), (b_1 .. b_4) becomes a tensor in the pairs (a_i, b_i).
            size = [tables[k].shape[1] for k in Z["lam"][i]]
            Q = Q.reshape(size + size).transpose([x for a in axes for x in (a, a + 4)])
            Q = Q.reshape([1] + [size[a] ** 2 for a in axes])
            states[shape] = reduce(states.get(shape, 0) + reduce(Q * (factors[i] % m)))
        # Attach one axis at a time and add the states that have the same remaining shapes.
        for step in range(4):
            merged = {}
            for shape, Q in states.items():
                merged.setdefault(shape[1:], []).append(reduce(attach(Q, shape[0], step)))
            states = {shape: reduce(sum(parts)) for shape, parts in merged.items()}
        return np.add.reduceat(states[()][by_orbit], start).tolist()

    with ThreadPoolExecutor(len(MODULI)) as pool:
        results = list(pool.map(coefficients_modulo, MODULI))
    total, modulus = [0] * len(occurring), 1
    for m, values in zip(MODULI, results):
        inverse = pow(modulus, -1, m)
        total = [x + modulus * ((y - x) * inverse % m) for x, y in zip(total, values)]
        modulus *= m
    out = [0] * orbits.count
    for o, x in zip(occurring.tolist(), total):
        out[o] = x - modulus if 2 * x > modulus else x
    return out


def target(form, orbits):
    """Coefficients of |X|^2 |V|^2 D^2 f(X)[V, V]."""
    # Colour k pairs X with X and V with V. The other two colours pair X with V.
    first = (((0, 4), (2, 6)), ((0, 2), (4, 6)), ((0, 6), (2, 4)))
    out = [0] * orbits.count
    for c in NETWORKS:
        for k in range(3):
            role = {k: 0}
            for colour in range(3):
                role.setdefault(colour, len(role))
            four = [number(first[role[x]] + ((1, 5), (3, 7))) for x in c]
            out[orbits.of(four)] += 4 * form[KIND[c]]
    return out


def residual(Z, form, orbits):
    """The sum of the absolute values of the coefficients left over by the certificate,
    divided by 2^s 1260^4."""
    scale = lcm(*(int(d) for d in Z["d"])) ** 4 << int(Z["s"])
    left = [scale * x for x in target(form, orbits)]
    left[orbits.of([number(((0, 4), (1, 5), (2, 6), (3, 7)))] * 4)] -= scale * int(Z["delta"])
    left = [x - y for x, y in zip(left, square_coefficients(Z, orbits))]
    signs = [((-1) ** sum(g[i] > g[j] for i in range(4) for j in range(i + 1, 4)), g)
             for g in permutations(range(4))]
    for q, A in enumerate(SPLITS):
        B = [p for p in range(8) if p not in A]
        first = [(sign, number(zip(A, (B[i] for i in g)))) for sign, g in signs]
        for r, rest, z in zip(Z["rs"].tolist(), Z["rt"].tolist(), Z["rz"]):
            if r == q:
                for sign, t in first:
                    left[orbits.of([t] + rest)] -= sign * z
    return Fraction(sum(map(abs, left)), scale)


def refuse(text):
    raise ValueError("not an integer: " + text)


def read_certificate(path):
    """The arrays of data/cert81.json or data/cert79.json. The lists c, W and N of matrices
    become the arrays c0, c1, ..., W0, W1, ... and N0, N1, ..., and rz stays a list."""
    data = json.loads(Path(path).read_text(encoding="utf-8"),
                      parse_float=refuse, parse_constant=refuse)
    names = {"id", "f", "delta", "s", "d", "piv", "lam", "li", "rs", "rt", "rz", "c", "W", "N"}
    if data.keys() != names or any(type(z) is not int for z in data["rz"]):
        raise ValueError("unexpected content in " + str(path))
    Z = {"rz": data.pop("rz")}
    del data["id"]
    for name in "cWN":
        data.update((name + str(j), x) for j, x in enumerate(data.pop(name)))
    for name, values in data.items():
        a = np.array(values)
        if a.dtype.kind != "i":
            raise ValueError("not an array of 64-bit integers: " + name)
        Z[name] = a.astype(np.int64)
    return Z


def checks_certificate(path, form, factor, expected, orbits, fail=False):
    """The certificate at path proves D^2(factor f)(X)[V, V] >= (1 - expected) |X|^2 |V|^2."""
    Z = read_certificate(path)
    form = tuple(factor * x for x in form)
    count = len(Z["li"])
    N, W = [Z[f"N{j}"] for j in range(count)], [Z[f"W{j}"] for j in range(count)]
    sizes = [prod(Z[f"c{k}"].shape[1] for k in shape) for shape in Z["lam"].tolist()]
    yield "arrays", (
        tuple(Z["f"].tolist()) == form and int(Z["delta"]) == 1 and int(Z["s"]) > 0
        and (count, sum(map(len, N))) == (283, 3788)
        and Z["lam"].shape == (70, 4) and set(Z["lam"].ravel().tolist()) == set(range(5))
        and Z["piv"].shape == (91,) and set(Z["piv"].tolist()) <= set(range(105))
        and [Z[f"c{k}"].shape for k in range(5)] == [(91, m, m) for m in (1, 3, 6, 6, 3)]
        and max(int(np.abs(a).max()) for a in W + [Z[f"c{k}"] for k in range(5)]) <= 1 << 16
        and Z["rs"].shape == (2595,) == (len(Z["rz"]),) and Z["rt"].shape == (2595, 3)
        and set(Z["rs"].tolist()) <= {0, 1, 2}
        and set(Z["rt"].ravel().tolist()) <= set(range(105))
        and all(w.shape == (sizes[i], len(n)) and n.shape == (len(n), len(n))
                and np.array_equal(n, n.T) for i, w, n in zip(Z["li"].tolist(), W, N)))
    tables = [Z[f"c{k}"].copy() for k in range(5)]
    if fail:
        tables[0][0, 0, 0] += 1
        N[0] = -N[0]
    ranks = [operator_rank(c, Z["piv"].tolist()) for c in tables]
    yield "operators positive semidefinite", ranks == [9, 7, 5, 3, 1]
    definite = sum(eliminate(n) == (len(n), True) for n in N)
    yield "matrices positive definite", definite == count
    yield "orbits", orbits.count == 6011
    if fail:
        Z["N0"] = 2 * Z["N0"]
    epsilon = residual(Z, form, orbits)
    yield "residual", epsilon == expected and epsilon < 1
    print(f"f={form} operator ranks={ranks} positive definite={definite}/{count}"
          f" relations={len(Z['rz'])} residual={epsilon}"
          + (f" < 1/{epsilon.denominator // epsilon.numerator}" if 0 < epsilon < 1 else ""))


# ---- the axis length three is needed ----

# Two integer tensors of size 4 x 2 x 3 x 2, given by their nonzero entries.
X48 = {(0, 0, 0, 1): -3, (0, 0, 1, 0): -2, (0, 1, 2, 1): 2, (1, 0, 2, 0): 2,
       (1, 1, 0, 0): 3, (1, 1, 1, 1): -2, (2, 0, 2, 1): 2, (2, 1, 0, 1): 3,
       (2, 1, 1, 0): 2, (3, 0, 0, 0): 3, (3, 0, 1, 1): -2, (3, 1, 2, 0): -2}
Y48 = {(0, 0, 2, 0): -2, (0, 1, 0, 0): -3, (0, 1, 1, 1): 2, (1, 0, 0, 1): 3,
       (1, 0, 1, 0): 2, (1, 1, 2, 1): -2, (2, 0, 0, 0): -3, (2, 0, 1, 1): 2,
       (2, 1, 2, 0): 2, (3, 0, 2, 1): -2, (3, 1, 0, 1): -3, (3, 1, 1, 0): -2}


def evaluate(form, X):
    """The form at a sparse tensor X, by summation over the first three factors."""
    total = 0
    for c in NETWORKS:
        value = 0
        for p, q, r in product(X, repeat=3):
            index = []
            for axis, colour in enumerate(c):
                # The position joined to the fourth one, and the pair that has to agree.
                last, u, v = ((r, p, q), (q, p, r), (p, q, r))[colour]
                if u[axis] != v[axis]:
                    break
                index.append(last[axis])
            else:
                value += X[p] * X[q] * X[r] * X.get(tuple(index), 0)
        total += form[KIND[c]] * value
    return total


def checks_48(fail=False):
    Y = {k: abs(v) for k, v in Y48.items()} if fail else Y48
    size = [1 + max(k[axis] for k in [*X48, *Y]) for axis in range(4)]
    yield "size", size == [4, 2, 3, 2]
    total = lambda s: {k: X48.get(k, 0) + s * Y.get(k, 0) for k in X48.keys() | Y.keys()}
    second = (evaluate(F81, total(1)) + evaluate(F81, total(-1))
              - 2 * evaluate(F81, X48) - 2 * evaluate(F81, Y))
    print(f"4x2x3x2 tensors, 48 variables: D^2 f(X)[Y,Y]={second}")
    yield "negative second derivative", second == -12096
