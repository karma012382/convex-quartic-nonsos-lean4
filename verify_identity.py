"""Exact integer checks for the sum-of-squares identity (6.3) on third-order tensors.

For a real tensor X let s = |X|^2 and Q = P1 + P2 + P3 - 2T as in Section 6 of the paper.
The identity writes 12 s (3 s^2 - 2 Q) as a sum of fourteen terms c |cubic tensor|^2 with
c > 0. The first part compares the coefficients of all contraction diagrams, which proves
the identity for every size. The second part evaluates both sides on integer tensors.
Only the Python standard library is used and every operation is on integers.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product

FREE = "free"
WEIGHTS = {"U": 3, "V": 4, "W": 1, "S-2H": 4, "H": 8, "G": 4}

# A cubic tensor is a combination of half diagrams on three copies 0, 1, 2 of X. On each axis
# a half diagram either leaves the legs of all three copies free, or it leaves the leg of one
# copy free (this copy is the entry) and joins the legs of the other two copies.
X_S, H = (0, 0, 0), (0, 1, 2)
G = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def cubic_tensors():
    """The fourteen pairs (weight, {half diagram: coefficient})."""
    out = []
    for axis in range(3):
        def b(p, q):
            rest = [p, q]
            rest.insert(axis, FREE)
            return tuple(rest)
        out += [
            (WEIGHTS["U"], {b(0, 2): 1, b(1, 2): -1, b(2, 0): 1, b(2, 1): -1,
                            b(0, 0): -2, b(1, 1): 2}),
            (WEIGHTS["V"], {b(0, 1): 1, b(1, 0): -1}),
            (WEIGHTS["W"], {b(0, 2): 1, b(1, 2): -1, b(2, 0): -1, b(2, 1): 1})]
    out += [(WEIGHTS["S-2H"], {G[0]: 2, G[1]: 2, G[2]: 2, X_S: -3, H: -2}),
            (WEIGHTS["H"], {H: 1})]
    return out + [(WEIGHTS["G"], {G[i]: 1, G[j]: -1}) for i, j in ((0, 1), (0, 2), (1, 2))]


@lru_cache(None)
def canonical(diagram):
    """Smallest form of three perfect matchings of {0..5} under renaming of the copies."""
    return min(tuple(tuple(sorted(tuple(sorted((g[a], g[b]))) for a, b in m)) for m in diagram)
               for g in permutations(range(6)))


def glue(left, right):
    """The closed diagram of the inner product of two half diagrams."""
    out = []
    for p, q in zip(left, right):
        if p == FREE:
            out.append(((0, 3), (1, 4), (2, 5)))
        else:
            u, v = [x for x in range(3) if x != p], [x + 3 for x in range(3) if x != q]
            out.append(tuple(sorted([(p, q + 3), tuple(u), tuple(v)])))
    return canonical(tuple(out))


def diagram_sums():
    """Coefficients of all closed diagrams on the left and on the right side."""
    right = defaultdict(int)
    for weight, tensor in cubic_tensors():
        for h, x in tensor.items():
            for k, y in tensor.items():
                right[glue(h, k)] += weight * x * y
    # Copies 0, 1, 3, 4 carry a quartic contraction, copies 2 and 5 the factor s.
    pairing = (((0, 1), (3, 4)), ((0, 3), (1, 4)), ((0, 4), (1, 3)))
    left = defaultdict(int)
    for colours, weight in (((0, 0, 0), 36), ((1, 0, 0), -24), ((0, 1, 0), -24),
                            ((0, 0, 1), -24), ((0, 1, 2), 48)):
        left[canonical(tuple(tuple(sorted(pairing[c] + ((2, 5),))) for c in colours))] += weight
    return left, right


def evaluate(X, size, half):
    """The entries of the tensor of one half diagram, by direct summation."""
    cells = list(product(*map(range, size)))
    out = defaultdict(int)
    for copies in product(cells, repeat=3):
        index = []
        for axis, p in enumerate(half):
            legs = [c[axis] for c in copies]
            if p == FREE:
                index += legs
                continue
            entry = legs.pop(p)
            if legs[0] != legs[1]:
                break
            index.append(entry)
        else:
            out[tuple(index)] += X[copies[0]] * X[copies[1]] * X[copies[2]]
    return out


def both_sides(X, size):
    s = sum(x * x for x in X.values())
    P = 0
    for axis in range(3):
        gram = defaultdict(int)
        for c, x in X.items():
            for i in range(size[axis]):
                gram[c[axis], i] += x * X[c[:axis] + (i,) + c[axis + 1:]]
        P += sum(v * v for v in gram.values())
    T = sum(X[a, b, c] * X[a, e, f] * X[d, b, f] * X[d, e, c] for a, b, c in X for d, e, f in X)
    values, right = {}, 0
    for weight, tensor in cubic_tensors():
        entries = defaultdict(int)
        for half, x in tensor.items():
            if half not in values:
                values[half] = evaluate(X, size, half)
            for index, v in values[half].items():
                entries[index] += x * v
        right += weight * sum(v * v for v in entries.values())
    return 12 * s * (3 * s * s - 2 * (P - 2 * T)), right


def tensor(size, seed):
    """A fixed integer tensor with entries between -3 and 3."""
    out = {}
    for c in product(*map(range, size)):
        seed = (seed * 1103515245 + 12345) % (1 << 31)
        out[c] = (seed >> 16) % 7 - 3
    return out


def checks_identity(fail=False):
    if fail:
        WEIGHTS["W"] = 2
    left, right = diagram_sums()
    different = sum(left[d] != right[d] for d in left.keys() | right.keys())
    print(f"identity (6.3): terms={len(cubic_tensors())} diagrams={len(right)}"
          f" different coefficients={different}")
    yield "diagrams", (len(cubic_tensors()), len(right)) == (14, 16)
    yield "coefficients", different == 0
    for n, size in enumerate([(2, 2, 2), (2, 3, 2), (3, 2, 3)]):
        x, y = both_sides(tensor(size, n + 5), size)
        yield "values on " + "x".join(map(str, size)), x == y > 0
    # Multiplication of complex numbers, where 2Q = 3s^2.
    X = dict.fromkeys(product(range(2), repeat=3), 0)
    X.update({(0, 0, 0): 1, (0, 1, 1): 1, (1, 1, 0): 1, (1, 0, 1): -1})
    yield "equality case", both_sides(X, (2, 2, 2)) == (0, 0)
