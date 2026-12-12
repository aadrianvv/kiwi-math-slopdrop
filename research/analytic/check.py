"""Exact finite checks of the displayed formulas. Run with Python 3.10+."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, perm


def product(roots):
    """Descend in powers of t."""
    coeff = [1]
    for root in roots:
        coeff = [a - root * b for a, b in zip(coeff + [0], [0] + coeff)]
    return coeff


def terminal(roots, r):
    # Differentiate the product n-r times, then divide by (n-r)!.
    n = len(roots)
    return [comb(n - i, n - r) * a for i, a in enumerate(product(roots)[: r + 1])]


def laurent(num, den, width):
    """Coefficients of t^{-1},...,t^{-width} for a proper quotient."""
    rev = [0] * (len(den) - 1 - len(num)) + num + [0] * width
    coeff = []
    for k in range(width):
        prev = sum(b * a for b, a in zip(den[1:], reversed(coeff)))
        coeff.append(Q(rev[k] - prev, den[0]))
    return coeff


def moments(poly):
    degree = len(poly) - 1
    derivative = [(degree - i) * a for i, a in enumerate(poly[:-1])]
    return laurent(derivative, poly, 2 * degree - 1)


def sets(n, j):
    return [frozenset(s) for s in combinations(range(n), j)]


def inner(row, column):
    return sum(a * b for a, b in zip(row, column, strict=True))


def finite(roots, r):
    n = len(roots)
    c = n - r + 1
    f = terminal(roots, r)
    subsets = sets(n, r - 1)
    count = len(subsets)
    m = [product(roots[i] for i in s) for s in subsets]
    v = [laurent(poly, f, r) for poly in m]
    # Compute the incidence Gram entries by counting common j-subsets
    # directly, including both means subtracted by the projections.
    for a in range(max(0, 2 * r - 2 - n), r):
        value = Q(c * c, r)
        for j in range(1, r):
            centered = comb(a, j) - Q(comb(r - 1, j) ** 2, comb(n, j))
            value += Q(c * (c + 1) * factorial(j), perm(r, j + 1)) * centered
        assert value == Q(c * (n - 2 * r + 2 + a), r - a)

    for direction in ([1] * n, [(-1) ** i * (i + 2) for i in range(n)]):
        # Compute g from coordinate derivatives on the deleted root lists.
        g = [0] * r
        for i, h in enumerate(direction):
            deletion = terminal(roots[:i] + roots[i + 1 :], r - 1)
            g = [a + h * b for a, b in zip(g, deletion, strict=True)]
        power = laurent(g, f, 2 * r - 1)
        if direction == [1] * n:
            assert power == moments(f)
        G = [[Q(c * sum(direction[i] for i in set(range(n)) - s - t),
                r - len(s & t)) for t in subsets] for s in subsets]
        assert len(G) == count
        vt = list(zip(*v))
        for p in range(r):
            image = [inner(row, vt[p]) for row in G]
            for q in range(r):
                assert inner(vt[q], image) == power[p + q]


def outlier(roots, r):
    total = sum(roots)

    def K(d, omit):
        poly = product([-total] * d)
        for i, a in enumerate(roots):
            if i not in omit:
                der = [0] + [(d - k) * b for k, b in enumerate(poly[:-1])]
                poly = [b - a * h for b, h in zip(poly, der, strict=True)]
        return poly

    f = K(r, set())
    power = moments(f)
    gram = [[Q(power[p] * power[q], r) for q in range(r)] for p in range(r)]
    for j in range(1, r):
        for subset in sets(len(roots), j):
            row = laurent(K(r - 1 - j, subset), f, r)
            assert row[: j + 1] == [0] * j + [1]
            weight = factorial(j) * perm(r, j + 1)
            for i in subset:
                weight *= roots[i] ** 2
            for p in range(j, r):
                for q in range(j, r):
                    gram[p][q] += weight * row[p] * row[q]
    assert all(gram[p][q] == power[p + q] for p in range(r) for q in range(r))


if __name__ == "__main__":
    cases = 0
    for n in range(2, 9):
        for r in range(2, n + 1):
            for x in ([i * i - 4 for i in range(n)], [i % 3 - 1 for i in range(n)]):
                finite(x, r)
                cases += 1
    print(f"Finite Gram and directional formulas passed on {cases} inputs.")
    for r in range(2, 13):
        for x in ([2, -1, 4], [-2, 1, 0, 3, 1, 2, -7]):
            outlier(x, r)
    print("Centered outlier formula passed on 22 inputs through degree 12.")
