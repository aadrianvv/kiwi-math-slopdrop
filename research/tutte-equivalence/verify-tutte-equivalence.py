#!/usr/bin/env python3
"""Finite checks for the four-star Tutte-equivalence proof. Python 3.10+."""

from itertools import permutations, product
from math import prod


def star_table(q, v):
    # Sum actual edge weights over the four-star gadget's individual centers.
    return {
        (a, b, c): sum(prod(1 + v * (d == e) for e in (a, b, c)) for d in range(q))
        for a, b, c in product(range(q), repeat=3)
    }


def raw_transfer(q, star, control):
    """Full ordered-pair matrix. No antisymmetry or support simplification."""
    pairs = list(product(range(q), repeat=2))
    a, b = control
    return [[star[s, u, a] * star[s, w, b] * star[t, u, b] * star[t, w, a]
             for u, w in pairs] for s, t in pairs]


def multiply(left, right):
    cols = list(zip(*right))
    return [[sum(map(int.__mul__, row, col)) for col in cols] for row in left]


def parameters(q, v):
    A = q + 3 * v
    B = A + v**2
    C = A + 3 * v**2 + v**3
    return A, B**3 - A**2 * C


def local():
    checked = 0
    for q in range(3, 7):
        for v in (-2, -1, 0, 1, 2):
            star = star_table(q, v)
            A, F = parameters(q, v)
            for a, b in product(range(q), repeat=2):
                matrix = raw_transfer(q, star, (a, b))
                for i, j in permutations(range(q), 2):
                    row = matrix[q * i + j]
                    for s, t in permutations(range(q), 2):
                        delta = row[q * s + t] - row[q * t + s]
                        shared = {i, j} & {s, t} & {a, b}
                        if a == b or len(shared) != 1:
                            assert delta == 0
                        elif j == s and i not in (a, b) and t not in (a, b):
                            assert delta == (1 if j == a else -1) * F * (A + v*v*(i == t))
                        checked += 1
    print('Local ordered-pair entries visited:', checked, flush=True)


def raw_difference(q, v, controls, cache):
    star = star_table(q, v)

    def transfer(c):
        if (q, v, c) not in cache:
            cache[q, v, c] = raw_transfer(q, star, c)
        return cache[q, v, c]

    mat = transfer(controls[0])
    for c in controls[1:]:
        mat = multiply(mat, transfer(c))
    return sum(mat[q * i + j][q * i + j] - mat[q * i + j][q * j + i]
               for i, j in product(range(q), repeat=2))


def cyclic():
    # Two four-step units, already assigned colors on controls. Include
    # positive, negative, zero and equal-control cases. A collision can
    # violate consecutive disjointness; it must still annihilate the trace.
    samples = [
        (8, (0, 1), (0, 1), (4, 5), (4, 5), 16),
        (8, (0, 1), (1, 0), (4, 5), (4, 5), -16),
        (9, (0, 1), (0, 8), (4, 5), (4, 5), 8),
        (9, (0, 1), (8, 0), (4, 5), (4, 5), -8),
        (10, (0, 1), (8, 9), (4, 5), (4, 5), 0),
        (8, (0, 1), (2, 2), (4, 5), (4, 5), 0),
    ]
    tested = 0
    for v in (-1, 1, 2):
        cache = {}
        for q, u, w, r, s, inner_product in samples:
            A, F = parameters(q, v)
            controls = [u, (2, 3), w, (2, 3), r, (6, 7), s, (6, 7)]
            actual = raw_difference(q, v, controls, cache)
            expected = 2 * F**8 * A**4 * v**8 * inner_product
            assert actual == expected, (q, v, controls, actual, expected)
            tested += 1
    print('Full ordered-pair cyclic transfer checks:', tested)


if __name__ == '__main__':
    local()
    cyclic()
