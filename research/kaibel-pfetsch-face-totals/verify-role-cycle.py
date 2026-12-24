#!/usr/bin/env python3
"""Independent finite checks for the role-cycle construction. Python 3.10+."""

from itertools import combinations, product
from math import comb, factorial
from random import Random


def build(n, tables):
    """Return bitmasks of larger-index vertices NOT adjacent to each vertex."""
    roles = tuple(combinations(range(n), 3))
    b = len(roles)
    assert b >= 3 and len(tables) == b
    entries = []
    for pos in range(b):
        for role, triple in enumerate(roles):
            for vals in product(range(2), repeat=3):
                ok = vals in tables[role]
                wires = dict(zip(triple, vals))
                for start, choice in product(range(2), repeat=2):
                    end = start if ok else choice
                    # Distinct entries even if they have identical endpoints.
                    entries.append((pos, role, wires, start, end))
    larger = [0] * len(entries)
    for i, (p, r, a, s, t) in enumerate(entries):
        for j in range(i + 1, len(entries)):
            q, w, c, u, v = entries[j]
            if p == q or r == w:
                continue
            if any(a[k] != c[k] for k in a.keys() & c.keys()):
                continue
            if ((p + 1) % b == q and t != u) or ((q + 1) % b == p and v != s):
                continue
            larger[i] |= 1 << j
    return larger


def enumerate_independent(larger, b):
    """Unweighted graph search. No cyclic, transfer or role formula used."""
    counts = [0] * (b + 1)

    def visit(size, possible):
        counts[size] += 1
        while possible:
            bit = possible & -possible
            possible -= bit
            visit(size + 1, possible & larger[bit.bit_length() - 1])

    visit(0, (1 << len(larger)) - 1)
    return counts


def predicted(n, tables):
    roles = tuple(combinations(range(n), 3))
    b = len(roles)
    result = [1]
    for k in range(1, b):
        union_sum = sum(
            comb(n, u) * 2**u * sum(
                (-1) ** (u - v) * comb(u, v) * comb(comb(v, 3), k)
                for v in range(u + 1)
            ) for u in range(n + 1)
        )
        position_sum = 0
        for r in range(1, min(k, b - k) + 1):
            numerator = b * comb(k - 1, r - 1) * comb(b - k - 1, r - 1)
            assert numerator % r == 0
            position_sum += 2**(k + r) * (numerator // r)
        result.append(factorial(k) * position_sum * union_sum)
    sat = sum(
        all(tuple(a[i] for i in triple) in tables[j] for j, triple in enumerate(roles))
        for a in product(range(2), repeat=n)
    )
    result.append(factorial(b) * 2**b * (2**n + sat))
    return sat, result


def examples():
    # Roles correspond to (0,1,2), (0,1,3), (0,2,3), (1,2,3).
    all3 = set(product(range(2), repeat=3))
    yield 'tautology', [all3] * 4
    yield 'contradiction', [set(), all3, all3, all3]
    for op, fn in [
        ('AND', lambda a, b: a & b), ('OR', lambda a, b: a | b),
        ('XOR', lambda a, b: a ^ b),
    ]:
        # w2 = op(w0,w1), w3 = NOT w2, w3 = 1.
        yield op, [
            {(a, b, c) for a, b, c in all3 if c == fn(a, b)},
            all3,
            {(a, c, d) for a, c, d in all3 if d != c},
            {(b, c, d) for b, c, d in all3 if d == 1},
        ]
    rng = Random(20261213)
    for i in range(12):
        yield 'random-' + str(i), [
            {vals for vals in sorted(all3) if rng.randrange(2)} for _ in range(4)
        ]


if __name__ == '__main__':
    tested = 0
    for name, tables in examples():
        graph = build(4, tables)
        sat, expect = predicted(4, tables)
        actual = enumerate_independent(graph, 4)
        assert expect == actual, (name, sat, expect, actual)
        print(name, 'sat:', sat, 'polynomial:', actual)
        tested += 1
    print('Checks passed:', tested)
