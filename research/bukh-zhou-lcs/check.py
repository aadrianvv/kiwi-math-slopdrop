#!/usr/bin/env python3
"""Exhaustive small structural audit; not used by the proof."""
from bisect import bisect_right
from itertools import product, permutations
from collections import Counter, defaultdict
from math import isqrt, factorial
from fractions import Fraction


def longest_chain(points):
    # Nondecreasing in both coordinates, including all tied copies.
    # This allows adversarial tie orders, hence upper bounds every LCS.
    tails = []
    for _, y in sorted(points):
        i = bisect_right(tails, y)
        if i == len(tails):
            tails.append(y)
        else:
            tails[i] = y
    return len(tails)


def structural(p):
    labels = list(product(range(p), repeat=3))
    orders = [[((i*i*x+i*y+z) % p, (2*i*x+y) % p)
               for x, y, z in labels] for i in range(p)]
    cells_tested = 0
    peak = Fraction()
    for i, first in enumerate(orders):
        for t in range(1, p+1):
            blocks = Counter((a, u//t) for a, u in first)
            assert len(blocks) == p*((p+t-1)//t)
            assert max(blocks.values()) <= p*t
        for j, second in enumerate(orders):
            if i == j:
                continue
            cells = defaultdict(list)
            for (a, u), (b, v) in zip(first, second):
                cells[a, b].append((u, v))
            assert len(cells) == p*p
            for (a, b), pairs in cells.items():
                assert len(pairs) == p
                assert len({u for u, _ in pairs}) == p
                assert len({v for _, v in pairs}) == p
                d = 2*(a-b)*pow(i-j, -1, p) % p
                assert all(u+v in (d, d+p) for u, v in pairs)
                for t in range(1, p+1):
                    chain = longest_chain((u//t, v//t) for u, v in pairs)
                    assert chain <= 2*t
                    peak = max(peak, Fraction(chain, t))
                    cells_tested += 1
    print(f"p={p}: {cells_tested} (i,j,a,b,t) cases, maximum chain/t={peak}")


def uniform_order():
    # By relabelling, one uniform ordering can be fixed to identity.
    for size in range(1, 9):
        total = sum(longest_chain(enumerate(w))
                    for w in permutations(range(size)))
        assert total**2 <= 49*size*factorial(size)**2
    print("uniform tie-order expectations through 8 labels checked")


def example():
    p, t = 2**31-1, 1024
    assert all(p % m for m in range(2, isqrt(p)+1))
    assert 32*t < isqrt(p)
    assert t == 32**2
    assert Fraction(1, 8)+Fraction(14, 32) == Fraction(9, 16) < 1
    print(f"finite example: p={p}, n={p**3}, ratio < 9/16")


if __name__ == "__main__":
    for p in (3, 5, 7, 11):
        structural(p)
    uniform_order()
    example()

