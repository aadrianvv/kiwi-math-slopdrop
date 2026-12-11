#!/usr/bin/env python3
"""Independent exact check at L=679. Not an input to the Lean proof."""
from collections import Counter
from itertools import combinations

types = (0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 10, 10, 10, 10)
rows = [(1,) + tuple(1 if t == 2*j-1 else 2 if t == 2*j else 0
                    for j in range(1, 6)) for t in types]
seed = [tuple(x[j] - (100 if j == 0 else 1)*x[-1] for j in range(5))
        + (x[-1],) for x in rows]


def det(a):
    """Fraction-free elimination with row pivoting and exact division."""
    a = [list(row) for row in a]
    if not a:
        return 1
    sign, prev = 1, 1
    for j in range(len(a)-1):
        p = next((p for p in range(j, len(a)) if a[p][j]), None)
        if p is None:
            return 0
        if p != j:
            a[p], a[j] = a[j], a[p]
            sign *= -1
        pivot = a[j][j]
        for i in range(j+1, len(a)):
            for k in range(j+1, len(a)):
                a[i][k], rem = divmod(pivot*a[i][k] - a[i][j]*a[j][k], prev)
                assert rem == 0
            a[i][j] = 0
        prev = pivot
    return sign*a[-1][-1]


polys, marked = {}, {}
for k in range(7):
    layers = Counter()
    for c in combinations(range(6), k):
        a = b = 0
        for r in combinations(range(15), k):
            if det([[seed[i][j] for j in c] for i in r]):
                a += 1
                b += 0 in r
        degree = k - (5 in c)
        mult = 2 if 5 in c else 1
        layers[degree] += mult*a
        if degree == 5:
            marked[k] = (a, b)
    polys[k] = layers

assert marked == {5: (952, 244), 6: (476, 120)}
L = 679
layers = [sum(a*L**d for d, a in poly.items()) for poly in polys.values()]
anti = (244 + 2*(476-120))*L**5
assert max(layers) == 137976170645410720
assert anti == 137977020880625444
assert anti > max(layers)
print(f"15 x {5*L+2} witness: antichain {anti}; largest rank {max(layers)}")
