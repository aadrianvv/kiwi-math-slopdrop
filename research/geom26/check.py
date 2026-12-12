"""Finite choices for the six-point Helly construction. Run with Python 3."""
from itertools import combinations, permutations

V = frozenset(range(6))
pairs = ("15 35 04 12 23 34", "24 02 13 45 05 01")
ranks = ("034521 103452 120435 541023 152304 235140",
         "021543 402153 420315 514023 453201 325410")

def unpack(text):
    return [tuple(map(int, block)) for block in text.split()]

N = [unpack(text) for text in pairs]
R = [unpack(text) for text in ranks]

assert len({frozenset(pair) for side in N for pair in side}) == 12
for o in V:
    assert not (set(N[0][o]) & set(N[1][o]))
    for side in N:
        assert len(set(side[o]) - {o}) == 2

for k in V:
    successor = {}
    for o in V:
        for side in N:
            if k in side[o]:
                successor[o], = set(side[o]) - {k}
    for i, j, l in permutations(V - {k}, 3):
        assert (successor.get(i), successor.get(j), successor.get(l)) != (j, l, i)

def eligible(T, side):
    return [k for k in sorted(T)
            if all(side[i][k] > side[i][j] for i, j in permutations(T - {k}))]

for T in combinations(V, 3):
    left, right = [eligible(set(T), side) for side in R]
    assert any(i != j for i in left for j in right), T

for side, rows in zip(N, R):
    for i, row in enumerate(rows):
        assert set(row) == V and row[i] == 0
        for o, pair in enumerate(side):
            if i != o and i not in pair:
                assert max(V - {i, o}, key=row.__getitem__) in pair
print("PASS: 12 negative pairs, 6 successor maps, 20 triples and 12 exposing orders")

from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb


def upper(d):
    # A parity with w triples of X can contain at most capacity[w] points.
    capacity = [max(j for j in range(7) if comb(j, 3) <= w)
                for w in range(21)]
    best = 0
    for X in combinations_with_replacement(range(2**d), 6):
        w = Counter(a ^ b ^ c for a, b, c in combinations(X, 3))
        best = max(best, sum(capacity[w[r]] for r in range(2**d)) - 6)
    return best


def minus(x, y):
    return tuple(i - j for i, j in zip(x, y))


def reflect(x, u):
    return tuple(2 * j - i for i, j in zip(x, u))


def g2():
    B = {(0, 1), (2, 0), (3, 0), (4, 1), (4, 2), (2, 3), (1, 3), (0, 2)}
    X = set(product((1, 2, 3), (1, 2)))
    return B, X


def g3():
    one = (1, 1, 1)
    E = {(0, 0, 0), (2, 0, 0), (0, 2, 0), (0, 0, 2)}
    B = E | {minus(one, x) for x in E}
    X = {x for x in product(range(2), repeat=3) if 0 < sum(x) < 3}
    for x in X:
        u = (0, 1, 0) if x in [(0, 0, 1), (1, 1, 0)] else (0, 0, 1)
        B.update((reflect(x, u), reflect(x, minus(one, u))))
    return B, X


def g4():
    sq = set(product(range(2), repeat=2))
    E = {(1, 0), (0, 1)}
    zero = (0, 0)
    B = {(i, j, 0, 0) for i, j in product(range(-1, 3), repeat=2)
         if (i in (0, 1)) != (j in (0, 1))}
    for x in sq:
        B.update([minus(zero, x) + (1, 1), x + (-1, 1), x + (1, -1)])
        for s in E:
            B.add(x + minus(zero, s))
            if x != zero:
                B.update([x + s, minus(zero, x) + s])
    X = {x + zero for x in sq} | {zero + s for s in E}
    return B, X


def certify(B, X, target):
    assert len(B) == target and len(X) == 6 and B.isdisjoint(X)
    assert all(any(reflect(v, x) in B for v in B) for x in X)
    d = len(next(iter(B)))
    grid = set(product(*(range(min(t), max(t) + 1) for t in zip(*B))))
    exposed = set()
    for w in product(range(-4, 5), repeat=d):
        def score(x):
            return sum(u * v for u, v in zip(x, w))

        values = {x: score(x) for x in B}
        best = max(values.values())
        faces = [x for x in B if values[x] == best]
        if len(faces) == 1:
            exposed.add(faces[0])
        grid = {x for x in grid if score(x) <= best}
    assert exposed == B and grid == B | X
    print(f"PASS: dimension {d}, {target} vertices, 6 nonvertices")


assert upper(3) == 20
certify(*g2(), 8)
certify(*g3(), 20)
certify(*g4(), 40)
