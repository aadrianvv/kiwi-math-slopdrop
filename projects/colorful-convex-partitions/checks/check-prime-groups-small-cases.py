"""SANITY-ONLY brute-force test of the statement of 02-prime-groups.md (not of its proof).

For n = 3 groups in R^3 (d = 3) it draws random integer point sets with feasible color
profiles that are NOT covered by the published cases (m >= d+2 colors, or k > d with
m >= d+1 colors and no mergeable reduction to d colors), checks general position
exactly, and searches all partitions into three groups of size k for one whose groups
are 3-colorful with pairwise disjoint convex hulls.

Hull-disjointness test (exact, integer arithmetic): for finite sets P, Q with P u Q in
general position in R^3 and |P u Q| >= 4, conv P and conv Q are disjoint iff some plane
through three points of P u Q has P on one closed side and Q on the other (the
pointed-cone vertex argument of 04-no-binary-first-cut.md, plus the fact that at most
three affinely independent points lie on such a plane).
Standard library only.  Usage: python3 check-prime-groups-small-cases.py [trials]
"""
import random
import sys
from itertools import combinations


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def det3(u, v, w):
    return (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0])
            + u[2] * (v[0] * w[1] - v[1] * w[0]))


def orient(a, b, c, x):
    return det3(sub(b, a), sub(c, a), sub(x, a))


def general_position(X):
    for a, b, c in combinations(X, 3):
        u, v = sub(b, a), sub(c, a)
        if (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]) == (0, 0, 0):
            return False
    return all(orient(a, b, c, x) != 0 for a, b, c, x in combinations(X, 4))


def disjoint_hulls(P, Q):
    U = P + Q
    for a, b, c in combinations(U, 3):
        sp = [orient(a, b, c, x) for x in P]
        sq = [orient(a, b, c, x) for x in Q]
        if (min(sp) >= 0 and max(sq) <= 0) or (max(sp) <= 0 and min(sq) >= 0):
            return True
    return False


def partitions3(idx, k):
    idx = list(idx)
    first = idx[0]
    for rest1 in combinations(idx[1:], k - 1):
        g1 = (first,) + rest1
        rem = [i for i in idx if i not in g1]
        f2 = rem[0]
        for rest2 in combinations(rem[1:], k - 1):
            g2 = (f2,) + rest2
            g3 = tuple(i for i in rem if i not in g2)
            yield g1, g2, g3


def solve(X, col, k, d=3):
    sep = {}
    def ok(g, h):
        key = (g, h)
        if key not in sep:
            sep[key] = disjoint_hulls([X[i] for i in g], [X[i] for i in h])
        return sep[key]
    for gs in partitions3(range(len(X)), k):
        if any(len({col[i] for i in g}) < d for g in gs):
            continue
        if ok(gs[0], gs[1]) and ok(gs[0], gs[2]) and ok(gs[1], gs[2]):
            return gs
    return None


PROFILES = [  # (k, color stocks) for n = 3, d = 3; all satisfy sum min(c,3) >= 9
    (3, (2, 2, 2, 2, 1)),      # Kano-Suzuki case k = d, m = 5 = d + 2 (open in general)
    (3, (2, 2, 2, 1, 1, 1)),   # m = 6 = 2d
    (4, (2, 2, 2, 2, 2, 2)),   # k = d + 1, m = 6 = 2d, no heavy color
    (4, (5, 2, 2, 2, 1)),      # one heavy color, r = 2 light witnesses needed
]


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(20261210)
    total = 0
    for k, stock in PROFILES:
        col = [c for c, s in enumerate(stock) for _ in range(s)]
        assert len(col) == 3 * k and sum(min(s, 3) for s in stock) >= 9
        for _ in range(trials):
            while True:
                X = [tuple(rng.randrange(-30, 31) for _ in range(3)) for _ in col]
                if general_position(X):
                    break
            assert solve(X, col, k) is not None, (k, stock, X)
            total += 1
    print(f"all {total} random instances (n=3, d=3, profiles {PROFILES}) admit 3 colorful hull-disjoint groups")


if __name__ == "__main__":
    main()
