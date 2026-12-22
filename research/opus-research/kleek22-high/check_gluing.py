#!/usr/bin/env python3
"""Exact test of the gluing in PROOF.md, section 7, for n = 3, N = 8, d = 6.

Takes charts found by check_charts.py (both types: full-dimensional recession cone, and product type m = 2),
truncates them, places the blocks in Q^6 as in section 7, and verifies in rational arithmetic that every vertex of
every block satisfies all inequalities z_i >= 0 of every chart, and that phi(vertices of Q) lies in the block of its
chart.  This gives P meets the 3-flat exactly in phi(Q) for every one of the 3-polytopes Q used.

usage: check_gluing.py (number of charts with cone) (number of product charts) seed
"""
import sys, random, itertools
from fractions import Fraction as F
import check_charts as cc
n, k, N, d = 3, 2, 8, 6

def solve2(A, b):
    D = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    if D == 0: return None
    return [(b[0] * A[1][1] - A[0][1] * b[1]) / D, (A[0][0] * b[1] - b[0] * A[1][0]) / D]

def box_vertices(A, b, top):
    """vertices of {A z = b, 0 <= z_i <= top}, A with two rows"""
    out = set()
    for I in itertools.combinations(range(N), 2):
        rest = [i for i in range(N) if i not in I]
        for v in itertools.product([F(0), top], repeat=N - 2):
            z = [None] * N
            for i, a in zip(rest, v): z[i] = a
            x = solve2([[A[r][i] for i in I] for r in (0, 1)], [b[r] - sum(A[r][i] * z[i] for i in rest) for r in (0, 1)])
            if x is None: break
            if 0 <= min(x) and max(x) <= top: z[I[0]], z[I[1]] = x; out.add(tuple(z))
    return sorted(out)

def null_basis(rows, idx):
    """basis of {z supported on idx, rows . z = 0}"""
    rows = [list(r) for r in rows]; piv = []; r = 0
    for c in idx:
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]; q = rows[r][c]; rows[r] = [a / q for a in rows[r]]
        for i in range(len(rows)):
            if i != r: q = rows[i][c]; rows[i] = [a - q * b for a, b in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    B = []
    for c in idx:
        if c in piv: continue
        z = [F(0)] * N; z[c] = F(1)
        for i, p in enumerate(piv): z[p] = -rows[i][c]
        B.append(z)
    return B

def frame(c):
    """rational orthogonal matrix (list of rows) whose first row is the unit vector c"""
    m = len(c); v = [-a for a in c]; v[0] += 1; q = sum(a * a for a in v)
    E = [[F(int(i == j)) for j in range(m)] for i in range(m)]
    return E if q == 0 else [[E[i][j] - 2 * v[i] * v[j] / q for j in range(m)] for i in range(m)]

def polytope_vertices(U):
    out = []
    for I in itertools.combinations(range(N), 3):
        x = cc.solve([[U[i][j] for i in I] for j in range(3)], [[F(1)] * 3])
        if x and all(sum(a * b for a, b in zip(u, x[0])) <= 1 for u in U): out.append(x[0])
    return out

class Block: pass

def block(U, c):
    B = Block(); B.m = c.m
    B.A = [[F(c.rows[0].get(i, 0)) for i in range(N)], [F(c.h.get(i, 0)) for i in range(N)]]
    B.phiQ = [[l * (1 - sum(a * b for a, b in zip(u, w))) for l, u in zip(c.lam, U)] for w in polytope_vertices(U)]
    top = F(2)
    while top <= max(map(max, B.phiQ)): top *= 2
    B.top = top; B.V = box_vertices(B.A, [F(0), F(1)], top)
    if c.m == 1: idx = list(range(N)); B.p0 = list(B.V[0])
    else:                                      # product type: the cone E lives on the coordinates outside M_+
        B.Mp = c.Mp; idx = [i for i in range(N) if i not in c.Mp]; B.p0 = [F(0)] * N
        B.A[1] = [F(int(i in c.Mp)) for i in range(N)]; assert all(B.A[0][i] == 0 for i in c.Mp)
    R = [v for v in box_vertices(B.A, [F(0), F(0)], F(1))]
    z0 = [sum(v[i] for v in R) for i in range(N)]
    B.z0 = z0; assert all(z0[i] > 0 for i in idx)
    nb = null_basis(B.A if c.m == 1 else B.A[:1], idx)
    j = next(j for j in range(len(nb)) if cc_rank(nb[:j] + nb[j + 1:] + [z0]) == len(nb))
    B.K = [z0] + nb[:j] + nb[j + 1:]; assert len(B.K) == (d if c.m == 1 else d - 1)
    # coordinates (coefficients in K) of every vertex
    B.co = [coef(B, v) for v in B.V]
    return B

def cc_rank(M):
    M = [list(r) for r in M]; r = 0
    for c in range(N):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            q = M[i][c] / M[r][c]; M[i] = [a - q * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def coef(B, v):
    w = [a - b for a, b in zip(v, B.p0)]
    if B.m > 1:
        for i in B.Mp: w[i] = F(0)
    if not hasattr(B, 'inv'):
        for J in itertools.combinations(range(N), len(B.K)):
            M = [[b[i] for i in J] for b in B.K]
            if cc.det(M) != 0: break
        E = [[F(int(i == j)) for j in range(len(J))] for i in range(len(J))]
        B.J, B.inv = J, cc.solve(M, E)          # inv[a] = coefficients giving unit vector a
    return [sum(w[i] * B.inv[a][q] for a, i in enumerate(B.J)) for q in range(len(B.K))]

def place(B, c):
    """c : unit vector of E_0 = Q^5; R^6 = V_2 + E_0 with V_2 the first coordinate"""
    B.c = ([F(0)] + c); B.G = frame(B.c) if B.m == 1 else [[F(0)] + r for r in frame(c)]
    assert B.G[0] == B.c

def point(B, z, a):
    q = len(B.K); y = [-B.mu * a[0]] + a[1:]
    x = [B.c[j] + B.nu * sum(y[i] * B.G[i][j] for i in range(q)) for j in range(d)]
    if B.m > 1: x[0] += 2 * z[B.Mp[0]] - 1
    return x

def functionals(B):
    """z_i as affine functions of x : list of (constant, vector)"""
    out = []
    for i in range(N):
        if B.m > 1 and i in B.Mp:
            s = 1 if i == B.Mp[0] else -1; out.append((F(1, 2), [F(s, 2)] + [F(0)] * (d - 1))); continue
        g = [F(0)] * d
        for q, b in enumerate(B.K):
            f = b[i] / B.nu * (-1 / B.mu if q == 0 else 1)
            if f: g = [a + f * h for a, h in zip(g, B.G[q])]
        out.append((B.p0[i] - sum(a * b for a, b in zip(g, B.c)), g))
    return out

if __name__ == '__main__':
    n1, n2, seed = map(int, sys.argv[1:4]); rng = random.Random(seed); bl = []; need = {1: n1, 2: n2}; seen = set()
    while need[1] or need[2]:
        U = cc.gen_special(n, k, rng) if need[2] else cc.gen(n, N, rng)
        c = cc.make(U, n, k, 0, {})
        if not need[c.m] or max(c.lam) > 100: continue
        key = (c.m, str(sorted(c.rows[0].items())), str(sorted(c.h.items())))
        if key in seen: continue
        B = block(U, c)
        if B.top > 5000: continue
        seen.add(key); need[c.m] -= 1; bl.append(B)
    for j, B in enumerate(bl):                 # distinct rational points of the unit sphere of E_0
        p = [F(rng.randint(-3, 3), 2) for _ in range(4)]; p[0] += F(j, 7); place(B, cc.sphere(p))
        B.mu = B.nu = F(1)
    assert len({tuple(B.c) for B in bl}) == len(bl)
    rounds = 0
    while True:
        rounds += 1; X = [[point(B, z, a) for z, a in zip(B.V, B.co)] for B in bl]; bad = set()
        for s, B in enumerate(bl):
            f = functionals(B)
            for z, x in zip(B.V[:5], X[s][:5]):   # the inverse formula is right
                assert [c0 + sum(a * b for a, b in zip(g, x)) for c0, g in f] == list(z)
            for t in range(len(bl)):
                if any(c0 + sum(a * b for a, b in zip(g, x)) < 0 for x in X[t] for c0, g in f):
                    assert s != t; bad.add((s, t))
        if not bad: break
        for s, t in bad: bl[t].nu = min(bl[t].nu, F(1, 4 ** rounds)); bl[s].mu = min(bl[s].mu, F(1, 2 ** rounds)); bl[s].nu = min(bl[s].nu, F(1, 4 ** rounds))
        assert rounds < 60
    for B in bl:
        for z in B.phiQ:
            assert all(0 <= a < B.top for a in z) and sum(a * b for a, b in zip(B.A[0], z)) == 0 and sum(a * b for a, b in zip(B.A[1], z)) == 1
    print('d=%d: %d blocks (%d with cone, %d of product type), %d block vertices, all containments exact, rounds %d'
          % (d, len(bl), n1, n2, sum(map(len, X)), rounds))
