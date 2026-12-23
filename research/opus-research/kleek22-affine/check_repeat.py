#!/usr/bin/env python3
"""Exact test of Section 5, case s >= 1, for tuples with REPEATED points (used for the "at most r+1 facets" form).
usage: check_repeat.py n k s count seed      N = k(n+1)+s, 1 <= s <= n
Rational arithmetic; t = 10^-60 imitates an infinitesimal.  A sample test, not part of the proof."""
import sys, random
from fractions import Fraction as Q
t = Q(1, 10**60); BIG = 10**15
def solve(cols, v):                       # x with sum x_i cols_i = v (square); None if singular
    m = len(v); A = [[cols[j][i] for j in range(m)]+[v[i]] for i in range(m)]
    for c in range(m):
        p = next((r for r in range(c, m) if A[r][c] != 0), None)
        if p is None: return None
        A[c], A[p] = A[p], A[c]; A[c] = [a/A[c][c] for a in A[c]]
        for r in range(m):
            if r != c and A[r][c] != 0: A[r] = [a-A[r][c]*b for a, b in zip(A[r], A[c])]
    return [A[i][m] for i in range(m)]
def relation(V):                          # nontrivial linear relation among the vectors V
    m = len(V); A = [[v[i] for v in V] for i in range(len(V[0]))]; piv = []; r = 0
    for c in range(m):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; A[r] = [a/A[r][c] for a in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0: A[i] = [a-A[i][c]*b for a, b in zip(A[i], A[r])]
        piv.append(c); r += 1
        if r == len(A): break
    f = next(c for c in range(m) if c not in piv); x = [Q(0)]*m; x[f] = Q(1)
    for i, c in enumerate(piv): x[c] = -A[i][f]
    return x
def rank(V):
    A = [list(v) for v in V]; r = 0
    for c in range(len(A[0])):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        for i in range(r+1, len(A)):
            if A[i][c] != 0: q = A[i][c]/A[r][c]; A[i] = [a-q*b for a, b in zip(A[i], A[r])]
        r += 1
    return r
sg = lambda x: (x > 0)-(x < 0)
def run(n, k, s, rng):
    N = k*(n+1)+s; m = rng.randint(n+1, N-1)            # m base points, the rest repeats (exact or at distance ~ t)
    while True:
        S = [[Q(rng.randint(-9, 9), 9) for _ in range(n)] for _ in range(m)]; H = [[Q(1)]+u for u in S]
        if rank(H) == n+1: break
    U = [list(u) for u in S]; exact = 0
    while len(U) < N:
        i = rng.randrange(m); z = rng.random() < .7; exact += z
        U.append([a+(0 if z else t*rng.randint(-3, 3)) for a in S[i]]); S.append(S[i])
    o = list(range(N)); rng.shuffle(o); U = [U[i] for i in o]; S = [S[i] for i in o]
    H = [[Q(1)]+u for u in U]; HS = [[Q(1)]+u for u in S]; e = [Q(1)]+[Q(0)]*n
    B = []
    for i in range(N):
        if rank([HS[j] for j in B+[i]]) == len(B)+1: B.append(i)
    R = list(range(N)); bl = []
    for _ in range(k-1):
        X = [i for i in R if i not in B][:n+2]; assert len(X) == n+2
        x = relation([H[i] for i in X]); w = max(range(n+2), key=lambda i: abs(x[i]))
        T = [i for i in range(n+2) if i != w]; bl.append(([X[i] for i in T], X[w], [-x[i]/x[w] for i in T])); R = [i for i in R if i not in bl[-1][0]]
    P = [i for i in R if i not in B]; assert len(P) == s
    v = P[0]; al = solve([H[b] for b in B], [a+b for a, b in zip(e, H[v])])
    lam = {i: Q(1) for i in P}; h = {v: -1}
    for b, a in zip(B, al): h[b] = sg(a); lam[b] = abs(a) if a else Q(1)
    rho = []; zm = {v: 1}
    for T, w, be in reversed(bl):
        r = {y: -sg(a) for y, a in zip(T, be)}; r[w] = 1; rho.append(r)
        for y, a in zip(T, be): lam[y] = abs(a)*lam[w] if a else Q(1)
        zm[next(y for y, a in zip(T, be) if a > 0)] = zm.get(w, 0)
    ev = lambda r: [sum(q*lam[i]*H[i][c] for i, q in r.items()) for c in range(n+1)]
    assert len(lam) == N and all(0 < l < BIG for l in lam.values())
    assert all(ev(r) == [0]*(n+1) for r in rho) and ev(h) == e
    assert rank([[Q(r.get(i, 0)) for i in range(N)] for r in rho+[h]]) == k
    assert all(sum(q*zm.get(i, 0) for i, q in r.items()) == 0 for r in rho) and sum(q*zm.get(i, 0) for i, q in h.items()) == -1
    z0 = [lam[i]+zm.get(i, 0) for i in range(N)]          # strictly positive, rho.z0 = 0, h.z0 = 0 : type I
    assert min(z0) > 0 and all(sum(q*z0[i] for i, q in r.items()) == 0 for r in rho+[h])
    return exact
n, k, s, count, seed = map(int, sys.argv[1:6]); assert 1 <= s <= n
rng = random.Random(seed); ex = sum(run(n, k, s, rng) for _ in range(count))
print(f"n={n} N={k*(n+1)+s}: {count} tuples, {ex} exact repetitions, every one covered by a rational type I chart  OK")
