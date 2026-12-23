#!/usr/bin/env python3
"""Lemma 3 + cases 1-4 (without Lemma 4 and Section 6), s = 0, exact over Q with t = 10^-60 imitating an infinitesimal.
usage: check_pivot.py n k count seed
Points on the unit sphere (convex position), clusters at scales 1, t, t^2, circuits through 0, coincident standard parts."""
import sys, random, itertools, math
from collections import Counter
from flint import fmpq, fmpq_mat
Q = fmpq; t = Q(1, 10**60); FIN = Q(10**15)      # "finite" < 10^15 ; checked below that nothing lies between 10^15 and 10^30
def mat(R): return fmpq_mat(len(R), len(R[0]), [Q(a) for r in R for a in r])
def T(R): return [list(c) for c in zip(*R)]
def sph(x):
    s = sum((a*a for a in x), Q(0)); return [2*a/(1+s) for a in x]+[(s-1)/(1+s)]
def hat(u): return [Q(1)]+u
def coords(basis, v): return [r[0] for r in fmpq_mat.tolist(mat(T(basis)).solve(mat([[a] for a in v])))]
def finite(x):
    x = abs(x); assert not (FIN <= x < FIN*FIN), "scale gap violated"; return x < FIN
def config(n, k, rng):
    N = k*(n+1); U, S = [], []
    q = max(1, round(6*math.sqrt(max(n-1, 1)/3)))
    P0 = lambda: [Q(rng.randint(-6, 6), q) for _ in range(n-1)]
    anti = lambda u: [-a for a in u]
    base = [P0() for _ in range(rng.randint(n+1, N))]
    pts = []
    for i in range(N):
        x = base[i] if i < len(base) else rng.choice(base)
        e = rng.choice([1, 1, 2]) if (i >= len(base) or rng.random() < .3) else None
        y = [a+(t**e*rng.randint(-5, 5) if e else 0) for a in x]
        pts.append((sph(y), sph(x)))
    # small circuits (possibly only infinitesimally close to passing through 0)
    for _ in range(rng.randint(0, 2)):
        i, j = rng.sample(range(N), 2); pts[j] = (anti(pts[i][0]), anti(pts[i][1]))
        if rng.random() < .4:
            r = sph([Q(rng.randint(-5, 5))*t for _ in range(n-1)])
    U = [p[0] for p in pts]; S = [p[1] for p in pts]
    if len({tuple((a.p, a.q) for a in u) for u in U}) < N: return None
    return U, S
def interior0(S, n):             # 0 in int conv of the standard parts (LP in floats is only a filter)
    import numpy as np
    from scipy.optimize import linprog
    A = np.array([[int(a.p)/int(a.q) for a in hat(s)] for s in S]).T
    r = linprog([0]*len(S)+[-1], A_eq=np.c_[A, A.sum(1)], b_eq=[1]+[0]*n, bounds=[(0, None)]*(len(S)+1), method='highs')
    return r.status == 0 and -r.fun > 1e-7
def run(n, k, rng, cnt):
    c = config(n, k, rng)
    if c is None or not interior0(c[1], n) or mat([hat(s) for s in c[1]]).rank() < n+1: cnt['skip'] += 1; return False
    U, S = c; N = len(U); H = [hat(u) for u in U]; HS = [hat(s) for s in S]; e = [Q(1)]+[Q(0)]*n
    R = list(range(N)); rng.shuffle(R); G = []
    for i in R:
        if mat([HS[j] for j in G+[i]]).rank() == len(G)+1: G.append(i)
    blocks = []
    while len(R) > 2*(n+1):      # removal step; here G is just a bar-basis (no Steinitz)
        X = [i for i in R if i not in G][:n+2]
        E, r = mat(T([H[i] for i in X])).rref(); piv = [next(j for j in range(n+2) if E[i, j] != 0) for i in range(r)]
        f = next(j for j in range(n+2) if j not in piv); rel = [Q(0)]*(n+2); rel[f] = Q(1)
        for i, p in enumerate(piv): rel[p] = -E[i, f]
        w = max(range(n+2), key=lambda i: abs(rel[i])); Y = [i for i in range(n+2) if i != w]
        blocks.append(([X[i] for i in Y], X[w], [-rel[i]/rel[w] for i in Y])); R = [i for i in R if i not in [X[a] for a in Y]]
    best = None; dep = None
    for C in itertools.combinations(R, n+1):
        B = [i for i in R if i not in C]
        if mat([HS[i] for i in B]).det() == 0: continue
        dd = abs(mat([H[i] for i in C]).det())
        if dd == 0: dep = (B, list(C)); break
        if best is None or dd > best[0]: best = (dd, B, list(C))
    if dep: cnt['dependent block: type I'] += 1; return True
    _, B, C = best; al = coords([H[b] for b in B], e); fins = []
    for x in B:
        be = coords([H[y] for y in C], H[x])
        if all([finite(a) for a in be]): fins.append((x, be))
    assert fins, "LEMMA 3 FAILS: no finite pivot"
    cnt[f'finite pivots {len(fins)}'] += 1
    worst = 0
    for x, be in fins:           # EVERY finite pivot must give type I or II_m, 2 <= m <= n
        bl = blocks+[(C, x, be)]; lam = {b: abs(al[B.index(b)]) if al[B.index(b)] != 0 else Q(1) for b in B}; h = {}; rho = []
        j3 = next((j for j, (Y, w, bb) in enumerate(bl) if w in B and al[B.index(w)] > 0), None)
        if min(al) < 0: typ = 1; b = B[al.index(min(al))]; h = {c: (a > 0)-(a < 0) for c, a in zip(B, al)}; z = {b: Q(1)}; start = len(bl)
        elif j3 is not None:
            typ = 1; Y, b, bb = bl[j3]; y0 = bb.index(max(bb)); y1 = bb.index(min(bb)); assert bb[y1] < 0
            ka = coords([H[c] for c in B], H[Y[y0]]); D = Q(1); assert all(finite(a) for a in ka)
            while abs(D*bb[y0]*ka[B.index(b)]) > Q(1, 2): D /= 2
            ab = al[B.index(b)]/(1-D*bb[y0]*ka[B.index(b)])
            a2 = [ab if c == b else al[i]+D*bb[y0]*ab*ka[i] for i, c in enumerate(B)]
            h = {c: (a > 0)-(a < 0) for c, a in zip(B, a2)}; lam = {c: abs(a) if a != 0 else Q(1) for c, a in zip(B, a2)}
            h[Y[y0]] = -D; z = {Y[y0]: Q(1), Y[y1]: Q(1)}; start = j3
        else:
            m = sum(a > 0 for a in al); assert al[B.index(x)] == 0 and 2 <= m <= n; typ = m; h = {c: int(a > 0) for c, a in zip(B, al)}
        for Y, w, bb in reversed(bl):
            r = {y: -((a > 0)-(a < 0)) for y, a in zip(Y, bb)}; r[w] = 1; rho.insert(0, r)
            for y, a in zip(Y, bb): lam[y] = abs(a)*lam[w] if a != 0 else Q(1)
        assert all(0 < l and finite(l) for l in lam.values()) and len(lam) == N
        S1 = lambda r: [sum((Q(a)*lam[i]*H[i][c] for i, a in r.items()), Q(0)) for c in range(n+1)]
        assert all(S1(r) == [0]*(n+1) for r in rho) and S1(h) == e
        if typ == 1:             # z^- : nonnegative, rho z = 0, h z < 0
            for j in reversed(range(start)):
                Y, w, bb = bl[j]; z[Y[next(i for i, a in enumerate(bb) if a > 0)]] = z.get(w, Q(0))
            assert all(sum((Q(a)*z.get(i, 0) for i, a in r.items()), Q(0)) == 0 for r in rho) and sum((Q(a)*z.get(i, 0) for i, a in h.items()), Q(0)) < 0
        else: assert all(r.get(b, 0) == 0 for r in rho for b, a in zip(B, al) if a > 0)
        cnt['type I' if typ == 1 else f'type II_{typ}'] += 1
    return True
n, k, count, seed = map(int, sys.argv[1:5]); rng = random.Random(seed); cnt = Counter(); done = 0
while done < count: done += run(n, k, rng, cnt)
print(f"n={n} k={k}: {done} configurations, 0 failures;", dict(sorted(cnt.items())))
