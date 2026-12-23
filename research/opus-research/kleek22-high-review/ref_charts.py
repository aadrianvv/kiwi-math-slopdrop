#!/usr/bin/env python3
"""Referee's own exact test of Sections 4-6 of kleek22-high/PROOF.md for k = 2, s = 0 (N = 2n+2).
Written from the text, no code shared with the author's scripts. Needs python-flint.
Rationals with t = 10^-T imitate the non-archimedean field; only 'finite / infinitesimal' uses a threshold.
Checked for every configuration:
  Lemma 3  no directed cycle of Gamma through infinite B-vertices only, a finite vertex exists;
  Lemma 4  for every infinite z (when the finite vertex is unique), EVERY shortest path and EVERY i -> z: |M| = n,
           some w in {x, y_l} gives a bar-basis M+w and a finite relation;
  Sec. 6   the final chart: identities (1), weights > 0 and finite, z0 for type I, 2 <= m <= n-1 for type II.
usage: ref_charts.py n count seed mode      mode: gen | bad (aims at support n, i.e. Section 6)
"""
import sys, random, itertools, collections
from flint import fmpq, fmpq_mat
T = 40; BIG = fmpq(10)**(T//2); t = fmpq(1, 10**T)
fin = lambda x: abs(x) < BIG
zero = lambda x: abs(x)*BIG < 1
sg = lambda x: (x > 0)-(x < 0)
def coords(V, W):
    """rows c with W[i] = sum_j c[i][j] V[j]"""
    return (fmpq_mat(W)*fmpq_mat(V).inv()).tolist()
def det(V): return fmpq_mat(V).det()
def relation(V):
    A = fmpq_mat(V).transpose(); E, r = A.rref(); E = E.tolist(); m = len(V); piv = []
    for i in range(r): piv.append(next(j for j in range(m) if E[i][j] != 0))
    f = next(j for j in range(m) if j not in piv); c = [fmpq(0)]*m; c[f] = fmpq(1)
    for i, p in enumerate(piv): c[p] = -E[i][f]
    M = max(abs(a) for a in c); return [a/M for a in c]

def chart(H, n, B, C, piv, be):
    """Section 4, s = 0, one block C, pivot piv (or None), coefficients be (dict). Returns (kind, m, max weight)."""
    e = [fmpq(1)]+[fmpq(0)]*n; N = len(H); al = dict(zip(B, coords([H[b] for b in B], [e])[0]))
    lam = {}; h = {i: fmpq(0) for i in range(N)}; zm = {i: fmpq(0) for i in range(N)}; kind = None
    pos = [y for y in C if be[y] > 0]; neg = [y for y in C if be[y] < 0]
    if min(al.values()) < 0:
        b = min(B, key=lambda q: al[q]); kind = 'I neg'; zm[b] = fmpq(1)
        if b == piv: zm[pos[0]] = fmpq(1)
    elif piv is None:
        y0, y1 = pos[0], neg[0]; kind = 'I dep'
        a = coords([H[b] for b in B], [[p+be[y0]*q for p, q in zip(e, H[y0])]])[0]; al = dict(zip(B, a))
        h[y0] = fmpq(-1); zm[y0] = zm[y1] = fmpq(1)
    elif al[piv] > 0:
        kind = 'I pos'; y0 = max(C, key=lambda y: be[y]); y1 = neg[0]; assert be[y0]*(n+1) >= 1
        ka = dict(zip(B, coords([H[b] for b in B], [H[y0]])[0])); D = fmpq(1)
        while abs(D*be[y0]*ka[piv]) > fmpq(1, 2): D /= 2
        ap = al[piv]/(1-D*be[y0]*ka[piv]); al = {c: ap if c == piv else al[c]+D*be[y0]*ap*ka[c] for c in B}
        h[y0] = -D; zm[y0] = zm[y1] = fmpq(1)
    else: kind = 'II'
    for b in B: h[b] = fmpq(sg(al[b])); lam[b] = abs(al[b]) if al[b] != 0 else fmpq(1)
    f = lam[piv] if piv is not None else fmpq(1); rho = [fmpq(0)]*N
    for y in C: rho[y] = fmpq(-sg(be[y])); lam[y] = f*abs(be[y]) if be[y] != 0 else fmpq(1)
    if piv is not None: rho[piv] = fmpq(1)
    # exact verification of the chart
    assert all(lam[i] > 0 and fin(lam[i]) for i in range(N)), 'weights'
    for j in range(n+1):
        assert sum(rho[i]*lam[i]*H[i][j] for i in range(N)) == 0
        assert sum(h[i]*lam[i]*H[i][j] for i in range(N)) == e[j]
    if kind != 'II':
        hz = sum(h[i]*zm[i] for i in range(N)); assert hz < 0
        z0 = [-hz*lam[i]+zm[i] for i in range(N)]; assert min(z0) > 0
        assert sum(a*b for a, b in zip(rho, z0)) == 0 and sum(h[i]*z0[i] for i in range(N)) == 0
        m = 1
    else:
        Mp = [i for i in range(N) if h[i] != 0]; m = len(Mp); assert all(h[i] == 1 and rho[i] == 0 for i in Mp) and m >= 2
    return kind, m, float(max(lam.values())), rho, [h[i] for i in range(N)], [lam[i] for i in range(N)]

def run(U, n, st):
    H = [[fmpq(1)]+list(u) for u in U]; W = range(2*n+2); best = None
    for B in itertools.combinations(W, n+1):
        if zero(det([H[i] for i in B])): continue
        C = [i for i in W if i not in B]; d = abs(det([H[i] for i in C]))
        if d == 0:
            st['dependent C'] += 1; return chart(H, n, list(B), C, None, dict(zip(C, relation([H[i] for i in C]))))
        if best is None or d > best[0]: best = (d, list(B), C)
    _, B, C = best
    be = {x: dict(zip(C, r)) for x, r in zip(B, coords([H[y] for y in C], [H[x] for x in B]))}
    ka = {y: dict(zip(B, r)) for y, r in zip(C, coords([H[x] for x in B], [H[y] for y in C]))}
    nm = {x: max(abs(v) for v in be[x].values()) for x in B}; F = [x for x in B if fin(nm[x])]; Inf = [x for x in B if x not in F]
    ax = {x: [y for y in C if not zero(be[x][y]/nm[x])] for x in B}; ay = {y: [x for x in B if not zero(ka[y][x])] for y in C}
    # Lemma 3: strip sinks among infinite vertices; everything must disappear
    S = set(Inf)
    while True:
        s2 = {x for x in S if any(q in S for y in ax[x] for q in ay[y])}
        if s2 == S: break
        S = s2
    assert not S and F, 'Lemma 3 fails'
    st['infinite rows %d' % len(Inf)] += 1
    e = [fmpq(1)]+[fmpq(0)]*n; al = dict(zip(B, coords([H[b] for b in B], [e])[0])); systems = []
    if len(F) == 1:
        x = F[0]; dist = {x: 0}; q = [x]
        for v in q:
            for z in B:
                if z not in dist and any(v in ay[y] for y in ax[z]): dist[z] = dist[v]+1; q.append(z)
        def paths(z):
            if z == x: yield [], []; return
            for y in ax[z]:
                for v in ay[y]:
                    if dist[v] == dist[z]-1:
                        for a, b in paths(v): yield [z]+a, [y]+b
        for z in Inf:
            for xs, ys in itertools.islice(paths(z), 40):
                for i in C:
                    if z not in ay[i]: continue
                    J = xs+[x]; M = [b for b in B if b not in J]+[i]+ys[:-1]; assert len(set(M)) == n and i not in ys
                    X = [w for w in W if w not in M]; r = relation([H[w] for w in X]); ok = 0
                    for w in (x, ys[-1]):
                        c = r[X.index(w)]
                        if zero(c): continue
                        assert not zero(det([H[q] for q in M+[w]])), 'Lemma 4 bar-basis'
                        ok = 1; systems.append((M+[w], [v for v in X if v != w], w, {v: -a/c for v, a in zip(X, r) if v != w}, i, z, len(ys)))
                    assert ok, 'Lemma 4 fails'
                    st['Lemma 4, l=%d' % len(ys)] += 1
    out = []
    for x in F: out.append(chart(H, n, B, C, x, be[x]))
    good = [c for c in out if c[1] <= n-1]
    if good: return good[0]
    st['Section 6 used'] += 1; assert len(F) == 1
    for B2, C2, w, g, *_ in systems:
        c = chart(H, n, B2, C2, w, g)
        if c[1] <= n-1: return c
    raise AssertionError('Section 6 fails')

def ster(p, ax, s):
    q = sum(a*a for a in p); u = [2*a/(q+1) for a in p]; u.insert(ax, s*(q-1)/(q+1)); return u
def interior(U, n):
    import numpy as np
    from scipy.optimize import linprog
    P = np.array([[float(x) for x in p] for p in U]); N = len(U)
    if np.linalg.matrix_rank(P, tol=1e-6) < n: return False
    r = linprog([0]*N+[-1], A_eq=np.hstack([np.vstack([P.T, np.ones(N)]), np.zeros((n+1, 1))]), b_eq=[0]*n+[1],
                A_ub=np.hstack([-np.eye(N), np.ones((N, 1))]), b_ub=np.zeros(N), bounds=[(0, None)]*(N+1))
    return r.status == 0 and r.x[-1] > 1e-5
def rq(rng, a=4, b=3): return fmpq(rng.randint(-a, a), rng.randint(1, b))
def gen(n, rng, mode):
    """points of the rational unit sphere S^{n-1}; clusters at scales t, t^2, t^3 and exact subspheres x_j = 0"""
    N = 2*n+2
    while True:
        ax = 0; U = []
        if mode == 'bad':      # n exact points on the subsphere {x_{n-1}=0} with 0 inside their simplex
            for _ in range(n): U.append(([rq(rng) for _ in range(n-2)]+[fmpq(0)], rng.choice([1, -1])))
            pool = [([rq(rng)*rng.choice([0, 1, 1]) for _ in range(n-1)], rng.choice([1, -1])) for _ in range(rng.randint(2, 4))]+U[:rng.randint(0, 2)]
        else: pool = [([rq(rng)*rng.choice([0, 1, 1, 1]) for _ in range(n-1)], rng.choice([1, -1])) for _ in range(rng.randint(n+1, 2*n))]; U = list(pool)
        while len(U) < N:
            p, s = rng.choice(pool); keep = rng.random() < .5; lev = rng.randint(1, 3)
            U.append(([a if keep and (a == 0 or rng.random() < .4) else a+rng.randint(-3, 3)*t**rng.choice([lev, lev, rng.randint(1, 3)]) for a in p], s))
        U = [ster(p, ax, s) for p, s in U[:N]]
        if len({tuple(map(str, u)) for u in U}) == N and interior(U, n): return U
if __name__ == '__main__':
    n, cnt, seed, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    rng = random.Random(seed); st = collections.Counter(); res = collections.Counter(); mw = 0
    for _ in range(cnt):
        c = run(gen(n, rng, mode), n, st); assert c[1] <= max(1, n-1); res[c[0]+('' if c[1] == 1 else ' m=%d' % c[1])] += 1; mw = max(mw, c[2])
    print('n=%d N=%d %s: %d configurations, 0 failures; %s; max weight %.3g; %s' % (n, 2*n+2, mode, cnt, dict(sorted(res.items())), mw, dict(sorted(st.items()))), flush=True)
