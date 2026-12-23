#!/usr/bin/env python3
"""Referee's own exact test of Section 7: ONE d-polytope P (d = 2n, N = 2n+2) having a whole list of n-polytopes as proper sections.
Charts come from ref_charts.chart (all partitions tried, smallest weights kept).  The gluing uses other coordinates than the
author's script: apexes c_s on a paraboloid of E_0, inward direction = axis, no orthonormal frames; and all the product types
m = 2..n-1 can occur together.  Checked exactly (rationals):
  (1) every vertex of every block satisfies z_i >= 0 of every chart  (so P lies in every chart polyhedron);
  (2) phi(vertices of Q) lies in the block, equations hold, phi(0) has 0 < z_i < top (proper section);
  (3) z_i(Phi(w)) = lambda_i (1 - u_i.w), so Phi^{-1}(P) = Q; (4) Q has exactly N facets (vertex enumeration).
usage: ref_glue.py list          the list of 3-polytopes with 8 facets below, all in one polytope of dimension 6
       ref_glue.py types n seed  random real U: two charts of each type I, II_2, .., II_{n-1}, all in one polytope of dimension 2n"""
import sys, random, itertools
from flint import fmpq, fmpq_mat
import ref_charts as rc
q = fmpq
def verts(U, n):
    out = {}
    for I in itertools.combinations(range(len(U)), n):
        A = fmpq_mat([U[i] for i in I])
        if A.det() == 0: continue
        w = [r[0] for r in (A.inv()*fmpq_mat([[q(1)]]*n)).tolist()]
        s = [1-sum(a*b for a, b in zip(u, w)) for u in U]
        if min(s) >= 0: out[tuple(map(str, w))] = (w, [i for i, a in enumerate(s) if a == 0])
    return list(out.values())
def facets(U, n):
    V = verts(U, n); c = 0
    for i in range(len(U)):
        F = [w for w, a in V if i in a]
        if len(F) >= n and fmpq_mat([[a-b for a, b in zip(w, F[0])] for w in F]).rank() == n-1: c += 1
    return c
def bestchart(U, n):
    H = [[q(1)]+list(u) for u in U]; W = range(2*n+2); best = None
    for B in itertools.combinations(W, n+1):
        if H and rc.det([H[i] for i in B]) == 0: continue
        C = [i for i in W if i not in B]; opts = []
        if rc.det([H[i] for i in C]) == 0: opts = [(None, dict(zip(C, rc.relation([H[i] for i in C]))))]
        else: opts = [(x, dict(zip(C, r))) for x, r in zip(B, rc.coords([H[y] for y in C], [H[x] for x in B]))]
        for x, be in opts:
            try: c = rc.chart(H, n, list(B), C, x, be)
            except AssertionError as e:
                if str(e) == 'weights': continue
                raise
            if c[1] <= n-1 and (best is None or c[2] < best[2]): best = c
    return best
class Bl: pass
def block(U, n, c):
    b = Bl(); N = 2*n+2; b.kind, b.m, b.w, rho, h, lam = c; b.Mp = [i for i in range(N) if h[i] != 0] if b.m > 1 else []
    b.lam, b.U = lam, U; b.phi = [[l*(1-sum(x*y for x, y in zip(u, w))) for l, u in zip(lam, U)] for w, _ in verts(U, n)]
    top = 2
    while top <= max(map(max, b.phi)) or top <= max(lam): top *= 2
    b.top = top; V = set()
    for I in itertools.combinations(range(N), 2):
        D = rho[I[0]]*h[I[1]]-rho[I[1]]*h[I[0]]
        if D == 0: continue
        rest = [i for i in range(N) if i not in I and (rho[i] != 0 or h[i] != 0)]; free = [i for i in range(N) if i not in I and i not in rest]
        for v in itertools.product((0, top), repeat=len(rest)):
            r0 = -sum(rho[i]*a for i, a in zip(rest, v)); r1 = 1-sum(h[i]*a for i, a in zip(rest, v))
            x = (r0*h[I[1]]-rho[I[1]]*r1)/D; y = (rho[I[0]]*r1-r0*h[I[0]])/D
            if 0 <= x <= top and 0 <= y <= top:
                for f in itertools.product((0, top), repeat=len(free)):
                    z = [q(0)]*N; z[I[0]], z[I[1]] = x, y
                    for i, a in zip(rest+free, v+f): z[i] = q(a)
                    V.add(tuple((int(a.p), int(a.q)) for a in z))
    b.V = [[q(*a) for a in z] for z in V]
    idx = [i for i in range(N) if i not in b.Mp]; A = [[rho[i] for i in idx]]+([[h[i] for i in idx]] if b.m == 1 else [])
    if b.m == 1:       # strictly positive recession vector: sum of vertices of {rho z = h z = 0, 0 <= z <= 1}
        z0 = [q(0)]*N
        for i in range(N): z0[i] = q(0)
        for z in cone_vertices(rho, h, N): z0 = [a+b_ for a, b_ in zip(z0, z)]
    else: z0 = [lam[i] if i in idx else q(0) for i in range(N)]
    assert all(z0[i] > 0 for i in idx); E, r = fmpq_mat(A).rref(); E = E.tolist()
    piv = [next(j for j in range(len(idx)) if E[i][j] != 0) for i in range(r)]; K = []
    for f in range(len(idx)):
        if f in piv: continue
        v = [q(0)]*N; v[idx[f]] = q(1)
        for i, p in enumerate(piv): v[idx[p]] = -E[i][f]
        K.append(v)
    j = next(j for j in range(len(K)) if fmpq_mat([z0]+K[:j]+K[j+1:]).rank() == len(K)); K = [z0]+K[:j]+K[j+1:]
    assert len(K) == 2*n-(b.m-1); b.K = K; b.p0 = b.V[0] if b.m == 1 else [q(0)]*N
    Km = fmpq_mat(K); b.inv = Km.transpose()*(Km*Km.transpose()).inv(); b.idx = idx; return b
def cone_vertices(rho, h, N):
    for I in itertools.combinations(range(N), 2):
        D = rho[I[0]]*h[I[1]]-rho[I[1]]*h[I[0]]
        if D == 0: continue
        rest = [i for i in range(N) if i not in I]
        for v in itertools.product((0, 1), repeat=N-2):
            r0 = -sum(rho[i] for i, a in zip(rest, v) if a); r1 = -sum(h[i] for i, a in zip(rest, v) if a)
            x = (r0*h[I[1]]-rho[I[1]]*r1)/D; y = (rho[I[0]]*r1-r0*h[I[0]])/D
            if 0 <= x <= 1 and 0 <= y <= 1:
                z = [q(0)]*N; z[I[0]], z[I[1]] = q(x), q(y)
                for i, a in zip(rest, v): z[i] = q(a)
                yield z
def setup(bl, n, types, rng):
    d = 2*n; off = {}; p = 0
    for m in types: off[m] = p; p += m-1
    assert d-p >= 2; e0 = p; seen = set(); rad = 1
    for b in bl:                                    # apex on the paraboloid of E_0 = last d-p coordinates
        while True:
            pp = [q(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(d-p-1)]
            if tuple(map(str, pp)) not in seed_guard(seen): break
        seen.add(tuple(map(str, pp))); b.pp = pp; b.c = [q(0)]*e0+pp+[sum(a*a for a in pp)]
        o = off.get(b.m, None); mine = list(range(o, o+b.m-1)) if o is not None else []; b.mine = mine
        T = [[q(0)]*(d-1)+[q(1)]]                   # inward axis, then the other V's, then the tangent vectors
        for j in range(e0):
            if j not in mine: T.append([q(int(i == j)) for i in range(d)])
        for j in range(d-p-1): T.append([q(int(i == e0+j)) for i in range(d-1)]+[2*pp[j]])
        b.T = T; assert len(T) == len(b.K); S = []
        for j in range(b.m-1): S.append([q(int(i == mine[j])) for i in range(d)])
        b.S = S; b.TS = fmpq_mat(T+S); b.TSi = b.TS.inv(); b.e = 0
    return d, off, e0
def seed_guard(s): return s
def points(b, Z, d):
    N = len(b.lam); D = fmpq_mat([[(a-p if i in b.idx else q(0)) for i, (a, p) in enumerate(zip(z, b.p0))] for z in Z])
    y = (D*b.inv).tolist(); eps = q(1, 4**b.e)
    rows = [[r[0]*eps*eps]+[a*eps for a in r[1:]]+[z[b.Mp[j]]-z[b.Mp[-1]] for j in range(b.m-1)] for r, z in zip(y, Z)]
    X = (fmpq_mat(rows)*b.TS).tolist(); return [[a+c for a, c in zip(x, b.c)] for x in X]
def slacks(b, X):
    """z(x) for points x of R^d : the inequalities of chart b"""
    Y = (fmpq_mat([[a-c for a, c in zip(x, b.c)] for x in X])*b.TSi).tolist(); L = len(b.K); eps = q(1, 4**b.e)
    Z = (fmpq_mat([[r[0]/eps/eps]+[a/eps for a in r[1:L]] for r in Y])*fmpq_mat(b.K)).tolist(); out = []
    for z, r in zip(Z, Y):
        z = [a+p for a, p in zip(z, b.p0)]
        if b.m > 1:
            s = r[L:]; last = (1-sum(s))/b.m
            for i, a in zip(b.Mp, s): z[i] = a+last
            z[b.Mp[-1]] = last
        out.append(z)
    return out
def glue(bl, n, types, rng):
    d, off, e0 = setup(bl, n, types, rng)
    for r in range(200):
        X = [points(b, b.V, d) for b in bl]; bad = set()
        for s, b in enumerate(bl):
            for t in range(len(bl)):
                Z = slacks(b, X[t])
                if s == t: assert Z == b.V
                elif min(map(min, Z)) < 0: bad.add(s); bad.add(t)
        if not bad: break
        for s in bad: bl[s].e += 1
    else: raise AssertionError('gluing fails')
    for b in bl:
        PQ = points(b, b.phi, d); assert slacks(b, PQ) == b.phi
        assert all(0 <= a < b.top for z in b.phi for a in z) and all(0 < a < b.top for a in b.lam)
    print('ONE polytope of dimension %d: %d blocks (types m = %s), %d block vertices; all containments exact (scale 4^-%d); all %d targets are proper sections'
          % (d, len(bl), [b.m for b in bl], sum(len(b.V) for b in bl), max(b.e for b in bl), len(bl)), flush=True)
def poly3():
    Q = lambda *a: [q(x) if isinstance(x, int) else x for x in a]; L = []
    T4 = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]; cube = [Q(*[s if i == j else 0 for i in range(3)]) for j in range(3) for s in (1, -1)]
    circ = lambda p: [(1-q(p)*p)/(1+q(p)*p), 2*q(p)/(1+q(p)*p)]
    hexa = [Q(1, 0), Q(1, 1), Q(0, 1), Q(-1, 0), Q(-1, -1), Q(0, -1)]
    L.append(('hexagonal prism (affinely regular)', [h+[q(0)] for h in hexa]+[Q(0, 0, 1), Q(0, 0, -1)]))
    L.append(('irregular hexagonal prism', [circ(p)+[q(0)] for p in (q(0), q(1, 2), q(2), q(5), q(-3), q(-1, 2))]+[Q(0, 0, 1), Q(0, 0, -1)]))
    L.append(('octahedron', [Q(a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)]))
    for nm, c in (('truncated tetrahedron', q(5, 3)), ('tetrahedron, truncations almost gone', 3-q(1, 10**30)), ('truncated tetrahedron near octahedron', 1+q(1, 10**30))):
        L.append((nm, [Q(*a) for a in T4]+[[-x/c for x in a] for a in T4]))
    L.append(('heptagonal pyramid (non-simple)', [circ(p)+[q(1)] for p in (q(0), q(1, 2), q(1), q(3), q(-4), q(-1), q(-1, 3))]+[Q(0, 0, -1)]))
    for e in (q(1, 2), q(1, 10**9), q(1, 10**30)):
        L.append(('cube, two opposite vertices cut at depth %s' % float(e), cube+[[s/(3-e)]*3 for s in (q(1), q(-1))]))
        L.append(('cube, vertex and edge cut at depth %s' % float(e), cube+[[1/(3-e)]*3, [-1/(2-e), -1/(2-e), q(0)]]))
        L.append(('cube, two extra facets almost equal to one, tilt %s' % float(e), cube+[[q(1), e, q(0)], [q(1), -e, e]]))
        L.append(('cube, two opposite facets doubled, tilt %s' % float(e), cube+[[q(1), e, e], [q(-1), e, -e]]))
        L.append(('tetrahedron, all facets doubled, tilt %s' % float(e), [Q(*a) for a in T4]+[[a[0], a[1]+e*(j+1), a[2]-e*a[0]] for j, a in enumerate(T4)]))
        L.append(('triangular bipyramid (6) with two facets doubled %s' % float(e), [[x, y, z] for x, y in ((q(1), q(0)), (q(-1, 2), q(1)), (q(-1, 2), q(-1))) for z in (q(1, 2), q(-1, 2))]+[[q(1), e, q(1, 2)], [q(1), -e, q(-1, 2)]]))
    L.append(('gyrobifastigium', [[q(s), q(0), q(1, 2)] for s in (1, -1)]+[[q(0), q(s), q(-1, 2)] for s in (1, -1)]+[Q(1, 0, 0)[:0]+[q(s)*q(3, 4), q(0), q(-1, 8)] for s in (1, -1)]+[[q(0), q(s)*q(3, 4), q(1, 8)] for s in (1, -1)]))
    return L
if __name__ == '__main__':
    if sys.argv[1] == 'list':
        rng = random.Random(1); n = 3; bl = []
        for nm, U in poly3()+[('random, circumscribed to a sphere %d' % i, rc.gen(3, rng, 'bad' if i % 2 else 'gen')) for i in range(6)]:
            f = facets(U, 3); s = all(len(a) == 3 for _, a in verts(U, 3))
            if f != 8: print('SKIP %s: %d facets' % (nm, f)); continue
            c = bestchart(U, 3); assert c, 'no chart for '+nm
            print('%-62s 8 facets, %s, chart type %s%s, max weight %.3g' % (nm, 'simple' if s else 'non-simple', c[0], '' if c[1] == 1 else ' m=%d' % c[1], c[2]), flush=True); bl.append(block(U, 3, c))
        glue(bl, 3, [2], rng)
    else:
        n, seed = int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed); bl = []
        need = {m: 2 for m in range(1, n)}
        while any(need.values()):
            m = max(k for k in need if need[k]); N = 2*n+2
            U = [rc.ster([rc.rq(rng, 3, 2) if j < m-2 else q(0) for j in range(n-1)], n-1 if m == 1 else 0, rng.choice([1, -1])) for _ in range(m)] if m > 1 else []
            if m > 1: U = [[u[0]]+u[1:] for u in U]
            while len(U) < N: U.append(rc.ster([rc.rq(rng, 3, 2) for _ in range(n-1)], rng.randrange(n), rng.choice([1, -1])))
            if len({tuple(map(str, u)) for u in U}) < N or not rc.interior(U, n): continue
            H = [[q(1)]+u for u in U]; B = list(range(n+1)); C = list(range(n+1, N))
            if rc.det([H[i] for i in B]) == 0 or rc.det([H[i] for i in C]) == 0: continue
            x = n; be = dict(zip(C, rc.coords([H[y] for y in C], [H[x]])[0]))
            try: c = rc.chart(H, n, B, C, x, be)
            except AssertionError as e: continue
            if c[1] != m or c[2] > 30: continue
            assert facets(U, n) == N; need[m] -= 1; bl.append(block(U, n, c))
        glue(bl, n, list(range(2, n)), rng)
