#!/usr/bin/env python3
"""Checks for PROOF.md (tests, not part of the proof).  Usage: check_similar.py [COUNT] [SEED]
A. plane case: the explicit polytope P_N = {z in [0,1]^N : relations} x [0,1] contains a section similar to random and degenerate N-gons.
   The lambda_i are exact rationals; the one square root per polygon uses 120-digit arithmetic.
   Checked: relations, 0 <= z_i < 1 with z_i proportional to 1 - u_i.w (so the section has exactly the sides of Q), range of t, all distances.
B. general n (2..4): the cone chart of random n-polytopes, including non-simple ones: relations exact, I - mu S positive semidefinite of rank <= n-1 to 1e-80.
C. transversality (Section 5): exact rank of the derivative for special and random polygons with random integer v_i.
"""
import sys, random, itertools
from fractions import Fraction as F
from mpmath import mp, mpf, matrix, sqrt, eigsy
mp.dps = 120
COUNT = int(sys.argv[1]) if len(sys.argv) > 1 else 300
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)

def null1(rows):            # one nonzero vector c with sum c_i rows_i = 0 (exact)
    m = len(rows); k = len(rows[0])
    M = [[rows[j][i] for j in range(m)] for i in range(k)]
    piv = []; r = 0
    for c in range(m):
        p = next((i for i in range(r, k) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; q = M[r][c]; M[r] = [x/q for x in M[r]]
        for i in range(k):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a-f*b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == k: break
    free = [c for c in range(m) if c not in piv][0]
    v = [F(0)]*m; v[free] = F(1)
    for i, c in enumerate(piv): v[c] = -M[i][free]
    return v

def rank(M):
    M = [r[:] for r in M]; r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r+1, len(M)):
            if M[i][c] != 0:
                f = M[i][c]/M[r][c]; M[i] = [a-f*b for a, b in zip(M[i], M[r])]
        r += 1
        if r == len(M): break
    return r

def polygon(N):             # exact vertices, counterclockwise, with several scales
    while True:
        sc = [F(1), F(1), F(1, 10**3), F(1, 10**8), F(1, 10**15)] if random.random() < .8 else [F(1)]
        # points on a parabola pair: upper and lower chain with clustered abscissae, then an affine squash
        a = random.randint(0, N-2)
        def xs(k):
            s = set()
            while len(s) < k: s.add(random.choice([F(0), F(1, 2), F(-1, 3)]) + random.choice(sc)*F(random.randint(-400, 400), 1000))
            return sorted(s)
        lo, hi = xs(a), xs(N-2-a)
        pts = [(F(-1), F(0))]+[(x, x*x-1) for x in lo]+[(F(1), F(0))]+[(x, 1-x*x) for x in reversed(hi)]
        sq = random.choice([F(1), F(1, 100), F(1, 10**9), F(1, 10**20)]); sh = F(random.randint(-3, 3), 2)
        c, s = random.choice([(F(1), F(0)), (F(3, 5), F(4, 5)), (F(0), F(1))])
        pts = [(x+sh*y, sq*y) for x, y in pts]
        pts = [(c*x-s*y, s*x+c*y) for x, y in pts]
        ok = all((pts[(i+1) % N][0]-pts[i][0])*(pts[(i+2) % N][1]-pts[i][1])-(pts[(i+1) % N][1]-pts[i][1])*(pts[(i+2) % N][0]-pts[i][0]) > 0 for i in range(N))
        if ok: return pts

def test_plane(N):
    V = polygon(N)
    o = (sum(v[0] for v in V)/N, sum(v[1] for v in V)/N)
    V = [(x-o[0], y-o[1]) for x, y in V]
    u = []
    for i in range(N):
        (a, b), (c, d) = V[i], V[(i+1) % N]; D = a*d-b*c
        u.append(((d-b)/D, (a-c)/D))
    k = (N-1)//3; lam = [None]*N; lam[0] = F(1); rel = []
    for j in range(k):
        T = [0, 3*j+1, 3*j+2, 3*j+3]
        c = null1([[F(1), *u[i]] for i in T]); c = [x/c[0] for x in c]
        assert c[1] < 0 < c[2] and c[3] < 0          # the sign type is always (+,-,+,-)
        for i, x in zip(T, c): lam[i] = abs(x)
        rel.append(T)
    for i in range(N):
        if lam[i] is None: lam[i] = F(1)
    for o_, a, b, c in rel:
        for g in range(3):
            h = lambda i: [F(1), *u[i]][g]
            assert lam[o_]*h(o_)+lam[b]*h(b) == lam[a]*h(a)+lam[c]*h(c)
    S = [[sum(lam[i]**2*u[i][p]*u[i][q] for i in range(N)) for q in (0, 1)] for p in (0, 1)]
    f = lambda q: mpf(q.numerator)/mpf(q.denominator)
    s11, s12, s22 = f(S[0][0]), f(S[0][1]), f(S[1][1])
    L = (s11+s22+sqrt((s11-s22)**2+4*s12**2))/2; mu = 1/L
    diam = max(sqrt(f((a[0]-b[0])**2+(a[1]-b[1])**2)) for a in V for b in V)
    # polygon is used at scale sigma = 0.99/diam:  Phi(w) for w in sigma*Q is (sqrt(mu) psi(w/sigma)*sigma, t)
    sg = mpf(99)/100/diam
    r11, r12, r22 = 1-mu*s11, -mu*s12, 1-mu*s22       # = b b^T, rank <= 1
    if r11 >= r22: b = (sqrt(abs(r11)), r12/sqrt(abs(r11)) if abs(r11) > 1e-100 else mpf(0))
    else: b = (r12/sqrt(abs(r22)), sqrt(abs(r22)))
    def Phi(w): # w in Q (unscaled)
        return [sqrt(mu)*sg*f(lam[i])*(1-f(u[i][0])*w[0]-f(u[i][1])*w[1]) for i in range(N)], sg*(b[0]*w[0]+b[1]*w[1])
    W = [(f(x), f(y)) for x, y in V]; I = [Phi(w) for w in W]
    err = mpf(0)
    for i in range(N):
        for j in range(i):
            d1 = sg*sqrt((W[i][0]-W[j][0])**2+(W[i][1]-W[j][1])**2)
            d2 = sqrt(sum((p-q)**2 for p, q in zip(I[i][0], I[j][0]))+(I[i][1]-I[j][1])**2)
            err = max(err, abs(d1-d2)/d1)
    big = max(z for p in I for z in p[0]); sm = min(z for p in I for z in p[0]); rg = max(p[1] for p in I)-min(p[1] for p in I)
    assert big < 1 and sm > -mpf(10)**-90 and rg < 1 and err < mpf(10)**-60, (big, sm, rg, err)
    # sides: exactly z_i = 0 on side i, and strictly positive at the interior point 0
    assert min(Phi((mpf(0), mpf(0)))[0]) > 0
    dim = N+1-k; assert dim == -((-(2*N+4))//3)
    return err

def test_general(n, N):
    # polar points: random integer points in convex position are not needed; 0 interior is not needed for the relations
    typ = random.choice(['gen', 'grid', 'thin'])
    while True:
        u = []
        while len(u) < N:
            p = tuple(F(random.randint(-2, 2)) if typ == 'grid' else F(random.randint(-99, 99), 50)*(F(1, 10**12) if typ == 'thin' and g == 0 else 1) for g in range(n))
            if p not in u: u.append(p)
        if rank([list(p) for p in u]) == n: break
    k = (N-1)//(n+1); lam = [None]*N; lam[0] = F(1); eps = []
    for j in range(k):
        T = [0]+list(range(1+j*(n+1), 1+(j+1)*(n+1)))
        c = null1([[F(1), *u[i]] for i in T])
        if c[0] != 0: c = [x/c[0] for x in c]
        assert any(x != 0 for x in c[1:])
        e = [0]*N
        for i, x in zip(T, c):
            e[i] = (x > 0)-(x < 0)
            if i: lam[i] = abs(x) if x else F(1)
        eps.append([F(x) for x in e])
    for i in range(N):
        if lam[i] is None: lam[i] = F(1)
    for e in eps:
        assert all(sum(e[i]*lam[i]*([F(1), *u[i]][g]) for i in range(N)) == 0 for g in range(n+1))
    if eps: assert rank(eps) == k
    f = lambda q: mpf(q.numerator)/mpf(q.denominator)
    S = matrix(n, n)
    for p in range(n):
        for q in range(n): S[p, q] = f(sum(lam[i]**2*u[i][p]*u[i][q] for i in range(N)))
    ev = eigsy(S, eigvals_only=True); mx = max(ev); m = sorted(1-x/mx for x in ev)
    assert abs(m[0]) < mpf(10)**-80 and all(x > -mpf(10)**-80 for x in m)   # I - mu S is psd of rank <= n-1
    assert (N-k)+n-1 == n-1+-((-(n*N+1))//(n+1))

def test_rank(N, kind):
    if kind == 'random': V = polygon(N)
    elif kind == 'centred':                         # centrally symmetric: many parallel sides
        while True:
            h = sorted({(random.randint(-9, 9), random.randint(1, 9)) for _ in range(N//2)}, key=lambda p: F(-p[0], p[1]))
            if len({F(p[0], p[1]) for p in h}) == N//2: break
        e = h+[(-a, -b) for a, b in h]; V = [(F(0), F(0))]
        for a, b in e[:-1]: V.append((V[-1][0]+a, V[-1][1]+b))
    o = (sum(v[0] for v in V)/N, sum(v[1] for v in V)/N); V = [(x-o[0], y-o[1]) for x, y in V]
    u = []
    for i in range(N):
        (a, b), (c, d) = V[i], V[(i+1) % N]; D = a*d-b*c; u.append(((d-b)/D, (a-c)/D))
    m = -((-(2*N-4))//3)
    v = [[F(random.randint(1, 1000)) for _ in range(m)] for _ in range(N)]
    rows = []                                        # delta u_i = B^T v_i + (c.v_i) u_i   and infinitesimal similarities
    for g in range(m):
        rows.append([x for i in range(N) for x in (v[i][g], F(0))]); rows.append([x for i in range(N) for x in (F(0), v[i][g])])
        rows.append([x for i in range(N) for x in (v[i][g]*u[i][0], v[i][g]*u[i][1])])
    rows.append([x for i in range(N) for x in u[i]]); rows.append([x for i in range(N) for x in (-u[i][1], u[i][0])])
    for g in (0, 1): rows.append([x for i in range(N) for x in (u[i][g]*u[i][0], u[i][g]*u[i][1])])
    assert rank(rows) == 2*N, (N, kind)

worst = mpf(0)
for c in range(COUNT): worst = max(worst, test_plane(3+c % 10))
print(f"A. plane: {COUNT} polygons, N=3..12, all similar to sections of P_N; worst relative length error {mp.nstr(worst, 3)}")
for c in range(COUNT):
    n = 2+c % 3; test_general(n, n+1+random.randint(0, 2*n+4))
print(f"B. general n=2,3,4: {COUNT} configurations, relations exact, conformal completion has rank <= n-1")
for c in range(COUNT):
    N = 3+c % 9; test_rank(N, 'random')
    N = 4+2*(c % 5); test_rank(N, 'centred')
print(f"C. transversality: {2*COUNT} polygons (half of them centrally symmetric), derivative onto (exact rank)")
