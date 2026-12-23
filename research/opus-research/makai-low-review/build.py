#!/usr/bin/env python3
"""Referee's own construction, coded from the text of ../makai-low/PROOF.md (Lemma 1, Lemma 2, Theorem 2) and the tables parsed from the two PROOF.md files.
kappa and theta are NOT searched: they are computed from phi, gamma, G by the inequalities in the proof of Lemma 1, in the order stated there.
Exact rationals (gmpy2.mpq if present, else Fraction).   python3 build.py r m k u   |   python3 build.py seg r   |   python3 build.py base"""
import re, sys, os
from itertools import product, combinations
try: from gmpy2 import mpq as Q
except ImportError: from fractions import Fraction as Q
here = os.path.dirname(os.path.abspath(__file__)); up = os.path.join(here, '..')
def vec(s): return [tuple(int(x) for x in t.split(',')) for t in re.findall(r'\(([-\d, ]+,[-\d, ]+)\)', s.replace('−', '-').replace('–', '-'))]
def rows(fn): return [[c.strip() for c in L.strip()[1:-1].split('|')] for L in open(os.path.join(up, fn), encoding='utf-8') if L.startswith('|')]
P, VV, F, v, w, g, SP, SV, H = {}, {}, {}, {}, {}, {}, {}, {}, {}
for c in rows('makai/PROOF.md'):
    if re.fullmatch('[0-6]', c[0]) and len(c) == 4: P[int(c[0])] = vec(c[1])[0]; VV[int(c[0])] = vec(c[2])
    if re.fullmatch('[0-6][0-6]', c[0]) and len(c) == 3: F[int(c[0][0]), int(c[0][1])] = vec(c[1])[0]
for c in rows('makai-low/PROOF.md'):
    if re.fullmatch('[0-6]', c[0]) and len(c) == 4:
        g[int(c[0])] = vec(c[3])[0]
        if c[0] != '6': v[int(c[0])] = vec(c[1])[0]; w[int(c[0])] = vec(c[2])[0]
    if re.fullmatch('[0-7]', c[0]) and len(c) == 3: SP[int(c[0])] = vec(c[1])[0]; SV[int(c[0])] = vec(c[2])[0]
    if re.fullmatch('[0-7][0-7]', c[0]) and len(c) == 2: H[int(c[0][0]), int(c[0][1])] = vec(c[1])[0]
assert (len(P), len(F), len(v), len(w), len(g), len(SP), len(H)) == (7, 21, 6, 6, 7, 8, 28)
def dot(a, b): return sum(x*y for x, y in zip(a, b) if x and y)
def minus(a, b): return [x-y for x, y in zip(a, b)]
def rank(M):
    M = [[Q(x) for x in r] for r in M]; rk = 0
    for c in range(len(M[0]) if M else 0):
        i = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if i is None: continue
        M[rk], M[i] = M[i], M[rk]
        for i in range(rk+1, len(M)):
            if M[i][c]: t = M[i][c]/M[rk][c]; M[i] = [x-t*y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk
def to_annihilator(f, B):                 # Gram-Schmidt: component of f orthogonal to span B
    O = []
    for b in B:
        b = [Q(x) for x in b]
        for o in O: t = dot(b, o)/dot(o, o); b = [x-t*y for x, y in zip(b, o)]
        if any(b): O.append(b)
    f = [Q(x) for x in f]
    for o in O: t = dot(f, o)/dot(o, o); f = [x-t*y for x, y in zip(f, o)]
    return f
class Seven:                              # base family of Section 2
    n, size, point = 4, 7, 6
    a = [2, 2, 1, 1, 1, 1, 0]
    def p(s, i, t): return [Q(x) for x in P[i]] if i == 6 else [P[i][c]+t*v[i][c]+t*t*Q(w[i][c])/2 for c in range(4)]
    def V(s, i, t): return [] if i == 6 else [[v[i][c]+t*w[i][c] for c in range(4)]]+([[0, 0, 0, 1]] if i < 2 else [])
    def f(s, i, j): return F[i, j] if i < j else [-x for x in F[j, i]]
class Eight:                              # base family of Theorem 4; w_i = sum_l (p_l-p_i) is enough here, no g_i needed
    n, size, point = 4, 8, None
    a = [1]*8
    W = [[sum(SP[l][c]-SP[i][c] for l in range(8)) for c in range(4)] for i in range(8)]
    def p(s, i, t): return [SP[i][c]+t*SV[i][c]+t*t*Q(s.W[i][c])/2 for c in range(4)]
    def V(s, i, t): return [[SV[i][c]+t*s.W[i][c] for c in range(4)]]
    def f(s, i, j): return H[i, j] if i < j else [-x for x in H[j, i]]

def basechecks():
    B = Seven()
    for i, j in F:
        z = [dot(F[i, j], P[l]) for l in range(7)]
        assert all(dot(F[i, j], d) == 0 for d in VV[i]+VV[j]) and all(z[i] < z[l] < z[j] for l in range(7) if l not in (i, j)) and z[i] < z[j]
    for i in range(7):
        assert all(dot(g[i], P[l]) > dot(g[i], P[i]) for l in range(7) if l != i) and all(dot(g[i], d) == 0 for d in VV[i])
        if i < 6: assert dot(g[i], w[i]) == 0 and all(dot(B.f(i, j), w[i]) > 0 for j in range(7) if j != i) and rank([v[i]]+VV[i]) == len(VV[i]) == Seven.a[i]
        if i < 2: assert rank([v[i], [0, 0, 0, 1]]) == 2 and rank(VV[i]+[[0, 0, 0, 1]]) == 2
    for i, j in combinations(range(7), 2): assert rank(VV[i]+VV[j]) == (3 if (i, j) == (0, 1) else Seven.a[i]+Seven.a[j]) or not VV[i]+VV[j]
    print("base family: strict on 21 pairs; (a),(b),(c); dimensions of V_i+V_j as stated")

def frames(B, r, m, k, u, delta):
    c = k-m+u; mem = []
    for I in product(range(B.size), repeat=r):
        a = sum(B.a[i] for i in I)
        if m <= a <= k: mem += [(a, I, x) for x in product((0, 1), repeat=a-m+u)]
    mem.sort(key=lambda z: -z[0]); M = len(mem); n = B.n*r+c; fr = []
    for num, (a, I, x) in enumerate(mem):
        t = delta*Q(num+1)/M; p = []; V = []
        for s, i in enumerate(I):
            p += B.p(i, t); V += [[0]*(B.n*s)+list(d)+[0]*(n-B.n*(s+1)) for d in B.V(i, t)]
        p += [Q(e) for e in x]+[Q(1)/2]*(c-len(x)); V += [[int(q == B.n*r+e) for q in range(n)] for e in range(len(x), c)]
        assert len(p) == n and len(V) == k == rank(V); fr.append((I, x, t, p, V))
    return n, fr
def functional(B, r, n, A, C):            # A earlier (f=1), C later (f=0): text of Theorem 2, Cases 1 and 2
    I, x, t, p, _ = A; J, y, sg, q, _ = C; N = B.n; f = [Q(0)]*n; h = [Q(0)]*n
    D = [s for s in range(r) if I[s] != J[s]]; assert len(x) >= len(y)
    if D:
        for s in D: f[N*s:N*(s+1)] = to_annihilator(B.f(J[s], I[s]), B.V(I[s], t)+B.V(J[s], sg))
    else:
        e = min(e for e in range(len(x)) if x[e] != y[e]); f[N*r+e] = Q(1 if y[e] == 0 else -1)
    if B.point is not None and all(J[s] == B.point for s in D):
        for s in range(r):
            if s not in D: h[N*s:N*(s+1)] = [Q(z) for z in g[J[s]]]
        for e in range(len(y)): h[N*r+e] = Q(1 if y[e] == 0 else -1)
    z = dot(f, minus(p, q)); assert z > 0
    return [a/z for a in f], h
def run(B, r, m, k, u, delta=Q(1)/10**9):
    n, fr = frames(B, r, m, k, u, delta); M = len(fr); fg = {}; phi = []; gam = []; G = Q(0); ties = up_ = 0
    pts = [z[3] for z in fr]; cen = [sum(p[e] for p in pts)/M for e in range(n)]
    for i, j in combinations(range(M), 2):
        f, h = functional(B, r, n, fr[i], fr[j]); f0 = dot(f, pts[j]); fc = dot(f, cen)-f0
        assert all(dot(f, d) == 0 == dot(h, d) for l in (i, j) for d in fr[l][4])
        zf = [dot(f, p)-f0 for p in pts]; zh = [dot(h, p) for p in pts]
        assert zf[i] == 1 and zf[j] == 0 and all(0 <= z <= 1 for z in zf)
        T = [l for l in range(M) if l != j and zf[l] == 0]; ties += len(T); up_ += sum(1 for l in range(M) if l != i and zf[l] == 1)
        gam += [min(zh[l]-zh[j] for l in T)] if T else []; assert all(zh[l] > zh[j] for l in T)
        G = max(G, max(zh)-min(zh)); phi += [fc, 1-fc]; fg[i, j] = (f, h, min([z for z in zf if z]+[1-z for z in zf if z != 1]))
    if k == m and u == 0:
        assert ties == up_ == 0; N = n; q = pts; FF = {e: x[0] for e, x in fg.items()}; ka = th = None
    else:
        ga = min(gam) if gam else Q(1); C = 4*(2+3*G); ph = min(phi); N = n+1
        def pw(x):                        # power of 10 below x (keeps numbers short)
            y = Q(1)/2
            while y > x: y /= 10
            return y
        ka = pw(min(ga/(4*(1+C)), ph/(4*(1+3*G+C))))        # kappa from phi, gamma, G only
        assert ka**2+C*ka < ga/2 and (ph)*(1-ka**2) > 3*G*ka**2+C*ka and C*(1-ka)**2 > 1+3*G and ka <= Q(1)/2
        gap = min(x[2] for x in fg.values())                 # smallest positive distance of f-values from 0 and 1
        th = pw(min(Q(1)/2, gap/(8*(1+G+C)), ga/(4*G+1)))    # theta after kappa; theta^2 <= gamma/4G
        b = [th*ka**(l+1) for l in range(M)]
        q = [[x+b[l]**2*(c0-x) for x, c0 in zip(pts[l], cen)]+[b[l]] for l in range(M)]
        FF = {(i, j): [x+b[i]**2*y for x, y in zip(f, h)]+[C*(b[i]-b[j])] for (i, j), (f, h, _) in fg.items()}
    V = [[list(d)+[0]*(N-n) for d in z[4]] for z in fr]; rho = Q(1); Z = {}
    for (i, j), f in FF.items():          # strict frames, and size of simplices
        z = [dot(f, p) for p in q]
        for l in range(M):
            if l in (i, j): assert all(dot(f, d) == 0 for d in V[l]); continue
            assert z[j] < z[l] < z[i], (i, j, l); s = min(z[l]-z[j], z[i]-z[l])
            for d in V[l]:
                e = abs(dot(f, d))
                if e and s < rho*e: rho = s/e
    rho /= 2; S = [[p]+[[a+rho*x for a, x in zip(p, d)] for d in V[l]] for l, p in enumerate(q)]
    for (i, j), f in FF.items():          # the definition, at every vertex of every simplex
        Zl = [[dot(f, x) for x in s] for s in S]; lo, hi = Zl[j][0], Zl[i][0]
        assert lo < hi and all(x == lo for x in Zl[j]) and all(x == hi for x in Zl[i]) and all(lo < x < hi for l in range(M) if l not in (i, j) for x in Zl[l])
    assert all(rank([minus(x, s[0]) for x in s[1:]]) == k for s in S)
    sp = rank([minus(x, S[0][0]) for s in S[:4*N] for x in s][1:])
    if sp < N: sp = rank([minus(x, S[0][0]) for s in S for x in s][1:])
    print("%s r=%d m=%d k=%d u=%d: %d strictly antipodal %d-simplices in R^%d (codim %d); %d pairs at all vertices; frames had %d lower and %d upper ties; span %d; kappa,theta ~ %s"
          % (type(B).__name__, r, m, k, u, M, k, N, N-k, len(FF), ties, up_, sp, None if ka is None else "%.0e,%.0e" % (float(ka), float(th))), flush=True)
if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'base': basechecks()
    elif a[0] == 'seg': r = int(a[1]); run(Eight(), r, r, r, 0)
    else: run(Seven(), *map(int, a))
