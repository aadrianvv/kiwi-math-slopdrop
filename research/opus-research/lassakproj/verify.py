#!/usr/bin/env python3
"""Checks for PROOF.md (counterexample to the sqrt2 projection bound for reduced bodies).
Parts 1, 2 and 4 use exact rational arithmetic.  Parts 3 and 5 are floating point sanity checks
of statements that PROOF.md proves by hand.  Needs numpy and scipy.  Runtime about one minute."""
from fractions import Fraction as Q
import itertools, math
import numpy as np
from scipy.spatial import HalfspaceIntersection, ConvexHull
from scipy.optimize import minimize
dot = lambda x, y: sum(p*q for p, q in zip(x, y))
add = lambda x, y: tuple(p+q for p, q in zip(x, y))
mul = lambda c, x: tuple(c*p for p in x)
H = Q(1, 2)

print("== 1. d=3: constants of section 3 (exact)")
al, be = Q(161, 163), Q(18, 163); b = 2*al*be-be*be; mu = Q(21097, 44750)
perm = lambda x, y, i: tuple(x if j == i else y for j in range(3))
a = [perm(al, -be, i) for i in range(3)]; y = [mul(mu, perm(2*be, al, i)) for i in range(3)]
assert b == Q(5472, 26569)
for i in range(3):
    assert dot(a[i], a[i]) == 1 and dot(y[i], a[i]) == 0 and dot(y[i], y[i]) == 2*mu**2
    for j in range(3):
        if j != i: assert dot(a[i], a[j]) == -b and dot(y[i], a[j]) == (1-b)/2
A, B, A1, B1 = al/2+2*mu*be, mu*al-be/2, al/2-2*mu*be, mu*al+be/2
c1, c2, k, F = A-B, A1+B1, Q(4109, 10000), Q(145, 100)
for i in range(3):
    assert add(mul(H, a[i]), y[i]) == perm(A, B, i) and add(mul(H, a[i]), mul(-1, y[i])) == perm(A1, -B1, i)
D = lambda s: Q(s)
assert Q(1, 4)+2*mu**2-F**2/4 > k**2
assert D('0.1875') < c1 < D('0.1876') and D('0.4104') < B < D('0.4105')
assert D('0.9106') < c2 < D('0.9107') and D('0.5208') < B1 < D('0.5209')
lo = 3*k/(D('0.1876')+3*D('0.4105')); assert lo > D('0.868')
up = (D('0.9107')-k)/D('0.5208'); assert up < D('0.96')                      # case A: n_1<=1
assert k-D('0.4105')*D('0.96') > 0                                           # n_2,n_3>0
assert k/(D('0.9107')-D('0.5208')) > D('0.96')                               # contradiction in case A
assert (3*k/(3*D('0.5209')-D('0.9106')))**2 > 3                              # case B
print("   all assertions hold; b = %s = %.5f" % (b, b))

print("== 2. d=3: an explicit finite system satisfying the locking conditions (exact)")
eta = Q(35, 1000); m = [(0, 1, -1), (1, 0, -1), (1, -1, 0)]; dirs = []; pts = []
for i in range(3):
    for (sg, ta), s in zip([(1, 1), (-1, -1), (-1, 1), (1, -1)], [Q(-3, 1000), Q(-1, 1000), Q(1, 1000), Q(3, 1000)]):
        u = mul(1/(1+2*s*s), add(mul(1-2*s*s, a[i]), mul(2*s, m[i]))); u = mul(sg, u); assert dot(u, u) == 1
        dirs.append(u); pts.append(add(mul(H, u), mul(ta*(1-eta), y[i])))
gap = None
for j in range(12):
    assert dot(pts[j], dirs[j]) == H
    for i in range(12):
        if i != j:
            for x in (pts[j], add(pts[j], mul(-1, dirs[j]))):
                g = H-abs(dot(x, dirs[i])); assert g > 0; gap = g if gap is None else min(gap, g)
print("   12 unit directions, 12 points, smallest gap in (L): %.3e" % gap)

def fib(M):
    i = np.arange(M)+.5; z = 1-i/M; ph = np.pi*(1+5**.5)*i; r = np.sqrt(1-z*z); return np.c_[r*np.cos(ph), r*np.sin(ph), z]
def mindiam3(P):
    X = (P[:, None]-P[None]).reshape(-1, 3); f = lambda N: ((X**2).sum(1)[:, None]-(X@N.T)**2).max(0)
    N = fib(60000); v = np.concatenate([f(N[i:i+3000]) for i in range(0, len(N), 3000)]); T = N[np.argsort(v)[:200]]; rng = np.random.default_rng(0); s = .01
    for r in range(40):
        T = np.r_[T, np.repeat(T[:20], 40, 0)+s*rng.normal(size=(800, 3))]; T /= np.linalg.norm(T, axis=1, keepdims=True); T = T[np.argsort(f(T))[:200]]; s *= .75
    return math.sqrt(f(T).min())
print("== 3. d=3, floating point")
P0 = np.array([[float(t) for t in add(mul(s*H, a[i]), mul(r, y[i]))] for i in range(3) for s in (1, -1) for r in (1, -1)])
P = np.array([[float(t) for t in p] for p in pts]); U = np.array([[float(t) for t in p] for p in dirs])
f0, f1 = mindiam3(P0), mindiam3(P); print("   min over planes of the projected diameter: limit set %.5f, explicit set %.5f  (sqrt2=%.5f)" % (f0, f1, 2**.5))
assert f0 > 1.45 and f1 > 2**.5+.01
def minwidth(V):
    X = (V[:, None]-V[None]).reshape(-1, 3); X = X[np.linalg.norm(X, axis=1) > .5]; return -ConvexHull(X).equations[:, 3].max()
for th in (1e-3, 1e-4, 1e-6, 1e-7):
    T = HalfspaceIntersection(np.r_[np.c_[U, np.full(12, th-.5)], np.c_[-U, np.full(12, -.5)]], np.zeros(3)).intersections
    T = T[np.unique(np.round(T, 11), axis=0, return_index=True)[1]]; K = np.r_[T, P]
    wo = [((np.delete(K, len(T)+j, 0)@U[j]).max()-(K@U[j]).min()) for j in range(12)]
    print("   theta=%.0e: width of K_theta - 1 = %.2e ; largest width in direction a_j after deleting p_j, minus 1: %.2e" % (th, minwidth(K)-1, max(wo)-1))

print("== 4. d>=4: the balanced distributions of section 4 (exact), d=4..9")
pi = lambda i: tuple(j for j in (0, 1, 2) if j != i)[:2] if i < 3 else (0, 1)
for d in range(4, 10):
    for G in itertools.combinations(range(d), 2):
        C = [c for c in range(d) if c not in G]; low = [c for c in C if c < 3]
        if len(low) == 1: i = next(c for c in C if c >= 3); fam = [({i}, H), (set(C)-{i}, H)]
        elif len(low) == 2: fam = [({low[0]}, H), (set(C)-{low[0]}, H)]
        else: N = len(C); q = Q(1, 2*(N-1)); fam = [({c}, q) for c in C]+[(set(C), H-q)]
        assert sum(w for _, w in fam) == 1 and all(w >= 0 for _, w in fam)
        for c in C: assert sum(w for M, w in fam if c in M) == H
        for M, w in fam: assert any((pi(i)[0] in M) == (pi(i)[1] in M) for i in M)
    for v in itertools.product((1, -1), repeat=d): assert any(v[pi(i)[0]] == v[pi(i)[1]] for i in range(3))
print("   ok")

print("== 5. d>=4, floating point: expansion of p_{i,v} and min over 2-planes of the projected diameter")
def system(d, b):
    be = b/2
    for _ in range(200): al = math.sqrt(1-(d-1)*be*be); be = (b+(d-2)*be*be)/(2*al)
    A = (al+be)*np.eye(d)-be*np.ones((d, d)); Ai = np.linalg.inv(A); out = []
    for i in range(d):
        j, k = pi(i)
        for v in itertools.product((1, -1), repeat=d):
            if v[j] == v[k]:
                c = np.array(v)*(1-b)/2; c[i] = 0; out.append((i, np.array(v), Ai@c+v[i]*A[i]/2))
    return A, out
for d in (4, 5):
    err = 0
    for i, v, p in system(d, 1e-5)[1]:
        dl = np.array([(v.sum()-v[m])/2-(0 if m == i else v[m]+v[i]) for m in range(d)]); err = max(err, abs((2*p-v)/1e-5-dl).max())
    print("   d=%d: error in delta_{i,v} at b=1e-5: %.1e" % (d, err)); assert err < 1e-3
def mindiam(P, d, tries):
    rng = np.random.default_rng(1); best = 9
    def f(z, t):
        q, _ = np.linalg.qr(z.reshape(d, 2)); r = ((P@q)**2).sum(1); M = r.max(); return M if t is None else M+np.log(np.exp(t*(r-M)).sum())/t
    st = list(itertools.combinations(range(d), 2))
    for t in range(tries):
        z = rng.normal(size=(d, 2))
        if t < len(st): z = .01*z; z[st[t][0], 0] += 1; z[st[t][1], 1] += 1
        z = z.ravel()
        for s in (30, 300, 3000, 30000): z = minimize(f, z, args=(s,)).x
        best = min(best, 2*math.sqrt(f(z, None)))
    return best
for d, b in ((4, .01), (4, .1), (5, .01), (5, .1)):
    P = np.unique(np.round([p for _, _, p in system(d, b)[1]], 12), axis=0); v = mindiam(P, d, 16); print("   d=%d b=%.2f: %.5f" % (d, b, v)); assert v > 2**.5
print("DONE")
