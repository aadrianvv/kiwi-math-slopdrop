"""Floating-point assembly of the constructions of PROOF.md (EVIDENCE ONLY, not part of any proof).
Builds the actual points, checks the dimensions used in every summand and all pairwise distances.
The special blocks (c-good blocks) are taken from ../pettysum-review/assemble.py (function special)."""
import numpy as np, sys, os; sys.dont_write_bytecode = True
from functools import lru_cache
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pettysum-review'))
from assemble import special, simplex
from kraw import search
S2 = np.sqrt(2); hh = lambda c: np.sqrt(1 - 1 / c)
def pd(X): return np.sqrt(np.maximum(((X[:, None] - X[None]) ** 2).sum(-1), 0))
def maxerr(E): i = np.triu_indices(len(E), 1); return abs(E[i] - 1).max()
def reduce(X):                                   # coordinates in the affine hull, origin = centre of the sphere
    n = len(X); M = X.mean(0); U, s, V = np.linalg.svd(X - M); r = int((s > 1e-9).sum()); Z = (X - M) @ V[:r].T
    if r: c = np.linalg.lstsq(2 * Z, (Z ** 2).sum(1) - 0, rcond=None)[0] if np.ptp((Z ** 2).sum(1)) > 1e-12 else np.zeros(r); Z = Z - 0 * c
    if r and np.ptp((Z ** 2).sum(1)) > 1e-10:    # sphere centre: solve |z|^2 - 2 z.c = const
        A = np.c_[2 * Z, np.ones(n)]; c = np.linalg.lstsq(A, (Z ** 2).sum(1), rcond=None)[0][:r]; Z = Z - c
    return Z
def diag(L):
    n = sum(len(a) for a in L); m = sum(a.shape[1] for a in L); R = np.zeros((n, m)); i = j = 0
    for a in L: R[i:i + len(a), j:j + a.shape[1]] = a; i += len(a); j += a.shape[1]
    return R
def join(blocks, w):                             # Lemma 1; blocks = [(x,y)], centred
    X = diag([x for x, y in blocks]); Z = []
    for k, (x, y) in enumerate(blocks):
        r2 = (x ** 2).sum(1); z = np.zeros((len(x), len(blocks))); z[:, k] = np.sqrt(w * w / 2 - r2); Z.append(z)
    return reduce(np.hstack([X, np.vstack(Z)])), diag([y for x, y in blocks])
def clusters(c, k): return join([(np.zeros((c, 0)), simplex(c))] * k, 1 - hh(c))
@lru_cache(None)
def balanced(A, B):
    r2 = 1 / S2 - .345; X = search((A - 1, B), A + B, ('eq', r2 * r2), 1, ok=lambda X: (X[0, :A - 1] ** 2).sum() < .118); return X[:, :A - 1], X[:, A - 1:]
def rad(P): return np.sqrt((P[0] ** 2).sum()) if P.shape[1] else 0.
def place(G, norm):                              # three groups at a triangle of the plane (R^2,norm)
    r = [(rad(x), rad(y)) for x, y in G]; l = lambda i, j: 1 - np.hypot(r[i][0], r[j][0]) - np.hypot(r[i][1], r[j][1])
    l01, l02, l12 = l(0, 1), l(0, 2), l(1, 2); m = 2 * max(l01, l02, l12) - l01 - l02 - l12; assert min(l01, l02, l12) > -1e-12 and m < 1e-12, (l01, l02, l12)
    u = np.array([1., 0]) / norm(np.array([1., 0])); f = lambda t: (lambda d: l02 * d / norm(d))(np.array([np.cos(t), np.sin(t)])); lo, hi = 0., np.pi
    for _ in range(80):
        mi = (lo + hi) / 2
        if norm(f(mi) - l01 * u) < l12: lo = mi
        else: hi = mi
    return [np.zeros(2), l01 * u, f((lo + hi) / 2)]
def check(G, norm, a, b):
    Z = place(G, norm); X = diag([x for x, y in G]); Y = diag([y for x, y in G]); P = np.vstack([np.tile(z, (len(x), 1)) for z, (x, y) in zip(Z, G)])
    assert X.shape[1] <= a and Y.shape[1] <= b and len(X) == a + b + 3, (X.shape, Y.shape, a, b)
    N = np.array([[norm(p - q) for q in P] for p in P]); return maxerr(N + pd(X) + pd(Y))
def groups_dominant(a, b):                       # section 5.3, b >= a+3, a >= 2
    A = a + 3; c = b // A + 1; be = b - (c - 1) * A; al = A - be; w = 1 - hh(c)
    b0, a0 = {2: (5, 0), 3: (3, 0), 4: (4, -1), 6: (6, -3)}.get(c, (3, 0) if c % 2 else (6, -3))
    one = (np.zeros((c, 0)), simplex(c)); T = lambda k: clusters(c + 1, k); half = lambda k: [T(k // 2), T(k - k // 2)]
    if be == 0: q = A // 3; return [clusters(c, k) for k in (q, (A - q) // 2, A - q - (A - q) // 2)]
    l, bp = divmod(be, b0)
    if bp == 0 and c > 2: l, bp = l - 1, b0
    alp = al - l * a0
    if bp and not ((l == 0 and al <= 3) or (l == 1 and alp == 1)):
        g = [[special(c)] * ((l + 1) // 2), [special(c)] * (l // 2)]
        if l == 0: g = [[one] * ((alp + 1) // 2), [one] * (alp // 2)]
        else:
            for _ in range(alp): min(g, key=len0(c)).append(one)
        return [join(g[0], w), join(g[1], w), T(bp)]
    if l == 0 or (l == 1 and alp == 1) or (c == 2 and bp == 0 and ((l == 1 and al <= 3) or (l == 2 and al == 1))):
        if al == 3 and be == 2: return [clusters(c, 1), clusters(c, 2), T(2)]
        return [clusters(c, al)] + half(be)
    g = [[], [], []]
    for _ in range(l): min(g, key=len0(c)).append(special(c))
    for _ in range(alp): min(g, key=len0(c)).append(one)
    return [join(x, w) for x in g]
def len0(c):
    w = 1 - hh(c); return lambda L: sum(1 / (1 - 2 * rad(x) ** 2 / w ** 2) for x, y in L)
def groups_near(a, b):
    if b == a + 2: k = (a + 2) // 2; return [clusters(2, k), clusters(2, a + 2 - k), (np.zeros((1, 0)), np.zeros((1, 0)))]
    d = a + 3 - b                                # b = a or a+1, a >= 12: d blocks D=(B+1,B) and i blocks (5,5)
    i = next(i for i in range(0 if d == 3 else 1, b) if 4 * d <= b - 5 * i <= 6 * d); s = b - 5 * i; D = [s // d + (k < s % d) for k in range(d)]
    g = [[balanced(B + 1, B)] for B in D] + [[] for _ in range(3 - d)]
    for _ in range(i): min(g, key=len).append(balanced(5, 5))
    return [join(x, 2 ** .5 * .345) for x in g]
NORMS = {'E2': lambda v: np.hypot(*v), 'l1': lambda v: abs(v).sum(), 'l4': lambda v: (v ** 4).sum() ** .25, 'hexagon': lambda v: max(abs(v[0]), abs(v[0] + v[1]), abs(v[1]))}
def thmA(p, dims):
    s0 = 2 ** (-1 / p); k = len(dims); z = [np.sqrt(s0 ** 2 - (1 - 1 / a) / 2) for a in dims]
    F = lambda j, t: (s0 ** 2 + 2 * z[j] * t + t * t) ** (p / 2) - t ** p
    def inv(j, v):
        lo, hi = 0., 1e3
        for _ in range(200):
            m = (lo + hi) / 2
            if F(j, m) < v: lo = m
            else: hi = m
        return lo
    lo, hi = .5, 1.
    for _ in range(200):
        v = (lo + hi) / 2
        if v + sum(inv(j, v) ** p for j in range(k)) < 1: lo = v
        else: hi = v
    N = sum(dims) + 1; E = np.zeros((N, N)); i = 0
    for j, a in enumerate(dims): X = np.zeros((N, a)); X[i:i + a, :a - 1] = simplex(a) if a > 1 else np.zeros((1, 0)); X[i:i + a, -1] = z[j]; X[-1, -1] = -inv(j, lo); i += a; E += pd(X) ** p
    return maxerr(E ** (1 / p))
def star(m, b):
    if b < m: return 0.
    N = m + b + 1
    for c in range(2, N):
        for s in range(m, 2 * m):
            c0 = N - s * c; w = 1 - hh(c)
            if 1 <= c0 <= 2 / w ** 2:
                Y = diag([simplex(c)] * s + [simplex(c0) if c0 > 1 else np.zeros((1, 0))]); lam = [w / 2] * s + [1 - w / 2 - np.sqrt((hh(c) ** 2 + 1 - 1 / c0) / 2)]
                P = np.vstack([np.tile(l * np.eye(m)[i // 2] * (-1) ** i, (n, 1)) for i, (l, n) in enumerate(zip(lam, [c] * s + [c0]))])
                assert Y.shape[1] <= b and lam[-1] > -1e-12; return maxerr(pd(Y) + abs(P[:, None] - P[None]).sum(-1))
    raise AssertionError((m, b))
if __name__ == '__main__':
    print('Theorem A: worst error %.1e' % max(thmA(p, d) for p in (2, 2.5, 3, 4.5, 7) for d in ((1, 1), (3, 5), (2, 9, 4), (1, 1, 1, 6), (6, 6, 6, 6))))
    print('Theorem B(ii): worst error %.1e' % max(star(m, b) for m in range(1, 9) for b in range(1, 70)))
    w = 0; n = 0
    for a in list(range(2, 16)) + [23, 31]:
        for b in list(range(a + 2, 5 * a + 16)) + [7 * a + 25, 11 * a + 40]:
            G = groups_near(a, b) if b == a + 2 else groups_dominant(a, b)
            for nm in (('l1', 'hexagon') if (a + b) % 2 else ('E2', 'l4')): w = max(w, check(G, NORMS[nm], a, b)); n += 1
    print('Theorem C, b >= a+2: %d cases, worst error %.1e' % (n, w)); w = 0; n = 0
    for a in range(12, 31):
        for b in (a, a + 1): w = max(w, check(groups_near(a, b), NORMS['l1' if a % 2 else 'hexagon'], a, b)); n += 1
    print('Theorem C, b = a, a+1 (12 <= a <= 30): %d cases, worst error %.1e' % (n, w))
