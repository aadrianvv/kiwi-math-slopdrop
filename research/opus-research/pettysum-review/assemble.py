"""Referee's independent floating-point assembly (written from the text of PROOF.md, not from float_assembly.py).
Coordinates live in EXACTLY a and b columns by construction; the x-reduction and y-embedding print the size of what is discarded."""
import numpy as np, sys
from functools import lru_cache
rad = lambda c: np.sqrt((1 - 1 / c) / 2)
drop = [0.0]
def cut(G, k):               # points in exactly R^k from a Gram matrix; record discarded eigenvalues
    w, V = np.linalg.eigh(G); n = len(G)
    if k < n: drop[0] = max(drop[0], abs(w[:n - k]).max())
    assert k == 0 or w[n - k] > 1e-7, w[n - k]
    return V[:, n - k:] * np.sqrt(w[n - k:])
def simplex(c): return cut(.5 * (np.eye(c) - 1 / c), c - 1)
def dist(X):
    from scipy.spatial.distance import cdist
    return cdist(X, X)
@lru_cache(None)
def special(c):
    """returns X,Y; solve for theta, R by bisection straight from the full matrix D"""
    s2 = (1 - 1 / c) / 2
    if c == 2:
        from scipy.optimize import fsolve
        chi = [0, 1, -1, -1, 1]; u = np.sqrt(5) / 2 * (np.eye(5) - .2); f = np.array([[chi[(t - l) % 5] / 2 for t in range(5)] for l in range(5)])
        def mk(v): return v[1] * np.vstack([u, np.cos(v[0]) * u + np.sin(v[0]) * f, np.cos(v[0]) * u - np.sin(v[0]) * f])
        def eq(v):
            D = (1 - dist(mk(v)))**2; np.fill_diagonal(D, 0); P = np.eye(15) - 1 / 15
            e = np.linalg.solve(D, np.ones(15)); return [np.linalg.eigvalsh(P @ D @ P + np.ones((15, 15)) * -1)[-1], e.sum() - 2]
        v = fsolve(eq, (.795, .1892), xtol=1e-14); X = mk(v); D = (1 - dist(X))**2; np.fill_diagonal(D, 0)
        e = np.linalg.solve(D, np.ones(15)); X = X @ np.linalg.svd(np.ones((1, 5)))[2][1:].T
        L = np.eye(15) - np.outer(np.ones(15), e / e.sum()); Y = cut(-L @ D @ L.T / 2, 10)
    else:
        m, q = (2 * c, 1) if c in (3, 4, 6) else (3, (c + 1) // 2 if c % 2 else (c + 2) // 2); n = 2 * m * q
        def conf(t, R):
            an = np.concatenate([np.repeat(2 * np.pi * l / m + e * t, q) for l in range(m) for e in (1, -1)])
            X = R * np.c_[np.cos(an), np.sin(an)]; D = (1 - dist(X))**2; np.fill_diagonal(D, 0); return X, D
        P = np.eye(n) - 1 / n; J = np.ones((n, n))
        top = lambda t, R: np.linalg.eigvalsh(P @ conf(t, R)[1] @ P - J)[-1]
        def bis(g, lo, hi):
            a = g(lo); assert a * g(hi) <= 1e-13, (c, a, g(hi))
            for _ in range(60):
                mi = (lo + hi) / 2
                if g(mi) * a > 0: lo = mi
                else: hi = mi
            return (lo + hi) / 2
        Rt = lambda t: bis(lambda R: top(t, R), 1e-5, (1 / (3 * q) if q > 1 else 1.5 / n))
        t = bis(lambda t: conf(t, Rt(t))[1].sum() / n**2 - 2 * s2, 0, np.pi / (2 * m)); X, D = conf(t, Rt(t)); Y = cut(-P @ D @ P / 2, n - 3)
    assert abs(np.linalg.norm(Y, axis=1) - np.sqrt(s2)).max() < 1e-7
    r = np.linalg.norm(X, axis=1); assert np.ptp(r) < 1e-12 and r[0] <= (1 - np.sqrt(1 - 1 / c)) / np.sqrt(2)
    return X, Y
def direct(blks):
    n = sum(len(x) for x, y in blks); X = np.zeros((n, sum(x.shape[1] for x, y in blks))); Y = np.zeros((n, sum(y.shape[1] for x, y in blks))); lab = np.zeros(n, int)
    i = p = q = 0
    for k, (x, y) in enumerate(blks):
        m = len(x); X[i:i + m, p:p + x.shape[1]] = x; Y[i:i + m, q:q + y.shape[1]] = y; lab[i:i + m] = k; i += m; p += x.shape[1]; q += y.shape[1]
    return X, Y, lab
def check(a, b):
    if a == b: c, al, be = 2, a, 0
    else: c = b // (a + 1) + 1; be = b - (c - 1) * (a + 1); al = a + 1 - be
    b0 = {2: 5, 3: 3, 4: 4, 6: 6}.get(c, 3 if c % 2 else 6); a0 = {2: 0, 3: 0, 4: -1, 6: -3}.get(c, 0 if c % 2 else -3)
    l, bp = divmod(be, b0) if a != b else (0, 0)
    sp = [special(c)] * l if l else []
    if l: assert (sp[0][0].shape[1] + 1, sp[0][1].shape[1]) == (a0 + b0, a0 * (c - 1) + b0 * c)
    cl = lambda k: (np.zeros((k, 0)), simplex(k)); g = [cl(c)] * (al - l * a0) + sp; k = len(g)
    X, Y, lab = direct(g); w = 1 - np.sqrt(1 - 1 / c); r2 = (X**2).sum(1); Z = np.zeros((len(X), k)); Z[np.arange(len(X)), lab] = np.sqrt(w * w / 2 - r2)
    X = np.hstack([X, Z]); cen = Z.max(0) / 1.
    # centre of sphere inside the affine hull: foot of perpendicular from 0 to aff(zeta_i e_i)
    foot = (1 / cen) / (1 / cen**2).sum(); X[:, -k:] -= foot
    if a == b:
        X = np.vstack([np.hstack([X, np.zeros((len(X), 1))]), np.zeros((1, X.shape[1] + 1))]); X[-1, -1] = np.sqrt(.25 - (X[0]**2).sum()); Y = np.vstack([Y, np.zeros((1, Y.shape[1]))])
    elif bp:
        w1 = 1 - np.sqrt(1 - 1 / (c + 1)); X2, Y2, lab2 = direct([cl(c + 1)] * bp); X2 = (np.eye(bp) - 1 / bp)[lab2] * w1 / np.sqrt(2)
        G = 1 - np.sqrt(rad(c)**2 + rad(c + 1)**2); z2 = G * G - (X[0]**2).sum() - (X2[0]**2).sum(); assert z2 >= 0
        n1, n2 = len(X), len(X2); O = np.zeros
        X = np.block([[X, O((n1, bp)), O((n1, 1))], [O((n2, X.shape[1])), X2, np.full((n2, 1), np.sqrt(z2))]]); Y = np.block([[Y, O((n1, Y2.shape[1]))], [O((n2, Y.shape[1])), Y2]])
    assert len(X) == a + b + 1 and Y.shape[1] == b, (Y.shape, a, b)
    X = X - X.mean(0); U, s, V = np.linalg.svd(X, full_matrices=False); assert s[a - 1] > 1e-6 and (len(s) == a or s[a] < 1e-9), (a, b, s[a - 1:a + 2]); X = X @ V[:a].T
    ry = np.linalg.matrix_rank(Y - Y.mean(0), 1e-6)
    E = dist(X) + dist(Y); iu = np.triu_indices(len(E), 1); return abs(E[iu] - 1).max(), l, bp, ry
if __name__ == '__main__':
    wst = 0; n = 0; seen = set()
    for a in range(1, 19):
        for b in list(range(a, 5 * a + 8)) + [9 * a + 4, 13 * a + 11]:
            e, l, bp, ry = check(a, b); wst = max(wst, e); n += 1; seen.add((min(b // (a + 1) + 1, 12) if a != b else 0, l > 0, bp)); assert ry <= b
    print(n, 'pairs, worst error %.1e, discarded eigenvalue %.1e' % (wst, drop[0])); print('cases (c,special used,leftovers):', sorted(seen))
    for ab in ((28, 40), (29, 39), (29, 40), (30, 44), (57, 85), (28, 28), (45, 46), (31, 31 * 3 + 20), (25, 180), (12, 400)): print(ab, check(*ab))
    # every special block c = 2..40, used together with 1 c-cluster and the maximal number of leftover (c+1)-clusters
    w = 0; mx = 0
    for c in range(2, 41):
        X, Y = special(c); mx = max(mx, np.linalg.norm(X[0]) * np.sqrt(2) / (1 - np.sqrt(1 - 1 / c)))
        b0 = {2: 5, 3: 3, 4: 4, 6: 6}.get(c, 3 if c % 2 else 6); be = 2 * b0 - 1; a = be; e, l, bp, ry = check(a, (c - 1) * (a + 1) + be); assert (l, bp, ry) == (1, b0 - 1, (c - 1) * (a + 1) + be); w = max(w, e)
    print('special blocks c=2..40: worst error %.1e, max r/bound %.4f, discarded %.1e' % (w, mx, drop[0]))
