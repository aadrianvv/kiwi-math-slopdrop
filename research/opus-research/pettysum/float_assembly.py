"""Floating-point end-to-end test (NOT part of the proof): builds the a+b+1 points of PROOF.md for given
(a,b), and checks the numerical ranks in both factors and all l_1-sum distances.
Usage: python float_assembly.py [amax]"""
import sys, numpy as np
from scipy.optimize import brentq
from functools import lru_cache
h = lambda c: np.sqrt(1 - 1 / c)
def embed(D2, tol=1e-7):                      # points (rows) from squared distances, exact numerical rank
    n = len(D2); P = np.eye(n) - 1 / n; w, V = np.linalg.eigh(-P @ D2 @ P / 2)
    assert w.min() > -1e-9, w.min(); k = w > tol
    return V[:, k] * np.sqrt(w[k])
def simplex(k): return embed(1. - np.eye(k)) if k > 1 else np.zeros((1, 0))
def recentre(Y):                              # move circumcentre (in the affine span) to 0; return radius
    if Y.shape[1] == 0: return Y, 0.
    z = np.linalg.lstsq(2 * (Y[1:] - Y[0]), (Y[1:]**2).sum(1) - (Y[0]**2).sum(), rcond=None)[0]
    Y = Y - z; r = np.sqrt((Y**2).sum(1)); assert np.ptp(r) < 1e-7, np.ptp(r); return Y, r.mean()
def from_x(X):
    d = np.sqrt(np.maximum(((X[:, None] - X[None])**2).sum(-1), 0)); D2 = (1 - d)**2; np.fill_diagonal(D2, 0)
    Y, s = recentre(embed(D2)); return X, Y, s
@lru_cache(None)
def block(c):
    """special block: (X, Y) with y-radius s_c = h(c)/sqrt2; returns also (alpha0, beta0)"""
    if c == 2:
        phi, R = 0.795250606851880998, 0.189259192425332149; X = []
        for l in range(5):
            e = -0.2 * np.ones(5); e[l] += 1; e *= np.sqrt(5) / 2; f = np.zeros(5)
            for t, sg in ((1, 1), (4, 1), (2, -1), (3, -1)): f[(l + t) % 5] = sg / 2
            X += [e, np.cos(phi) * e + np.sin(phi) * f, np.cos(phi) * e - np.sin(phi) * f]
        B = np.linalg.svd(np.ones((1, 5)))[2][1:]; X = R * np.array(X) @ B.T
        a0, b0 = 0, 5
    else:
        if c in (3, 4, 6): m, q = 2 * c, 1
        else: m, q = 3, (c + 2) // 2
        n = 2 * m * q
        def pts(th, R):
            t = np.array([2 * np.pi * l / m + s * th for l in range(m) for s in (1, -1)])
            return np.repeat(R * np.c_[np.cos(t), np.sin(t)], q, axis=0)
        def top(th, R):                       # largest eigenvalue of squared y-distances in character 1
            X = pts(th, R); d = np.sqrt(np.maximum(((X[:, None] - X[None])**2).sum(-1), 0)); D2 = (1 - d)**2
            np.fill_diagonal(D2, 0); u = np.exp(2j * np.pi * np.arange(m) / m)
            U = np.zeros((n, 2), complex)
            for l in range(m):
                for s in (0, 1): U[(2 * l + s) * q:(2 * l + s + 1) * q, s] = u[l] / np.sqrt(m * q)
            return np.linalg.eigvalsh(U.conj().T @ D2 @ U)[-1], D2
        def Rof(th): return brentq(lambda R: top(th, R)[0], 1e-6, 2 / n if q > 1 else 1.6 / n, xtol=1e-15)
        g = lambda th: top(th, Rof(th))[1].sum() / n**2 - (1 - 1 / c)
        lo, hi = 0, np.pi / (2 * m)
        th = lo if abs(g(lo)) < 1e-13 else brentq(g, lo, hi, xtol=1e-15); X = pts(th, Rof(th))
        b0 = n - 3 * c; a0 = 3 - b0
    X, Y, s = from_x(X)
    assert abs(s - h(c) / np.sqrt(2)) < 1e-7 and X.shape[1] + Y.shape[1] == len(X) - 1
    assert X.shape[1] + 1 == a0 + b0 and Y.shape[1] == (c - 1) * a0 + c * b0
    return X, Y, a0, b0
def join(blocks, s):
    """Lemma 1. blocks: list of (X,Y) with common y-radius s."""
    w = 1 - np.sqrt(2) * s; k = len(blocks); A = sum(B[0].shape[1] for B in blocks); Bd = sum(B[1].shape[1] for B in blocks)
    XX, YY, i, j = [], [], 0, 0
    for t, (X, Y) in enumerate(blocks):
        n = len(X); r2 = (X**2).sum(1).max(); x = np.zeros((n, A + k)); y = np.zeros((n, Bd))
        x[:, i:i + X.shape[1]] = X; x[:, A + t] = np.sqrt(w * w / 2 - r2); y[:, j:j + Y.shape[1]] = Y
        i += X.shape[1]; j += Y.shape[1]; XX.append(x); YY.append(y)
    X = np.vstack(XX); X = X - X.mean(0); u, sv, vt = np.linalg.svd(X, full_matrices=False)
    X = X @ vt[sv > 1e-9].T; return recentre(X)[0], np.vstack(YY)
def build(a, b):
    A = a + 1; c = b // A + 1; beta = b - (c - 1) * A; alpha = A - beta; assert alpha >= 1
    l = 0
    if beta > 4 and c >= 2:
        _, _, a0, b0 = block(c); l, beta = divmod(beta, b0); alpha -= l * a0
    cl = lambda k: (np.zeros((k, 0)), simplex(k)); rad = lambda k: h(k) / np.sqrt(2)
    X1, Y1 = join([cl(c)] * alpha + ([block(c)[:2]] * l if l else []), rad(c))
    if beta == 0: return X1, Y1
    X2, Y2 = join([cl(c + 1)] * beta, rad(c + 1))
    r1 = (X1**2).sum(1).max(); r2 = (X2**2).sum(1).max(); g = 1 - np.sqrt(rad(c)**2 + rad(c + 1)**2)
    z2 = g * g - r1 - r2; assert z2 >= 0, (a, b, z2)
    n1, n2 = len(X1), len(X2); O = np.zeros
    X = np.block([[X1, O((n1, X2.shape[1])), O((n1, 1))], [O((n2, X1.shape[1])), X2, np.full((n2, 1), np.sqrt(z2))]])
    Y = np.block([[Y1, O((n1, Y2.shape[1]))], [O((n2, Y1.shape[1])), Y2]]); return X, Y
def check(a, b):
    X, Y = build(a, b); assert X.shape == (a + b + 1, a) and Y.shape == (a + b + 1, b), (a, b, X.shape, Y.shape)
    G = lambda Z: np.sqrt(np.maximum(((Z**2).sum(1)[:, None] + (Z**2).sum(1)[None] - 2 * Z @ Z.T), 0))
    E = G(X) + G(Y); i, j = np.triu_indices(len(E), 1); return abs(E[i, j] - 1).max()
if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12; worst = 0; cnt = 0
    for a in range(1, N + 1):
        for b in range(a, 7 * a + 12): worst = max(worst, check(a, b)); cnt += 1
    print('all a<=%d, a<=b<7a+12: %d pairs, worst distance error %.1e' % (N, cnt, worst))
    for ab in ((28, 40), (29, 39), (29, 44), (30, 47), (28, 28), (40, 41), (40, 100), (60, 89), (50, 420), (20, 239), (45, 135)):
        print(ab, '%.1e' % check(*ab))
