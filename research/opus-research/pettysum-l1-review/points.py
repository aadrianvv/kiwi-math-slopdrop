"""Independent floating check of Theorems 1 and 2 (referee code).
Usage: points.py   -- solves beta v + H(v) = 1 with v >= 0 by projected iteration + Newton,
builds the d+1 points in R^{a_1} x ... x R^{a_k} in real coordinates, measures all distances in the l_p sum."""
import numpy as np, sys
from scipy.optimize import brentq
rng = np.random.default_rng(7)

def sets(n, a):
    """random symmetric partition of {1..n-1} into sizes a (at most one odd, iff n even)"""
    pairs = [(m, n-m) for m in range(1, (n+1)//2)]; rng.shuffle(pairs)
    pairs = [tuple(map(int, q)) for q in pairs]; S = []
    for x in a:
        s = [n//2] if x % 2 else []
        while len(s) < x: s += pairs.pop()
        S.append(sorted(s))
    assert not pairs and sorted(sum(S, [])) == list(range(1, n))
    return S

def fsum(n, S, v, beta):
    """sum_j f_j(m) by inverse DFT of V_j - V_j(1-phi_j)^beta (no series used)"""
    out = np.zeros(n)
    for s in S:
        V = v[s].sum()
        if V <= 0: continue
        w = np.zeros(n); w[s] = v[s]
        phi = np.fft.fft(w).real/V
        y = 1-phi; y[y < 1e-12] = 0          # 1-phi vanishes exactly where all chi_m = 1; avoid sqrt of rounding noise
        out += np.fft.ifft(V - V*y**beta).real
    return out

def solve(n, S, beta):
    v = np.zeros(n); v[1:] = 1
    for it in range(20000):
        r = 1 - fsum(n, S, v, beta); r[0] = 0
        new = np.maximum(0, v + 0.7*r/beta); new[0] = 0
        if np.abs(new-v).max() < 1e-14: break
        v = new
    # Newton polish on orbits
    reps = list(range(1, n//2+1))
    def F(x):
        w = np.zeros(n)
        for i, m in enumerate(reps): w[m] = w[n-m] = x[i]
        return fsum(n, S, w, beta)[reps] - 1
    x = v[reps]
    if x.min() > 1e-9:
        for _ in range(3):
            f0 = F(x); h = 1e-7
            Jm = np.array([(F(x+h*e)-F(x-h*e))/(2*h) for e in np.eye(len(x))]).T
            x = x - np.linalg.solve(Jm, f0)
    for i, m in enumerate(reps): v[m] = v[n-m] = x[i]
    return v

def coords(n, S, v, beta, a):
    X = []
    for s, x in zip(S, a):
        V = v[s].sum(); al = (V/n)**(1/beta) if V > 0 else 0; C = []
        for m in s:
            nu = v[m]/V if V > 0 else 0
            t = 2*np.pi*m*np.arange(n)/n
            if 2*m == n: C.append(np.sqrt(al*nu/2)*np.cos(t))
            elif m < n-m: C += [np.sqrt(al*nu)*np.cos(t), np.sqrt(al*nu)*np.sin(t)]
        X.append(np.array(C).T if C else np.zeros((n, 0))); assert X[-1].shape == (n, x)
    return X

def dists(X, p):
    N = len(X[0]); D = np.zeros((N, N))
    for Y in X: D += np.sqrt(((Y[:, None]-Y[None])**2).sum(-1))**p
    return D[np.triu_indices(N, 1)]**(1/p)

def small_p(a, p):
    beta = p/2; d = sum(a); odd = [i for i, x in enumerate(a) if x % 2]; assert len(odd) <= 2
    b = list(a); extra = None
    if len(odd) == 2: extra = odd[0]; b[extra] -= 1
    n = sum(b)+1; S = sets(n, b); v = solve(n, S, beta); X = coords(n, S, v, beta, b)
    if extra is not None:
        rest = sum(2**(-beta)*v[s].sum()/n for j, s in enumerate(S) if j != extra)
        r2 = (X[extra][0]**2).sum()
        assert rest + r2**beta <= 1+1e-12
        z = brentq(lambda z: rest+(r2+z*z)**beta-1, 0, 3, xtol=1e-15)
        X = [np.vstack([np.hstack([Y, np.zeros((n, 1))]), np.r_[np.zeros(Y.shape[1]), z]]) if j == extra
             else np.vstack([Y, np.zeros(Y.shape[1])]) for j, Y in enumerate(X)]
    assert [Y.shape for Y in X] == [(d+1, x) for x in a]
    return X, v[1:].min(), v[1:].max()

def simplex(m, s):
    """m points in R^m, mutual distance 1, norm s, and the unit vector to the centre"""
    e = np.ones(m)/np.sqrt(m); Y = np.eye(m)/np.sqrt(2); c = Y.mean(0)
    z = np.sqrt(s*s - ((Y[0]-c)**2).sum()); return Y-c+z*e, e, z

def large_p(a, p):
    s = 2**(-1/p); k = len(a); rows = [[] for _ in a]; es = []; zs = []
    for j, m in enumerate(a):
        Y, e, z = simplex(m, s); es.append(e); zs.append(z)
        for i, mm in enumerate(a): rows[i].append(Y if i == j else np.zeros((m, mm)))
    F = lambda z, t: (s*s+2*z*t+t*t)**(p/2)-t**p
    inv = lambda z, u: 0.0 if u <= .5 else brentq(lambda t: F(z, t)-u, 0, 1e3, xtol=1e-15)
    u = brentq(lambda u: u+sum(inv(z, u)**p for z in zs)-1, .5, 1, xtol=1e-15)
    return [np.vstack(r+[-inv(z, u)*e[None]]) for r, e, z in zip(rows, es, zs)]

if __name__ == '__main__':
    worst = 0
    cases = [((1,1),1),((1,2),1),((3,3),1),((2,5),1.3),((4,7),1.9),((1,9),1),((7,7),1),((6,11),1),((1,1),1.5),((13,20),1.01),((1,40),1),
             ((2,2,3),4/3),((1,1,4),4/3),((3,5,4),1.6),((2,2,2,2),1.5),((3,3),2.5),((2,2),10),((1,1),3),((1,6),2),((3,4,5,1),7),((2,3,3),2)]
    cases += [((a, b), p) for a in range(1, 11) for b in range(a, 13) for p in (1, 1.2, 1.7)]
    for i, (a, p) in enumerate(cases):
        if p < 2: X, lo, hi = small_p(a, p)
        else: X, lo, hi = large_p(a, p), None, None
        D = dists(X, p); err = np.abs(D-1).max(); worst = max(worst, err)
        assert len(X[0]) == sum(a)+1
        if i < 21: print(a, round(p, 4), 'points', len(X[0]), 'max |dist-1| = %.1e' % err, 'v in', lo, hi, flush=True)
    print('cases', len(cases), 'worst', worst)
