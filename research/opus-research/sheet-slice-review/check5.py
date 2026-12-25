"""Independent check of (5) and of the moment bounds (3) in Lemma 3 (floating point, exploration only).
D_i is a white-noise integral; its integrand is represented on cells (strip in x) x (interval in y), so every
covariance is an explicit sum of squares/products with no cancellation of large numbers.
All times/strips measured in units of r near the parent times. Case Z: l=1, Y: l=2."""
import sys, numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(20261)
def cov(par, j, s, r, h1, K1, h2, K2):
    """par: p x l parent times; K1,K2: (p+1) x l offsets (units r). returns Cov/r of (D(z'),D(z''))"""
    p, l = par.shape; pi = list(range(p)) + [j]; sg = [-1., 1.] if l == 2 else [1.]
    # y-breakpoints as (macro time, micro offset) pairs so that lengths are computed without cancellation
    pts = [(0., 0.)] + [(par[pi[i], c], o) for i in range(p+1) for c in range(l) for o in (0., K1[i, c], K2[i, c])]
    pts = sorted(set(pts))
    lens = np.array([(b[0]-a[0]) + r*(b[1]-a[1]) for a, b in zip(pts, pts[1:])])
    def ind(t, o):  # indicator of (0, t+r o] on the cells
        return np.array([1. if (b[0], b[1]) <= (t, o) else 0. for b in pts[1:]])
    def G(K):       # integrand for x > s, and the parent part
        full = np.array([sum((sg[c] if l == 2 else 1.)*ind(par[pi[i], c], K[i, c]) for c in range(l)) for i in range(p+1)])
        base = np.array([sum((sg[c] if l == 2 else 1.)*ind(par[pi[i], c], 0.) for c in range(l)) for i in range(p+1)])
        return full, full-base
    F1, L1 = G(K1); F2, L2 = G(K2)
    lo = min(h1, h2); Z = np.zeros_like(F1)
    # strips: (0,s] weight s ; (s, s+r lo] weight r lo ; between weight r|h1-h2|
    A = np.vstack([L1, L2]); B = np.vstack([F1, F2])
    C = np.vstack([F1 if h1 > h2 else Z, F2 if h2 > h1 else Z])
    w = lens
    return (s*(A*w)@A.T + r*lo*(B*w)@B.T + r*abs(h1-h2)*(C*w)@C.T)/r
def form(p, j, dh, dK):
    H = np.diag(dK.sum(1)); v = np.zeros((p+1, p+1))
    for i in range(p):
        if i != j: v[i, i] = 1
    v[j, j] = v[p, p] = v[j, p] = v[p, j] = 1
    return H + dh*v
def ratio(par, j, s, r, h1, K1, h2, K2):
    p = len(par); C = cov(par, j, s, r, h1, K1, h2, K2); n = p+1
    S = C[n:, n:] - C[n:, :n]@np.linalg.solve(C[:n, :n], C[:n, n:])
    H = form(p, j, abs(h1-h2), np.abs(K1-K2)); d = 1/np.sqrt(np.diag(H))
    Li = np.linalg.inv(np.linalg.cholesky(H*np.outer(d, d))); 
    return np.linalg.eigvalsh(Li@(S*np.outer(d, d))@Li.T)[0]
PAR = {(1, 1): [[1.]], (2, 1): [[1.], [1.7]], (3, 1): [[.6], [1.], [1.7]],
       (1, 2): [[1., 1.8]], (2, 2): [[1., 1.8], [1.4, 2.3]]}
def offs(p, l, u): return np.array([[1. if i < p else 4.]*l for i in range(p+1)]) + u
def worst(p, l, r, n):
    par = np.array(PAR[p, l]); best = 9.; m = (p+1)*l
    def f(x):  # x in R^{2+2m}: first point uniform, second = first + signed log-scale displacement
        u = .5+.5*np.sin(x[:1+m]); e = 10**(-3+3*(.5+.5*np.sin(x[1+m:2+2*m]))); 
        s2 = np.sign(x[2+2*m:]) ; w = u + np.where(s2 > 0, 1, -1)*e; w = np.where((w < 0) | (w > 1), u-np.where(s2 > 0, 1, -1)*e, w)
        w = np.clip(w, 0, 1); e2 = np.abs(w-u)
        if e2.min() < 1e-6: return 9.
        return ratio(par, 0, 1., r, 1+u[0], offs(p, l, u[1:].reshape(p+1, l)), 1+w[0], offs(p, l, w[1:].reshape(p+1, l)))
    X = [rng.uniform(-3, 3, 3*(1+m)) for _ in range(n)]; v = [f(x) for x in X]
    for k in np.argsort(v)[:2]:
        best = min(best, minimize(f, X[k], method='Nelder-Mead', options=dict(maxfev=500)).fun, v[k])
    return best
def moments(p, l, r, n):
    """Monte Carlo for E N^2 /(E N)^2 with psi_n -> delta; heavy (log) tail tamed by log-scale sampling of |h1-h2|."""
    par = np.array(PAR[p, l]); a = []; b = []; N = p+1
    for _ in range(n):
        u = rng.random(1+N*l); e = rng.random(1+N*l)**4; sg = rng.choice([-1, 1], 1+N*l); w = u+sg*e
        jac = np.prod(2*4*e**.75)                # density of e is e^{-3/4}/4 ; sign prob 1/2
        C1 = cov(par, 0, 1., r, 1+u[0], offs(p, l, u[1:].reshape(N, l)), 1+u[0], offs(p, l, u[1:].reshape(N, l)))
        a.append(np.linalg.det(C1[:N, :N])**(-l))
        if (w < 0).any() or (w > 1).any(): b.append(0.); continue
        C = cov(par, 0, 1., r, 1+u[0], offs(p, l, u[1:].reshape(N, l)), 1+w[0], offs(p, l, w[1:].reshape(N, l)))
        b.append(jac*np.linalg.det(C)**(-l))
    a, b = np.array(a), np.array(b)
    return b.mean()/a.mean()**2, b.std()/len(b)**.5/a.mean()**2
if __name__ == '__main__':
    for (p, l) in PAR:
        for r in (1e-2, 1e-5):
            print(f'{"ZY"[l-1]} p={p} r={r:g}: min generalised eigenvalue of (5) {worst(p, l, r, 1500):.3f}', flush=True)
    for (p, l) in ((1, 1), (2, 1), (1, 2)):
        for r in (1e-2, 1e-5):
            m, e = moments(p, l, r, 25000); print(f'{"ZY"[l-1]} p={p} r={r:g}: E N^2/(E N)^2 ~ {m:.2f} +- {e:.2f}', flush=True)
