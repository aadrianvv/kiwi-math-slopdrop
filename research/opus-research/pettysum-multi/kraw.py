"""Shared tools: numerical search (floating point) and a rigorous Krawczyk certificate (ball arithmetic, python-flint)
for point sets in E^{d_1} + ... + E^{d_k} (l_1 sum) with all pairwise distances 1 and optional sphere conditions.

System: unknown coordinates z in R^{N d}.  Equations
  (P) sum_j |z_p^j - z_q^j| = 1                 for all pairs p<q,
  (S) |z_p^j|^2 = rad[j]                        for all p, if rad[j] is a number (given squared radius, an arb),
  (E) |z_p^j|^2 = |z_1^j|^2                     for p>1,   if rad[j] == 'eq',
  nothing for factor j                          if rad[j] is None.
certify(): the search result is rounded to doubles and taken as an exact centre.  As many columns as there are equations are
chosen as variables, all other coordinates are fixed at the (exact) centre, and the Krawczyk operator for the square system is
shown to map the box of radius RHO strictly into itself; so the system has an exact zero in the box."""
import numpy as np
from scipy.linalg import qr
from flint import arb, arb_mat, ctx
ctx.prec = 106
RHO = arb(2) ** -30

def layout(dims, N):
    cs = np.concatenate([[0], np.cumsum(dims)]).astype(int); I, J = np.triu_indices(N, 1)
    return cs, I, J

def FJ_float(X, dims, rad):
    N = len(X); cs, I, J = layout(dims, N); m = len(I); K = np.arange(m); d = cs[-1]
    F = [-np.ones(m)]; Js = [np.zeros((m, N, d))]
    for j in range(len(dims)):
        s = slice(cs[j], cs[j + 1]); D = X[I, s] - X[J, s]; n = np.sqrt((D ** 2).sum(1) + 1e-30); F[0] += n
        g = D / n[:, None]; Js[0][K, I, s] += g; Js[0][K, J, s] -= g
        if rad[j] is None: continue
        sq = (X[:, s] ** 2).sum(1); eq = isinstance(rad[j], str); G = np.zeros((N, N, d))
        for i in range(N):
            G[i, i, s] += 2 * X[i, s]
            if eq: G[i, 0, s] -= 2 * X[0, s]
        F.append(sq - (sq[0] if eq else float(rad[j]))); Js.append(G)
        if eq: F[-1] = F[-1][1:]; Js[-1] = G[1:]
    return np.concatenate(F), np.concatenate(Js).reshape(-1, N * d)

def search(dims, N, rad, seed, tries=60, start=.5, ok=None, steps=300):
    """damped Gauss-Newton with minimum-norm steps from random starts (not rigorous)"""
    rng = np.random.default_rng(seed); cs = np.concatenate([[0], np.cumsum(dims)]).astype(int)
    for _ in range(tries):
        X = rng.normal(size=(N, cs[-1])) * .7 / np.sqrt(cs[-1])
        F, J = FJ_float(X, dims, rad); f = np.linalg.norm(F); lam = 1e-1
        for _it in range(steps):
            H = J @ J.T; dx = -J.T @ np.linalg.solve(H + lam * np.eye(len(F)), F)
            Y = X + dx.reshape(X.shape); F2, J2 = FJ_float(Y, dims, rad); f2 = np.linalg.norm(F2)
            if f2 < f: X, F, J, f = Y, F2, J2, f2; lam = max(lam / 5, 1e-14)
            else: lam *= 4
            if f < 1e-13 or lam > 1e8: break
        if f < 1e-12 and (ok is None or ok(X)):
            if np.linalg.svd(J, compute_uv=False)[-1] > 1e-3: return X
    return None

def certify(X0, dims, rad):
    """returns (True, box) with box[p][l] arb enclosing an exact solution, or (False, None)"""
    N = len(X0); cs, I, J = layout(dims, N); d = int(cs[-1]); k = len(dims)
    _, JF = FJ_float(X0, dims, rad); M = JF.shape[0]
    cols = np.sort(qr(JF, pivoting=True, mode='r')[1][:M]); C = np.linalg.inv(JF[:, cols]); pos = {int(c): i for i, c in enumerate(cols)}
    def system(box, jac):
        F = []; Jm = [] if jac else None
        def newrow(): return [arb(0)] * M
        def add(row, p, l, v):
            i = pos.get(p * d + l)
            if i is not None: row[i] = row[i] + v
        for a, b in zip(I.tolist(), J.tolist()):
            tot = arb(-1); row = newrow() if jac else None
            for j in range(k):
                D = [box[a][l] - box[b][l] for l in range(cs[j], cs[j + 1])]; n2 = sum((x * x for x in D), arb(0))
                if not n2 > 0: return None, None        # the norm of this difference must stay away from 0
                n = n2.sqrt(); tot += n
                if jac:
                    for l, x in zip(range(cs[j], cs[j + 1]), D): g = x / n; add(row, a, l, g); add(row, b, l, -g)
            F.append(tot); jac and Jm.append(row)
        for j in range(k):
            if rad[j] is None: continue
            eq = isinstance(rad[j], str); rg = range(cs[j], cs[j + 1])
            for p in range(1 if eq else 0, N):
                v = sum((box[p][l] * box[p][l] for l in rg), arb(0)); row = newrow() if jac else None
                v -= sum((box[0][l] * box[0][l] for l in rg), arb(0)) if eq else rad[j]
                if jac:
                    for l in rg:
                        add(row, p, l, 2 * box[p][l])
                        if eq: add(row, 0, l, -2 * box[0][l])
                F.append(v); jac and Jm.append(row)
        return F, Jm
    mid = [[arb(float(X0[p, l])) for l in range(d)] for p in range(N)]
    box = [[mid[p][l] + (RHO * arb(0, 1) if p * d + l in pos else 0) for l in range(d)] for p in range(N)]
    F, _ = system(mid, False)
    FX, Jm = system(box, True)
    if F is None or FX is None: return False, None
    Ca = arb_mat([[arb(float(x)) for x in r] for r in C]); one = arb_mat(M, M, [arb(int(i == j)) for i in range(M) for j in range(M)])
    E = one - Ca * arb_mat(Jm); c = Ca * arb_mat([[x] for x in F])
    good = all(bool(abs(-c[i, 0] + sum((E[i, j] for j in ()), arb(0)) + sum((abs(E[i, j]) for j in range(M)), arb(0)) * RHO * arb(0, 1)) < RHO) for i in range(M))
    return good, box
