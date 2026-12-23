#!/usr/bin/env python3
"""Exact tests of the referee's replacement for Proposition 6 (REPORT.md, 'Removing the exceptional set').
gamma(t) = (cos jt, sin jt)_{j=1..n-1} in R^D, D = 2(n-1).  For m = 2..n: nodes t_{m,i} = theta_m + 2 pi i/m, W_m(vertex i) = gamma(t_{m,i}),
f_{m,i} = affine function on R^D whose value at gamma(t) is the Fejer kernel (1/m)(1 + 2 sum_{j<m} (1-j/m) cos j(t - t_{m,i})).
Everything is rounded to rationals and W_m is corrected so that f_m W_m = id EXACTLY; the remaining conditions are strict inequalities.
usage: ref_fejer.py cert n        checks  f_m(W_m'(vertex)) > 0 in all coordinates, m != m', and f_m(0) > 0
       ref_fejer.py glue n seed   two charts of each type I, II_2, .., II_n (m = n included!), N = 2n+2, one polytope of dimension 2n"""
import sys, random, math, os
import ref_glue as g
from flint import fmpq as q, fmpq_mat
R = lambda x, den: q(round(x*den), den)
def config(n, den=10**6):
    D = 2*(n-1); cand = [k/4001 for k in range(4001)]; used = [0.0, .5]; th = {2: 0.0}
    for m in range(3, n+1):                         # offsets (in turns) keeping all nodes apart
        def gap(o): return min(abs(((o+i/m-u+.5) % 1)-.5) for i in range(m) for u in used)
        o = max((k/m for k in cand), key=gap); th[m] = o; used += [(o+i/m) % 1 for i in range(m)]
    F, W = {}, {}
    for m in range(2, n+1):
        ang = [2*math.pi*(th[m]+i/m) for i in range(m)]
        L = [[R(2/m*max(0, 1-j/m)*f(j*a), den) for j in range(1, n) for f in (math.cos, math.sin)] for a in ang[:-1]]
        L.append([-sum(r[j] for r in L) for j in range(D)])                         # sum of the f_{m,i} is exactly 1
        P0 = fmpq_mat([[R(f(j*a), den) for j in range(1, n) for f in (math.cos, math.sin)] for a in ang])   # rows gamma(t_i)
        # correct the simplex: V_i - V_m and V_m so that f_{m,k}(V_i) = delta_ki  (k < m)
        Q = fmpq_mat(L[:-1]); C = Q*Q.transpose(); tgt = fmpq_mat([[q(int(i == k))-q(1, m) for i in range(m)] for k in range(m-1)])
        V = (P0.transpose()+Q.transpose()*(C.inv()*(tgt-Q*P0.transpose()))).transpose()
        F[m], W[m] = L, V.tolist()
    return D, F, W
def cert(n, F, W):
    lo = None
    for a in F:
        for b in W:
            for i, r in enumerate((fmpq_mat(F[a])*fmpq_mat(W[b]).transpose()).tolist()):
                for j, v in enumerate(r):
                    c = v+q(1, a)
                    if a == b: assert c == int(i == j)
                    else: assert c > 0; lo = c if lo is None or c < lo else lo
    return float(lo) if lo is not None else 1.0
def kernel(Q, D):
    E, r = fmpq_mat(Q).rref(); E = E.tolist(); piv = [next(j for j in range(D) if E[i][j] != 0) for i in range(r)]; out = []
    for f in range(D):
        if f not in piv:
            v = [q(0)]*D; v[f] = q(1)
            for i, p in enumerate(piv): v[p] = -E[i][f]
            out.append(v)
    return out
if __name__ == '__main__':
    n = int(sys.argv[2]); D, F, W = config(n); lo = cert(n, F, W)
    print('n=%d, D=2n-2=%d: simplices of all types m=2..%d placed; f_m W_m = id exactly; smallest foreign barycentric coordinate %.3g > 0' % (n, D, n, lo), flush=True)
    if sys.argv[1] == 'cert': sys.exit()
    def setup(bl, n, types, rng):
        d = 2*n; e = d-D; seen = set(); assert e >= 2
        for b in bl:
            while True:
                pp = [q(rng.randint(-9, 9), rng.randint(1, 3)) for _ in range(e-1)]; key = tuple(map(str, pp))
                if key not in seen: seen.add(key); break
            V = W[b.m] if b.m > 1 else [[q(0)]*D]; last = V[-1]
            b.c = list(last)+pp+[sum(a*a for a in pp)]; b.S = [[x-y for x, y in zip(v, last)]+[q(0)]*e for v in V[:-1]]
            ker = kernel(F[b.m][:-1], D) if b.m > 1 else [[q(int(i == j)) for i in range(D)] for j in range(D)]
            T = [[q(0)]*(d-1)+[q(1)]]+[v+[q(0)]*e for v in ker]
            for j in range(e-1): T.append([q(int(i == D+j)) for i in range(d-1)]+[2*pp[j]])
            assert len(T) == len(b.K); b.T = T; b.TS = fmpq_mat(T+b.S); b.TSi = b.TS.inv(); b.e = 0
        return d, None, D
    def points(b, Z, d):
        Df = fmpq_mat([[(a-p if i in b.idx else q(0)) for i, (a, p) in enumerate(zip(z, b.p0))] for z in Z]); y = (Df*b.inv).tolist(); eps = q(1, 4**b.e)
        X = (fmpq_mat([[r[0]*eps*eps]+[a*eps for a in r[1:]]+[z[i] for i in b.Mp[:-1]] for r, z in zip(y, Z)])*b.TS).tolist()
        return [[a+c for a, c in zip(x, b.c)] for x in X]
    def slacks(b, X):
        Y = (fmpq_mat([[a-c for a, c in zip(x, b.c)] for x in X])*b.TSi).tolist(); L = len(b.K); eps = q(1, 4**b.e)
        Z = (fmpq_mat([[r[0]/eps/eps]+[a/eps for a in r[1:L]] for r in Y])*fmpq_mat(b.K)).tolist(); out = []
        for z, r in zip(Z, Y):
            z = [a+p for a, p in zip(z, b.p0)]
            if b.m > 1:
                for i, a in zip(b.Mp, r[L:]): z[i] = a
                z[b.Mp[-1]] = 1-sum(r[L:])
            out.append(z)
        return out
    g.setup, g.points, g.slacks = setup, points, slacks
    src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ref_glue.py')).read().split("if __name__ == '__main__':")[1]
    assert 'for m in range(1, n)}' in src
    sys.argv = ['x', 'types', str(n), sys.argv[3]]; exec('if True:'+src.replace('for m in range(1, n)}', 'for m in range(1, n+1)}'), g.__dict__)
