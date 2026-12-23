#!/usr/bin/env python3
"""Exact test of the referee's strengthened Proposition 6 for n = 5, N = 12, d = 10: charts of types I, II_2, II_3, II_4 (two each) glued
with the simplices in R^5 (not 1+2+3 = 6 dimensions) and dim E_0 = 5.  Same checks as ref_glue.py.   usage: ref_nested_glue.py seed"""
import sys, random, json, os
import ref_glue as g, ref_nested as rn
from flint import fmpq as q, fmpq_mat
here = os.path.dirname(os.path.abspath(__file__))
c = json.load(open(os.path.join(here, 'nested_cert5.json'))); n, D = c['n'], c['D']
Qs = {m: [[q(a, c['den']) for a in r] for r in c['Q'][str(m)]] for m in range(2, n)}
assert rn.check(n, D, Qs) > 0 and D == 5
def kernel(Q):
    E, r = fmpq_mat(Q).rref(); E = E.tolist(); piv = [next(j for j in range(D) if E[i][j] != 0) for i in range(r)]; out = []
    for f in range(D):
        if f not in piv:
            v = [q(0)]*D; v[f] = q(1)
            for i, p in enumerate(piv): v[p] = -E[i][f]
            out.append(v)
    return out
def setup(bl, n, types, rng):
    d = 2*n; e = d-D; seen = set(); assert e >= 2
    for b in bl:
        while True:
            pp = [q(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(e-1)]; key = tuple(map(str, pp))
            if key not in seen: seen.add(key); break
        V = rn.maps(b.m, Qs[b.m])[1] if b.m > 1 else [[q(0)]*D]; last = V[-1]
        b.c = list(last)+pp+[sum(a*a for a in pp)]; b.S = [[x-y for x, y in zip(v, last)]+[q(0)]*e for v in V[:-1]]
        ker = kernel(Qs[b.m]) if b.m > 1 else [[q(int(i == j)) for i in range(D)] for j in range(D)]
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
src = open(os.path.join(here, 'ref_glue.py')).read().split("if __name__ == '__main__':")[1]
sys.argv = ['x', 'types', '5', sys.argv[1]]; exec('if True:'+src, g.__dict__)
