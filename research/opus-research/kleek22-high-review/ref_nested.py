#!/usr/bin/env python3
"""Certificates for the referee's strengthening of Proposition 6 (REPORT.md, section 'Fewer exceptions').
For each m = 2..n-1 a rational (m-1) x D matrix Q_m is read; with P_m = Q_m^T (Q_m Q_m^T)^-1 (so Q_m P_m = I) and the standard
simplex Delta_m (vertex i <-> e_i - e_m for i < m, 0 for i = m, shifted to barycentre 0) put
  f_m : R^D -> aff Delta_m, barycentric coordinates 1/m + (S Q_m x)_i ;  W_m : Delta_m -> R^D the section with f_m W_m = id.
CHECK (exact): for m != m' all barycentric coordinates of f_m(W_m'(vertex)) are > 0.      usage: ref_nested.py  (reads nested_certs.json)"""
import json, os, sys
from flint import fmpq, fmpq_mat
q = fmpq
def maps(m, Q):
    """returns (rows of barycentric linear part m x D, vertices of the simplex W_m : m x D)"""
    # barycentric coordinates b_i (i<m) = 1/m + (Q x)_i, b_m = 1/m - sum ; so W_m(b) = P (b_i - 1/m)_{i<m}
    Q = fmpq_mat(Q); P = Q.transpose()*(Q*Q.transpose()).inv()
    assert (Q*P) == fmpq_mat([[q(int(i == j)) for j in range(m-1)] for i in range(m-1)])
    F = Q.tolist(); F.append([-sum(F[i][j] for i in range(m-1)) for j in range(Q.ncols())])
    V = fmpq_mat([[q(int(i == j))-q(1, m) for i in range(m-1)] for j in range(m)])*P.transpose()
    return F, V.tolist()
def check(n, D, Qs):
    M = {m: maps(m, Qs[m]) for m in range(2, n)}; lo = None
    for a in M:
        for b in M:
            G = fmpq_mat(M[a][0])*fmpq_mat(M[b][1]).transpose()
            for i, r in enumerate(G.tolist()):
                for j, v in enumerate(r):
                    c = v+q(1, a)
                    if a == b: assert c == int(i == j)
                    else: assert c > 0; lo = c*a if lo is None or c*a < lo else lo
    return lo
if __name__ == '__main__':
    J = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nested_certs.json')))
    for c in J:
        n, D, den = c['n'], c['D'], c['den']; Qs = {m: [[q(a, den) for a in r] for r in c['Q'][str(m)]] for m in range(2, n)}
        assert all(len(Qs[m]) == m-1 and all(len(r) == D for r in Qs[m]) for m in Qs)
        lo = check(n, D, Qs); ks = [k for k in range(2, n) if 2*k < n-2 and k*n-2 >= D]
        print('n=%d D=%d: all off-diagonal barycentric coordinates > 0 (smallest is %.3f/m); removes k = %s from (E); remaining k: %s'
              % (n, D, float(lo), ks, [k for k in range(2, n) if 2*k < n-2 and k*n-2 < D]))
