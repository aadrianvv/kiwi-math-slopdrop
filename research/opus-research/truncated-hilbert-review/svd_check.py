#!/usr/bin/env python3
"""Independent look at the input of the authors' Theorem 2.4 (floating point, exploration only), I=(0,1), J=(2,3).
Singular values sigma_n and singular functions u_n (on I) of the truncated Hilbert transform, by 24-point Gauss-Legendre
discretisation in 60 digits.  Theorem 2.4 follows from sigma_n >= c exp(-Cn) and |<f,u_n>| <= TV(f) max_x|int_0^x u_n| <= C TV(f)/n."""
import numpy as np, mpmath as mp
mp.mp.dps = 60
# H_T H_T^* style discretisation: Gauss-Legendre in x and y, SVD in mpmath
K = 24
x, w = np.polynomial.legendre.leggauss(K)
mp_nodes = []
for x0 in x:
    z = mp.mpf(float(x0))
    for _ in range(8):
        p0, p1 = mp.mpf(1), z
        for j in range(2, K+1): p0, p1 = p1, ((2*j-1)*z*p1-(j-1)*p0)/j
        d = K*(z*p1-p0)/(z*z-1); z -= p1/d
    mp_nodes.append((z, 2/((1-z*z)*d*d)))
X = [((1+z)/2, v/2) for z, v in mp_nodes]
A = mp.matrix(K, K)
for i, (yi, vi) in enumerate(X):
    for j, (xj, vj) in enumerate(X):
        A[i, j] = mp.sqrt(vi*vj)/(mp.pi*(2+yi-xj))
U, S, V = mp.svd_r(A)
print(" n  -ln sigma_n   (-ln sigma_n)/n    n*max|int_0^x u_n|")
for n in range(1, 15):
    c = [V[n, j]*mp.sqrt(X[j][1]) for j in range(K)]     # u_n(x_j) w_j
    # polynomial interpolation: integrate through Legendre coefficients
    coef = [sum(c[j]*mp.legendre(l, 2*X[j][0]-1) for j in range(K))*(2*l+1) for l in range(K-1)]
    def prim(s):  # int_0^s u, s in (0,1), z=2s-1
        z = 2*s-1
        P = [mp.legendre(l, z) for l in range(K)]
        return sum(coef[l]*((P[l+1]-P[l-1])/(2*l+1) if l else z+1)/2 for l in range(K-1))
    M = max(abs(prim(mp.mpf(k)/200)) for k in range(201))
    print("%2d   %s   %s   %s" % (n, mp.nstr(-mp.log(S[n]), 6), mp.nstr(-mp.log(S[n])/n, 5), mp.nstr(n*M, 5)))
