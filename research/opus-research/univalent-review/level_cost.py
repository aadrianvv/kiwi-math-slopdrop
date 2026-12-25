#!/usr/bin/env python3
"""Referee check of Lemma 1 (floating point, exploration only).
Q_j = R^j, l_j = pi/Q_j, delta_n = eta l_n, eps_n = 1/log(delta_n/l_{n+1}).  Prints, for level n:
 L1    = eps_n s_n sum_k w_k prod_j |2 sin(pi k/Q_j)|       (true l1 cost)
 bound = s_n (4/3)^n (1+pi eta eps_n)                        (Lemma 1)
 RMS   = eps_n s_n 2^{n/2} sum_k w_k                         (what Cauchy-Schwarz gives)
 weights: s_n alone, s_n^2 2^n (scale of the total rectangle area).
Also checks the Taylor coefficients of a level directly against the product formula."""
import math, itertools
import numpy as np
def level(R, n, eta, lam):
    Q = [R**j for j in range(n + 1)]
    l = math.pi / Q[n]; d = eta * l; e = 1 / lam; d1 = d * math.exp(-lam)
    s = 2 ** (-n / 2) * (1 + 2.0 ** -n)
    lp, lq = -math.log1p(d1), -math.log1p(d)
    K = int(12 / d1); L = W = 0.0
    for a in range(1, K + 1, 1 << 19):
        k = np.arange(a, min(K + 1, a + (1 << 19)))
        w = (np.exp(k * lp) - np.exp(k * lq)) / k
        h = np.ones(len(k))
        for q in Q[1:]: h *= np.abs(2 * np.sin(np.pi * (k % q) / q))
        L += float((w * h).sum()); W += float(w.sum())
    return e * s * L, s * (4 / 3) ** n * (1 + math.pi * eta * e), e * s * 2 ** (n / 2) * W, s
for R, eta, lam, N in ((3, .1, 5, 8), (12, .05, 4, 4)):
    print("R=%d eta=%g 1/eps=%g" % (R, eta, lam)); prev = None
    for n in range(1, N + 1):
        L, b, r, s = level(R, n, eta, lam)
        print("  n=%d L1=%.4f bound=%.4f RMS=%.4f s_n=%.4f s_n^2 2^n=%.3f ratio=%s" %
              (n, L, b, r, s, s * s * 2 ** n, "-" if prev is None else "%.4f" % (L / prev))); prev = L
print("limits: 2sqrt2/pi=%.4f  2sqrt2/3=%.4f" % (2 * 2**.5 / math.pi, 2 * 2**.5 / 3))
# direct coefficients of level n=3
l = [math.pi / q for q in (5, 35, 245)]; n = 3; d, d1 = .1 * l[2], .001 * l[2]
k = np.arange(1, 400); c = np.zeros(len(k), complex)
for sg in itertools.product((1, -1), repeat=n):
    th = sum(a * b for a, b in zip(sg, l)); u = 1j**n * np.prod(sg)
    c += u * ((1 + d1) ** -k.astype(float) - (1 + d) ** -k.astype(float)) / k * np.exp(-1j * k * th)
pr = ((1 + d1) ** -k.astype(float) - (1 + d) ** -k.astype(float)) / k * np.prod([2 * np.sin(k * x) for x in l], axis=0)
print("max |direct - product formula| =", abs(c - pr).max())
