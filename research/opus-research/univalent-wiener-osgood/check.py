#!/usr/bin/env python3
"""Sanity checks for PROOF.md (exploration only; no step of the proof uses them).
(1) Section 2: l1 cost of one level against its bound, for small integers Q_j.
(2) Sections 3-5: the boundary curve of the sum of levels 0,1,2, with much milder parameters than
    those of the proof, is sampled in high precision and tested for self-intersections; run (b) violates the mouth condition on purpose."""
import math, sys
import numpy as np
import mpmath as mp

def level_cost(Q, delta, dprime, K):
    k = np.arange(1, K + 1, dtype=float)
    p, q = 1 / (1 + dprime), 1 / (1 + delta)
    w = (np.exp(k * math.log(p)) - np.exp(k * math.log(q))) / k
    h = np.ones(K)
    for x in Q:
        h *= np.abs(2 * np.sin(np.pi * (np.arange(1, K + 1) % (2 * x)) / x))
    n = len(Q)
    return float((w * h).sum()), (4 / 3) ** n * (math.log(delta / dprime) + delta * Q[-1])

print("(1) sum w_k prod|2 sin(k l_j)|  against  (4/3)^n (log(delta/delta') + delta Q_n)")
for Q in ([3], [7], [3, 9], [5, 35], [4, 24, 168], [3, 9, 27, 81], [5, 25, 125, 625]):
    d = 0.1 * math.pi / Q[-1]
    a, b = level_cost(Q, d, d * math.exp(-5), 4_000_000)
    print("   Q=%-20s %10.4f <= %10.4f  %s" % (Q, a, b, a <= b))

def curve_test(eps, eta, dps, M=90):
    mp.mp.dps = dps
    eps, eta = [mp.mpf(x) for x in eps], [mp.mpf(x) for x in eta]
    s = [mp.mpf(2) ** (-mp.mpf(n) / 2) * (1 + mp.mpf(2) ** (-n)) for n in range(3)]
    l, de, dp = [mp.mpf(1)], [], []
    for n in range(3):
        de.append(eta[n] * l[n]); dp.append(de[n] * mp.exp(-1 / eps[n])); l.append(dp[n])
    nodes = [[(mp.mpf(0), mp.mpc(1))]]
    for n in range(1, 3):
        nodes.append([(t + x * l[n], 1j * x * u) for t, u in nodes[-1] for x in (-1, 1)])

    def f(th):
        z = mp.expj(th); v = z
        for n in range(3):
            for t, u in nodes[n]:
                tau = 1 - mp.expj(th - t)
                v += eps[n] * s[n] * u * mp.log((de[n] + tau) / (dp[n] + tau))
        return complex(v)

    th = set()
    for n in range(3):
        top = l[n] / 2 if n else mp.pi
        lo = dp[n] / 300
        for t, _ in nodes[n]:
            th.add(t)
            for i in range(M + 1):
                o = lo * (top / lo) ** (mp.mpf(i) / M); th.add(t + o); th.add(t - o)
            for i in range(-60, 61):                       # the cap and the mouth, finely
                for c in (dp[n], de[n]):
                    th.add(t + c * mp.mpf(i) / 12)
            if n:                                          # the part of the mother cap near the mouth
                for i in range(-40, 41):
                    th.add(t + l[n] * mp.mpf(i) / 40)
    th = sorted(x for x in th if -mp.pi < x <= mp.pi)
    P = np.array([f(x) for x in th]); A, B = P, np.roll(P, -1); m = len(P)
    cr = lambda a, b: a.real * b.imag - a.imag * b.real
    bad = 0
    for i in range(m):
        j = np.arange(i + 2, m - (i == 0))
        if len(j) == 0: continue
        d1, d2 = B[i] - A[i], B[j] - A[j]
        bad += int(np.sum((cr(d1, A[j] - A[i]) * cr(d1, B[j] - A[i]) < 0) &
                          (cr(d2, A[i] - A[j]) * cr(d2, B[i] - A[j]) < 0)))
    print("   vertices %d, crossing pairs of edges %d" % (m, bad))
    for n in range(3):
        print("   level", n, "tips", [complex(round(f(t).real, 3), round(f(t).imag, 3)) for t, _ in nodes[n]])

print("(2) self-intersections of the sampled curve; the proof needs eps_m s_m/eta_m small against eps_{m-1} s_{m-1}")
print("  (a) condition satisfied, no crossing expected")
curve_test(['0.02', '0.002', '0.00025'], ['0.2', '0.2', '0.3'], 2300)
print("  (b) condition violated on purpose, crossings at the mouths expected")
curve_test(['0.02', '0.005', '0.001'], ['0.2', '0.1', '0.1'], 700)
