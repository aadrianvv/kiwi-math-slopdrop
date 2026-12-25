#!/usr/bin/env python3
"""Referee check of univalence of f_2 (levels 0,1,2), independent of the author's self-intersection test:
(1) winding number of the sampled curve f_2(T) about f_2(z0), for z0 at many scales around every node (expected 1);
(2) minimum of l Re(conj(u) zeta f_m')/(eps_m s_m Re 1/(1+T)) over samples of V*_sigma, i.e. inequality (3.4) (expected > 1).
Mild parameters, floating point: exploration only."""
import sys, random
import numpy as np, mpmath as mp
mp.mp.dps = 1500
BAD = len(sys.argv) > 1   # "winding.py bad": mouth condition violated on purpose
eps = [mp.mpf(1) / x for x in ((40, 100, 300) if BAD else (40, 400, 3000))]; eta = [mp.mpf(1) / 5, mp.mpf(1) / (20 if BAD else 5), mp.mpf(1) / (20 if BAD else 4)]
s = [mp.mpf(2) ** (-mp.mpf(n) / 2) * (1 + mp.mpf(2) ** -n) for n in range(3)]
l, de, dp = [mp.mpf(1)], [], []
for n in range(3): de.append(eta[n] * l[n]); dp.append(de[n] * mp.exp(-1 / eps[n])); l.append(dp[n])
nodes = [[(mp.mpf(0), mp.mpc(1))]]
for n in (1, 2): nodes.append([(t + x * l[n], 1j * x * u) for t, u in nodes[-1] for x in (1, -1)])
def f(w):      # z = exp(i w), Im w >= 0
    v = mp.expj(w)
    for n in range(3):
        for t, u in nodes[n]:
            T = 1 - mp.expj(w - t); v += eps[n] * s[n] * u * mp.log((de[n] + T) / (dp[n] + T))
    return complex(v)
def df(w, m):  # f_m'(z)
    v = mp.mpc(1)
    for n in range(m + 1):
        for t, u in nodes[n]:
            T = 1 - mp.expj(w - t); v += eps[n] * s[n] * u * mp.expj(-t) * (1 / (dp[n] + T) - 1 / (de[n] + T))
    return v
th = set()
for n in range(3):
    top, lo = (l[n] / 2 if n else mp.pi), dp[n] / 200
    for t, _ in nodes[n]:
        th.add(t)
        for i in range(161):
            o = lo * (top / lo) ** (mp.mpf(i) / 160); th |= {t + o, t - o}
        for i in range(-60, 61):
            th |= {t + dp[n] * mp.mpf(i) / 12, t + de[n] * mp.mpf(i) / 12}
        if n:
            for i in range(-60, 61): th.add(t + l[n] * mp.mpf(i) / 40)
th = sorted(x for x in th if -mp.pi < x <= mp.pi)
P = np.array([f(x) for x in th])
random.seed(1); cnt = {}
for n in range(3):
    top, lo = (mp.mpf(1) if n == 0 else 2 * l[n]), dp[n] / 3
    for t, _ in nodes[n]:
        for _ in range(60):
            o = lo * (top / lo) ** mp.mpf(random.random() ** random.choice((1, .1, 6))) * mp.expj(mp.pi * mp.mpf(random.uniform(.15, .85)))
            q = P - f(t + o); W = np.angle(np.roll(q, -1) / q).sum() / (2 * np.pi)
            cnt[round(W, 3)] = cnt.get(round(W, 3), 0) + 1
        if n:      # mouths: |z0-zeta| ~ delta_n, close to the circle, where a fold would appear
            for _ in range(80):
                o = de[n] * mp.mpf(10 ** random.uniform(-.5, .7)) * mp.expj(mp.pi * mp.mpf(random.choice((x0 := random.uniform(.01, .15), 1 - x0))))
                q = P - f(t + o); W = np.angle(np.roll(q, -1) / q).sum() / (2 * np.pi)
                cnt[round(W, 3)] = cnt.get(round(W, 3), 0) + 1
print("boundary samples", len(P), " winding numbers:", {float(k): v for k, v in cnt.items()})
for m in range(3):
    lo, best = dp[m] / 50, mp.inf
    for t, u in nodes[m]:
        top = l[m] / 2 if m else mp.mpf(1)
        for i in range(60):
            for a in (0, .02, .2, .5, .8, .98, 1):
                w = t + lo * (top / lo) ** (mp.mpf(i) / 59) * mp.expj(mp.pi * mp.mpf(a))
                T = 1 - mp.expj(w - t)
                best = min(best, mp.re(mp.conj(u) * mp.expj(t) * df(w, m)) / (eps[m] * s[m] * mp.re(1 / (dp[m] + T))))
    print("level", m, "min (ratio - 1) in (3.4):", mp.nstr(best - 1, 5))
