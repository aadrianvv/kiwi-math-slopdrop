#!/usr/bin/env python3
"""Referee check with ball arithmetic (python-flint) of every numerical constant and parameter inequality
used in PROOF.md, for the worst case eps_0=q_0^10, eps_n=q_n^10 eps_{n-1}, levels m=0..12
(all inequalities below are monotone in eps_n, and the slack grows with m)."""
from flint import arb, ctx, acb
ctx.prec = 4000
two = arb(2); pi = arb.pi(); L2 = two.log()
bad = 0
def ck(name, c):
    global bad
    if not c: bad += 1; print("FAIL", name)
q = lambda n: two ** (-10 * (n + 1))
eta = lambda n: q(n) ** 3
s = lambda n: two ** (arb(-n) / 2) * (1 + two ** (-n))
X = lambda n: two ** (arb(-n) / 2) * (1 + two ** (-n) / 7)
M = lambda n: arb(6) / 7 * two ** (arb(-3 * n) / 2)
eps = [q(0) ** 10]
for n in range(1, 15): eps.append(q(n) ** 10 * eps[-1])
r = lambda n: eps[n] ** 2                       # upper bound for r_n
for n in range(13):
    ck("X", abs(sum((s(n + 2 * k) for k in range(1, 200)), arb(0)) - X(n)) < two ** -90)
    ck("M", abs(s(n) - X(n) - M(n)) < two ** -90)
    j = n + 1
    ck("L2 value", 8 * two ** j * q(j) ** 2 < q(j))
    ck("L2 deriv", 144 * two ** j * q(j) < 1)
    ck("3.2", two ** n * s(n) * eta(n) <= q(n))
    ck("L4", 2 * eps[j] < eps[n] * s(n) / 2)
    ck("5.2 err", 5 * eps[j] <= eps[n] * s(n) / 100)
    ck("4.6", eps[n] * s(n) / 2 > 6 * eps[j] and 6 * eps[j] <= M(j) / 2)
    Lm_l = 4 * eps[n - 1] * eta(n) * r(n) if n else eta(0) * r(0)     # Lambda_m * l_{m+1}
    ck("4.3", 2 * Lm_l + (2 * two ** -20 + 2 * r(n)) * eps[n] * s(n) < eps[n] * s(n) / 100)
    ck("i", 4 * Lm_l / (eps[n] * s(n)) < arb(1) / 200 and 4 * r(n) < arb(1) / 200)
    LD = 4 * eps[n - 1] * eta(n) if n else eta(0)                       # Lambda_m delta_m
    ck("C1a", pi / 2 * eps[n] * s(n) + LD + eps[j] < M(j) / 2)
    LV = 4 * eps[n - 1] * q(n) if n else arb(0)                         # Lambda_m mu_m l_m
    ck("C1b", 5 * eps[n] + LV + eps[j] < M(n))
    ck("iii", LV <= s(n) / 2)
    if n:
        ck("ii K", LD <= s(n) / 2)
        neg = 2 * eps[n] / eta(n) + eps[n - 1] * s(n - 1) * r(n - 1) + 2 * eta(n - 1) * r(n - 1) + eps[n]
        ck("3.4", neg < eps[n - 1] * s(n - 1) / 20)
        ck("3.5", 2 * eta(n - 1) * r(n - 1) + eps[n] <= 2 * eps[n - 1])
ck("3.4 m=0", 2 * eps[0] / eta(0) < 1)
ck("mother", (arb("0.5") - arb("1e-3")) / (two.sqrt() + arb("0.501")) ** 2 > arb(1) / 8)
ck("detour", pi / 2 * arb("2.1") / arb("1.9") < 2)
ck("1.8", (arb("2.01").log() ** 2 + pi ** 2 / 4).sqrt() < arb("1.8"))
c = (-arb("0.04")).exp() / two.sqrt(); ck("acos", c > arb("0.679") and c.acos() < arb("0.825") < pi / 4 + arb("0.04"))
ck("0.09", two.sqrt() * ((arb("0.04") * two.sqrt()).exp() - 1) < arb("0.09"))
ck("0.37", L2 / 2 + arb(1) / 50 < arb("0.37")); ck("ii", -(arb(4).log()) + arb("0.02") < -1)
ck("nbhd", X(1) + X(0) <= 5 / two.sqrt())
print("failures:", bad)
