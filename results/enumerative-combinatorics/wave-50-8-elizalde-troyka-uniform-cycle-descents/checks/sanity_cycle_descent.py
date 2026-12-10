#!/usr/bin/env python3
"""SANITY-ONLY checks for Wave 50.8 (Elizalde-Troyka Conjecture 5.1); verification campaign 2026-12.
Standard library only.  Usage: python3 sanity_cycle_descent.py [N]   (default N = 40)

(a) n = 3..9, brute force over S_n: beta_n(I), beta_n^cyc(I); checks the inclusion-exclusion formula,
    the identity n*beta^cyc(I) = sum_{d|n} mu(d) chi_I(g_d) with chi_I(g_d) = (-1)^{|I|-|I/d|} beta_{n/d}(I/d),
    and prints max over nonempty proper I of |n beta^cyc/beta - 1| next to 1/(n-1).
(b) n = 5..N, every irreducible chi^lambda (lambda not (n) or (1^n)), via Murnaghan-Nakayama:
    asserts the Fomin-Lulov bound at every g_d, and prints the largest normalized error
    |sum_{1<d|n} mu(d) chi(g_d)| / f over the low-degree list ("on") and off it ("off"),
    and whether every off-list degree is >= n(n-1)(n-5)/6 (Rasala, Result 3).
"""
import sys
from itertools import permutations
from functools import lru_cache
from fractions import Fraction
from math import factorial

def mobius(n):
    r, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            r = -r
        p += 1
    if m > 1:
        r = -r
    return r

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

# (a) brute force: beta_n(I), beta_n^cyc(I) for all I, n <= 9
def brute(n):
    beta, cyc = {}, {}
    for p in permutations(range(n)):
        D = frozenset(i + 1 for i in range(n - 1) if p[i] > p[i + 1])
        beta[D] = beta.get(D, 0) + 1
        # n-cycle test
        x, L = p[0], 1
        while x != 0:
            x = p[x]; L += 1
        if L == n:
            cyc[D] = cyc.get(D, 0) + 1
    return beta, cyc

# beta_n(I) via inclusion-exclusion over J subset I (independent of brute force)
def beta_formula(n, I):
    I = sorted(I)
    tot = 0
    for mask in range(1 << len(I)):
        J = [I[k] for k in range(len(I)) if mask >> k & 1]
        cuts = [0] + J + [n]
        parts = [cuts[k + 1] - cuts[k] for k in range(len(cuts) - 1)]
        mult = factorial(n)
        for a in parts:
            mult //= factorial(a)
        tot += (-1) ** (len(I) - len(J)) * mult
    return tot

def chi_ribbon_at(n, I, d):
    # chi_I(g_d) = (-1)^{|I|-|I/d|} beta_{n/d}(I/d)
    Id = [i // d for i in I if i % d == 0]
    return (-1) ** (len(I) - len(Id)) * beta_formula(n // d, Id)

# (b) Murnaghan-Nakayama at cycle type d^m via beta-sets
@lru_cache(maxsize=None)
def mn(beads, d):
    # beads: sorted tuple of beta-numbers; returns chi at d^m where m = |lambda|/d
    if sum(beads) - len(beads) * (len(beads) - 1) // 2 == 0:
        return 1
    s = set(beads)
    tot = 0
    for b in beads:
        if b - d >= 0 and (b - d) not in s:
            between = sum(1 for c in beads if b - d < c < b)
            nb = tuple(sorted((s - {b}) | {b - d}))
            tot += (-1) ** between * mn(nb, d)
    return tot

def partitions(n, mx=None):
    if mx is None:
        mx = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, mx), 0, -1):
        for r in partitions(n - k, k):
            yield (k,) + r

def char_at(lam, d):
    n = sum(lam)
    if n % d:
        return None
    L = len(lam)
    beads = tuple(sorted(lam[i] + (L - 1 - i) for i in range(L)))
    return mn(beads, d)

def dim(lam):
    n = sum(lam)
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    h = 1
    for i, r in enumerate(lam):
        for j in range(r):
            h *= (r - j - 1) + (conj[j] - i - 1) + 1
    return factorial(n) // h

if __name__ == "__main__":
    print("(a) brute force n<=9")
    for n in range(3, 10):
        beta, cyc = brute(n)
        worst = Fraction(0)
        for I, b in beta.items():
            assert b == beta_formula(n, I)
            c = cyc.get(I, 0)
            # Elizalde-Troyka Thm 3.1(c) / ribbon-character form
            assert n * c == sum(mobius(d) * chi_ribbon_at(n, sorted(I), d) for d in divisors(n))
            if 0 < len(I) < n - 1:
                worst = max(worst, abs(Fraction(n * c, b) - 1))
        I1 = frozenset([1])
        print(" n=%d max_rel_err=%s  1/(n-1)=%s  I={1}: %s" % (n, worst, Fraction(1, n - 1), Fraction(n * cyc.get(I1, 0), beta[I1]) - 1), flush=True)
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    print("(b) irreducible ratios |E(chi)|/f, E(chi)=sum_{1<d|n} mu(d) chi(g_d)")
    for n in range(5, N + 1):
        low = {(n - 1, 1), (n - 2, 2), (n - 2, 1, 1), (n,)}
        best_on, best_off, arg_off = Fraction(0), Fraction(0), None
        mins_off_dim = None
        for lam in partitions(n):
            conj = tuple(sum(1 for x in lam if x > j) for j in range(lam[0]))
            if lam in ((n,),) or conj == (n,):
                continue
            f = dim(lam)
            for d in divisors(n):
                if d > 1:
                    m = n // d
                    # Fomin-Lulov: |chi(d^m)|^d * n! <= (m! d^m)^d * f   (exact integer form)
                    assert abs(char_at(lam, d)) ** d * factorial(n) <= (factorial(m) * d ** m) ** d * f
            E = sum(mobius(d) * char_at(lam, d) for d in divisors(n) if d > 1)
            r = Fraction(abs(E), f)
            if lam in low or conj in low:
                best_on = max(best_on, r)
            else:
                if r > best_off:
                    best_off, arg_off = r, lam
                mins_off_dim = f if mins_off_dim is None else min(mins_off_dim, f)
        print(" n=%2d max_on=%-12s max_off=%.3e (at %s)  1/(n-1)=%.3e  off<1/(n-1): %s  min_off_dim>=n(n-1)(n-5)/6: %s" % (
            n, best_on, float(best_off), arg_off, 1 / (n - 1), best_off < Fraction(1, n - 1),
            None if mins_off_dim is None else mins_off_dim >= n * (n - 1) * (n - 5) // 6), flush=True)
