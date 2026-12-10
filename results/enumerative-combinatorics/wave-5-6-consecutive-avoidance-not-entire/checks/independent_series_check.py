#!/usr/bin/env python3
"""SANITY-ONLY independent check for Wave 5.6 (verification campaign, 2026-12). Standard library only.

Compares 1/P_sigma(0,z), with the avoidance counts of sigma = 254163 computed by a rank-vector transfer
method, against 1 - z - R_sigma(-1,z), with cluster numbers computed as linear extensions of the
window posets for every admissible mark set; asserts equality, absence of sign cancellation and
nonnegativity of the coefficients of omega(0,-z) through z^N; compares exact cluster counts of the
periodic construction (l = 1, 2) with the prod n_i! lower bound.
Usage: python3 independent_series_check.py [N]   (default N = 14)
"""
import sys
from fractions import Fraction
from math import factorial
from functools import lru_cache

SIG = (2, 5, 4, 1, 6, 3)

def st(w):
    s = sorted(w)
    return tuple(s.index(x) + 1 for x in w)

def shifts(sig):
    m = len(sig)
    return [d for d in range(1, m) if st(sig[:m - d]) == st(sig[d:])]

def avoid_counts(sig, N):
    m = len(sig)
    # state: ranks (within current prefix) of the last min(i, m-1) entries
    out = [1, 1]
    cur = {(1,): 1}
    for i in range(1, N):  # current prefix length i -> i+1
        nxt = {}
        for state, c in cur.items():
            for r in range(1, i + 2):
                ns = tuple(x + 1 if x >= r else x for x in state) + (r,)
                if len(ns) == m and st(ns) == sig:
                    continue
                ns = ns[-(m - 1):]
                nxt[ns] = nxt.get(ns, 0) + c
        cur = nxt
        out.append(sum(cur.values()))
    return out  # out[n] = number of sigma-avoiders of length n

def compositions(total, parts):
    if total == 0:
        yield ()
        return
    for p in parts:
        if p <= total:
            for r in compositions(total - p, parts):
                yield (p,) + r

def linext(n, chains):
    preds = [0] * n
    for ch in chains:
        for a, b in zip(ch, ch[1:]):
            preds[b] |= 1 << a
    @lru_cache(maxsize=None)
    def f(mask):
        if mask == (1 << n) - 1:
            return 1
        return sum(f(mask | 1 << v) for v in range(n) if not mask >> v & 1 and preds[v] & ~mask == 0)
    return f(0)

def cluster_coeffs(sig, N):
    m = len(sig)
    O = shifts(sig)
    inv = sorted(range(m), key=lambda i: sig[i])  # positions in increasing order of value
    res = {}
    for n in range(m, N + 1):
        tot = 0
        nonneg = 0
        for comp in compositions(n - m, O):
            starts = [0]
            for g in comp:
                starts.append(starts[-1] + g)
            chains = [[s + i for i in inv] for s in starts]
            k = len(starts)
            e = linext(n, chains)
            tot += (-1) ** k * e
            nonneg += e
        res[n] = (Fraction(tot, factorial(n)), nonneg)
    return res

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    print("shift set", shifts(SIG))
    a = avoid_counts(SIG, N)
    P = [Fraction(a[n], factorial(n)) for n in range(N + 1)]
    w = [Fraction(0)] * (N + 1)
    w[0] = 1 / P[0]
    for n in range(1, N + 1):
        w[n] = -sum(P[j] * w[n - j] for j in range(1, n + 1)) / P[0]
    cl = cluster_coeffs(SIG, N)
    for n in range(N + 1):
        pred = Fraction(1) if n == 0 else (Fraction(-1) if n == 1 else (-cl[n][0] if n in cl else Fraction(0)))
        assert w[n] == pred, (n, w[n], pred)
        # coefficient of omega(0,-z): (-1)^n w[n] must be >= 0
        assert (-1) ** n * w[n] >= 0
        if n in cl and cl[n][1]:
            assert abs(cl[n][0]) * factorial(n) == cl[n][1]  # no cancellation
    print("alpha_n:", a)
    print("omega coefficients * n!:", [int(w[n] * factorial(n)) for n in range(N + 1)])
    print("checked: 1/P = 1 - z - R(-1,z) through z^%d, no cancellation, omega(0,-z) has nonnegative coefficients" % N)
    # exact cluster count for the periodic construction at l=1,2 vs prod n_i! lower bound
    for ell, n in ((1, 9), (2, 17)):
        starts = [8 * j + d for j in range(ell) for d in (0, 3)]
        inv = sorted(range(6), key=lambda i: SIG[i])
        e = linext(n, [[s + i for i in inv] for s in starts])
        block = (3, 6, 5, 2, 7, 4, 1, 8)
        word = (block * 3)[:n]
        lb = 1
        for sym in block:
            lb *= factorial(word.count(sym))
        print("l=%d n=%d linear extensions=%d  prod n_i! lower bound=%d  8^-n*n! = %.3g" % (ell, n, e, lb, factorial(n) / 8 ** n))
        assert e >= lb
