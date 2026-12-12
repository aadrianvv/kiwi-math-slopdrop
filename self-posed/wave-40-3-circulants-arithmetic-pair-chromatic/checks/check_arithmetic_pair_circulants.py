#!/usr/bin/env python3
"""Replay for Wave 40.3 (added by the verification campaign, 2026-12).

Part 1 (THEOREM-CRITICAL): the finite multiplier test used in the proof for
8 <= n < 80 and 4 <= k <= n/2: an integer t in [ceil(n/4), floor(3n/8)] with
k*t mod n in [n/4, 3n/4] exists except for the four listed pairs; and the
five-colour multipliers for those pairs work with q = 5.

Part 2 (SANITY-ONLY): exact chromatic numbers of C_n(a, 2a, b) by backtracking
for every n <= NMAX, every a of order >= 3 and every nonzero b, compared with
the theorem's formula (after reduction by gcd(n, a, b)).
Standard library only.
"""
import sys
from math import gcd, ceil

# ---------- Part 1: the proof's finite test (verbatim logic) ----------
exceptions = {(10, 4), (13, 4), (13, 6), (17, 6)}
found = {(n, k) for n in range(8, 80) for k in range(4, n // 2 + 1)
         if not any(n <= 4 * ((k * t) % n) <= 3 * n
                    for t in range((n + 3) // 4, 3 * n // 8 + 1))}
assert found == exceptions, found
for (n, k), t in zip(sorted(exceptions), (2, 4, 3, 4)):
    for j in (1, 2, k):
        r = (t * j) % n
        assert n <= 5 * r <= 4 * n, (n, k, t, j)
print("part 1: multiplier test for 8<=n<80 leaves exactly", sorted(exceptions),
      "; five-colour multipliers verified")

# ---------- Part 2: brute force vs formula ----------
def formula(n, a, b):
    d = gcd(gcd(n, a), b)
    n, a, b = n // d, a // d, b // d
    g = gcd(n, a)
    if g >= 2:
        m = n // g
        return 3 if m % 3 == 0 else 5 if m == 5 else 4
    r = (b * pow(a, -1, n)) % n
    k = min(r, n - r)
    if k in (1, 2):
        return 3 if n % 3 == 0 else 5 if n == 5 else 4
    if k == 3:
        return ceil(n / (n // 4))
    if n % 3 == 0 and k % 3:
        return 3
    return 5 if (n, k) in exceptions else 4

def chromatic(n, jumps):
    S = {j % n for x in jumps for j in (x, -x)} - {0}
    nb = [[(v + s) % n for s in S] for v in range(n)]
    def colourable(c):
        col = [-1] * n
        def go(v, used):
            if v == n:
                return True
            for x in range(min(used + 1, c)):
                if all(col[u] != x for u in nb[v]):
                    col[v] = x
                    if go(v + 1, max(used, x + 1)):
                        return True
            col[v] = -1
            return False
        return go(0, 0)
    c = 1
    while not colourable(c):
        c += 1
    return c

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
cases = 0
for n in range(3, NMAX + 1):
    for a in range(1, n):
        if n // gcd(n, a) < 3:
            continue
        for b in range(1, n):
            want = formula(n, a, b)
            got = chromatic(n, (a, 2 * a, b))
            assert got == want, (n, a, b, got, want)
            cases += 1
print("part 2:", cases, "triples (n,a,b) with n <=", NMAX,
      "agree with brute-force chromatic numbers")
