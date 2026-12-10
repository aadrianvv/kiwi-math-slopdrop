#!/usr/bin/env python3
"""SANITY-ONLY check for Wave 51.2 (added in the 2026-12 verification campaign).

Part 1 (exact, brute force).  Enumerates every ordered forest of m plane rooted trees
on n vertices (n <= N, 1 <= m <= n) as nested tuples, groups the forests by their
outdegree histogram (n_j), and checks with exact rational arithmetic that
  * the number of forests with histogram (n_j) is (m/n) n!/prod_j n_j!  (cycle lemma);
  * conditionally on (n_j), the number S of singleton trees is hypergeometric:
    m-1 draws from n-1 objects of which n_0 are marked (n > m), and S = m if n = m.
Conditionally on the histogram every forest has the same weight, so this is the
uniform law on forests with that histogram, i.e. the claimed law for every weight
sequence.

Part 2 (exact, illustrative only).  For the radius-zero weights phi_k = k!, computes
P(S = m-1) exactly from E[binom(S,k)] = binom(m,k) Z(n-k,m-k)/Z(n,m), where
Z(n,m) = (m/n) [z^{n-m}] Phi(z)^n, and prints it for a few n; the values increase
towards 1, as the theorem predicts.  Nothing is asserted in Part 2.

Usage: python3 check-forest-singleton-law.py [N]   (default N = 12, about 2 s)
"""
from fractions import Fraction
from math import comb, factorial, prod
from functools import lru_cache
from collections import defaultdict, Counter
import sys


@lru_cache(None)
def trees(n):
    """All plane rooted trees on n vertices; a tree is the tuple of its subtrees."""
    if n == 1:
        return [()]
    return list(anyforests(n - 1))


@lru_cache(None)
def anyforests(n):
    if n == 0:
        return [()]
    res = []
    for k in range(1, n + 1):
        res += forests(n, k)
    return res


@lru_cache(None)
def forests(n, m):
    """All ordered forests of m plane trees with n vertices in total."""
    if m == 0:
        return [()] if n == 0 else []
    res = []
    for s in range(1, n - m + 2):
        for t in trees(s):
            for rest in forests(n - s, m - 1):
                res.append((t,) + rest)
    return res


def outdegrees(t, acc):
    acc[len(t)] += 1
    for c in t:
        outdegrees(c, acc)


def hypergeom(k, draws, pop, marked):
    return Fraction(comb(marked, k) * comb(pop - marked, draws - k), comb(pop, draws))


def part1(N):
    bad = checked = hists = 0
    for n in range(1, N + 1):
        for m in range(1, n + 1):
            groups = defaultdict(Counter)
            for f in forests(n, m):
                c = Counter()
                for t in f:
                    outdegrees(t, c)
                groups[tuple(sorted(c.items()))][sum(1 for t in f if t == ())] += 1
            for key, cnt in groups.items():
                hists += 1
                nj = dict(key)
                n0 = nj.get(0, 0)
                tot = sum(cnt.values())
                assert Fraction(m, n) * factorial(n) / prod(factorial(v) for v in nj.values()) == tot
                for s in range(m + 1):
                    p = Fraction(cnt[s], tot)
                    if n == m:
                        q = Fraction(int(s == m))
                    else:
                        q = hypergeom(s, m - 1, n - 1, n0) if s <= m - 1 else Fraction(0)
                    checked += 1
                    bad += p != q
    assert bad == 0
    print(f"Part 1: n<={N}: {hists} (n,m,histogram) classes, {checked} point probabilities, 0 mismatches")


def part2():
    def coeff_pow(n, deg):
        phi = [factorial(k) for k in range(deg + 1)]
        res = [1] + [0] * deg
        for _ in range(n):
            new = [0] * (deg + 1)
            for i, a in enumerate(res):
                if a:
                    for k in range(deg + 1 - i):
                        new[i + k] += a * phi[k]
            res = new
        return res[deg]

    def Z(n, m):
        return Fraction(m, n) * coeff_pow(n, n - m)

    for m in (2, 3, 4):
        vals = []
        for n in (10, 20, 40, 80):
            # S <= m-1 when n > m, so P(S = m-1) = E[binom(S, m-1)]
            vals.append(float(comb(m, m - 1) * Z(n - m + 1, 1) / Z(n, m)))
        print(f"Part 2: phi_k=k!, m={m}: P(S=m-1) at n=10,20,40,80:", " ".join(f"{v:.4f}" for v in vals))


if __name__ == "__main__":
    part1(int(sys.argv[1]) if len(sys.argv) > 1 else 12)
    part2()
