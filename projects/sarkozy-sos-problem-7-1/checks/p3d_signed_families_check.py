#!/usr/bin/env python3
"""Sanity check for 05-signed-families.md (entry P3d).  Standard library only.

SANITY-ONLY: the proof in 05-signed-families.md uses no computation.

For every admissible mixed-sign list with nonzero total, length 2..4 with
coefficients in [-6,6] and length 5 with coefficients in [-4,4]:
  * enumerate all profiles s (partitions of the indexed slots into labelled,
    nonempty, same-sign groups) with their increments mu(s);
  * check that every allocation of slots giving a profile vector is same-sign
    automatically (used implicitly in the block lemma);
  * D := gcd of mu(s) over the primitive profiles; check C_0 | D (necessity,
    04-ordered-divisibility.md) and D = 1 whenever C_0 = 1 (the Frobenius
    argument of 05, family 3); also report how often D = C_0;
  * check that families 1 (distinct coefficients) and 2 (gcd(P,N)=1) both
    imply C_0 = 1, and that under gcd(P,N)=1 every profile is primitive.
"""
import itertools
import math
from collections import Counter
from functools import reduce


def vp(x, p):
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def C0(ks):
    m = Counter(ks)
    c = 1
    for p in (2, 3, 5, 7):
        c *= p ** min(vp(m[k], p) for k in m if k % p)
    return c


def admissible(ks):
    if reduce(math.gcd, (abs(k) for k in ks)) != 1:
        return False
    r = len(ks)
    for mask in range(1, 1 << r):
        if sum(ks[i] for i in range(r) if mask >> i & 1) == 0:
            if any(ks[i] > 0 for i in range(r) if not mask >> i & 1):
                return False
    return True


def profiles(ks):
    """mu(s) for every profile s; also count mixed allocations hitting a profile."""
    r = len(ks)
    mu = Counter()
    mixed = Counter()
    for t in range(2, r + 1):
        for f in itertools.product(range(t), repeat=r):
            if len(set(f)) < t:
                continue
            groups = [[ks[i] for i in range(r) if f[i] == j] for j in range(t)]
            vec = tuple(sum(g) for g in groups)
            if any(min(g) < 0 < max(g) for g in groups):
                mixed[vec] += 1
            else:
                mu[vec] += 1
    clash = sum(1 for v in mixed if v in mu)
    return mu, clash


def main():
    vals = [v for v in range(-6, 7) if v]
    n = bad = eq = 0
    dist = Counter()
    for r in range(2, 6):
        for ks in itertools.combinations_with_replacement(vals, r):
            if r == 5 and max(abs(k) for k in ks) > 4:
                continue
            if not (min(ks) < 0 < max(ks)) or sum(ks) == 0 or not admissible(ks):
                continue
            n += 1
            mu, clash = profiles(ks)
            prim = [v for s, v in mu.items() if reduce(math.gcd, map(abs, s)) == 1]
            D = reduce(math.gcd, prim)
            c0 = C0(ks)
            P = sum(k for k in ks if k > 0)
            N = -sum(k for k in ks if k < 0)
            dist[c0] += 1
            eq += D == c0
            fails = []
            if clash:
                fails.append("mixed allocation hits a profile vector")
            if D % c0:
                fails.append("C0 does not divide D")
            if c0 == 1 and D != 1:
                fails.append("C0=1 but D=%d" % D)
            if math.gcd(P, N) == 1 and c0 != 1:
                fails.append("gcd(P,N)=1 but C0>1")
            if len(set(ks)) == r and c0 != 1:
                fails.append("distinct but C0>1")
            if math.gcd(P, N) == 1 and len(prim) != len(mu):
                fails.append("gcd(P,N)=1 but an imprimitive profile")
            for msg in fails:
                bad += 1
                print("FAIL", ks, msg)
    print("lists checked:", n, " C0 distribution:", dict(sorted(dist.items())))
    print("lists with gcd of primitive increments equal to C0:", eq)
    print("ALL PASS" if bad == 0 else "FAILURES: %d" % bad)
    return bad


if __name__ == "__main__":
    raise SystemExit(1 if main() else 0)
