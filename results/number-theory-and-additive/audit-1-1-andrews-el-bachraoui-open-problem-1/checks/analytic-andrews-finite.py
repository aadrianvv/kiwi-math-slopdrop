#!/usr/bin/env python3
"""Exact finite bridge for Andrews--El Bachraoui 2507.09276, Open Problem 1.

Reconstructs coefficients from Gauss's formal triangular identity and the
source product. Uses only unbounded Python integer arithmetic. Prints
m, n, [q^n] C'(2,m,q) for every finite case if called with --all.
"""
from math import isqrt
import sys


def f0(N):
    """Truncate G(q)^2/(1-q^2) at q^N."""
    tri = [i*(i+1)//2 for i in range(isqrt(2*N)+1) if i*(i+1)//2 <= N]
    f = [0]*(N+1)
    for a in tri:
        for b in tri:
            if a+b > N:
                break
            f[a+b] += 1
    for i in range(2, N+1):
        f[i] += f[i-2]
    return f


def next_f(f, j):
    """Given F_{j-1}, multiply by (1-q^{2j-1})^2 /
       ((1-q^{2j})(1-q^{2j+2})), truncated at the same precision."""
    f = f[:]
    N = len(f)-1
    d = 2*j-1
    for _ in range(2):
        for i in range(N, d-1, -1):
            f[i] -= f[i-d]
    for d in (2*j, 2*j+2):
        for i in range(d, N+1):
            f[i] += f[i-d]
    return f


def verify():
    N = 60000
    f = f0(N)
    g = next_f(f, 1)
    h = next_f(g, 2)
    best = 0
    witnesses, missing = {}, []
    for m in range(5, 10000):
        # Maintaining the best witness can avoid a quadratic sweep. The
        # only possible contributors at 5m+best are j=0,1,2.
        if h[m] < h[best]:
            best = m
        c = f[4*m+best] + g[2*m+best] + h[best]
        if c < 0:
            witnesses[m] = (5*m+best, c)
        else:
            missing.append(m)

    smallN = 5000
    accum = {m: [0]*(smallN+1) for m in missing}
    f = f[:smallN+1]
    for j in range((smallN//min(missing)-1)//2+1 if missing else 0):
        if j:
            f = next_f(f, j)
        for m in missing:
            s = (2*j+1)*m
            if s > smallN:
                break
            a = accum[m]
            for i in range(s, smallN+1):
                a[i] += f[i-s]
    for m in missing:
        witnesses[m] = next((i,c) for i,c in enumerate(accum[m]) if c < 0)

    assert sorted(witnesses) == list(range(5, 10000))
    assert all(c < 0 for n,c in witnesses.values())
    print("Exact success: all", len(witnesses), "multiplicities 5..9999.")
    print("Direct full product used for", len(missing), "of them.")
    if "--all" in sys.argv:
        for m, (n,c) in sorted(witnesses.items()):
            print(m,n,c)
    else:
        for m in [5,6,7,8,90,208,209,500,1000,9999]:
            print(m,*witnesses[m])


if __name__ == "__main__":
    verify()
