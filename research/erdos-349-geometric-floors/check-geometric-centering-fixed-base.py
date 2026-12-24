#!/usr/bin/env python3
"""Exact interval cover for the centering step. Python 3, standard library only."""
from collections import Counter

D = 10**12
# Values of the centered input through 1+1/10000 in absolute value.
PAD = 10000
MAX_K = 15


def ceildiv(x, y):
    return -((-x) // y)


def certify(l, h, d):
    """If successful, return a length that works on [l/D,h/D], else 0."""
    # U = ((1/(h/D-1)) - ((l/D)**(-d)/(1-(l/D)**(-4)))) / (h/D)**2.
    # All constants below are scaled by D and rounded outwards.
    R_lo = D*D // (h-D)
    B_hi = ceildiv(l**(4-d) * D**(1+d), l**4-D**4)
    radius = (R_lo-B_hi)*D*D // (h*h) - D//PAD
    if radius <= 0:
        return 0
    a = b = D  # bounds on D*q**i
    W = 0
    V = [0]
    for k in range(1, MAX_K+1):
        W += b-a
        if W >= 2*radius:
            break
        # The signed centers lie in [v/D,(v+W)/D] for v in V.
        V = sorted([v-b for v in V] + [v+a for v in V])
        a = a*l // D
        b = ceildiv(b*h,D)
        need = ceildiv((PAD+1)*b,PAD)
        reach = 0
        for v in V:
            if v+W-radius > reach:
                break
            reach = max(reach,v+radius)
            if reach >= need:
                return k
    return 0


def main():
    stack = [(1414*D//1000, 3*D//2, 2), (3*D//2, 1544*D//1000, 1)]
    count = Counter()
    shortest = D
    while stack:
        l,h,d = stack.pop()
        k = certify(l,h,d)
        if k:
            count[d,k] += 1
            shortest = min(shortest,h-l)
        else:
            mid = (l+h)//2
            if mid <= l:
                raise RuntimeError(("uncovered",l,h,d))
            stack += [(l,mid,d), (mid,h,d)]
    print("verified intervals:",sum(count.values()))
    print("intervals by (d,k):",sorted(count.items()))
    print("shortest width in units of 10^-12:",shortest)


if __name__ == "__main__":
    main()
