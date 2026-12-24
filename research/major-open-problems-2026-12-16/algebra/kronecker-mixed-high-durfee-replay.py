#!/usr/bin/env python3
"""Exact finite replay for mixed-sector signed parity (Python 3, stdlib only)."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial, prod


@lru_cache(None)
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(min(n, cap), 0, -1)
                 for p in parts(n-a, a))


@lru_cache(None)
def transpose(p):
    return tuple(sum(a >= j for a in p) for j in range(1, p[0]+1)) if p else ()


@lru_cache(None)
def durfee(p):
    return sum(a >= i for i, a in enumerate(p, 1))


def principal(p):
    return tuple(2*(p[i]-i)-1 for i in range(durfee(p)))


@lru_cache(None)
def remove_strip(p, r):
    # Beta numbers in decreasing order, padded to the original length.
    ell = len(p)
    beta = tuple(p[i]+ell-i-1 for i in range(ell))
    moves = []
    for i, x in enumerate(beta):
        y = x-r
        if y < 0 or y in beta:
            continue
        moved = sorted(beta[:i]+(y,)+beta[i+1:], reverse=True)
        q = tuple(b-ell+j+1 for j, b in enumerate(moved) if b-ell+j+1 > 0)
        sign = (-1)**sum(y < b < x for b in beta)
        moves.append((q, sign))
    return tuple(moves)


@lru_cache(None)
def chi(p, c):
    if not c:
        return int(not p)
    return sum(sign*chi(q, c[1:]) for q, sign in remove_strip(p, c[0]))


def z(c):
    return prod(a**k*factorial(k) for a, k in Counter(c).items())


def squared(c):
    return tuple(sorted((b for a in c
                         for b in ((a//2, a//2) if a % 2 == 0 else (a,))),
                        reverse=True))


def main():
    diagonal = off_diagonal = high = 0
    distinct = Counter()
    for n in range(2, 19):
        P = parts(n, n)
        C = tuple(p for p in P if p == transpose(p))
        f = factorial(n)
        sizes = tuple(f//z(c) for c in P)
        assert sum(sizes) == f
        square_classes = tuple(squared(c) for c in P)
        rows = {p: tuple(chi(p, c) for c in P) for p in P}
        for D in C:
            h, d = principal(D), durfee(D)
            assert sum(h) == n and len(set(h)) == d
            eps = (-1)**((n-d)//2)
            wt_g = tuple(m*x*x for m, x in zip(sizes, rows[D]))
            wt_f = tuple(m*chi(D, sc) for m, sc in zip(sizes, square_classes))
            signed = {}
            for p in P:
                g, r0 = divmod(sum(a*b for a, b in zip(wt_g, rows[p])), f)
                tr, r1 = divmod(sum(a*b for a, b in zip(wt_f, rows[p])), f)
                assert r0 == r1 == 0 and (g+tr) % 2 == 0 and g >= abs(tr)
                signed[p] = ((g+tr)//2, (g-tr)//2)
            for p in P:
                s, a = signed[p]
                g = s+a
                sT, aT = signed[transpose(p)]
                t = eps*chi(p, h)
                assert g == sT+aT
                # General transfer, including when high-Durfee vanishing is absent.
                assert 4*max(min(s, a), min(sT, aT)) >= g-abs(t)
                if durfee(p) > d:
                    high += 1
                    assert t == 0 and 4*max(min(s, a), min(sT, aT)) >= g
                if p != transpose(p):
                    continue
                assert (g-t) % 4 == 0 and min(s, a)*4 >= g-t
                mix = (g-t)//4
                if p != D:
                    off_diagonal += 1
                    assert s % 2 == a % 2 == mix % 2
                    assert (s-a) % 4 == ((g+t)//2) % 4
                else:
                    diagonal += 1
                    q = (-1)**sum((a*a-1)//8 for a in h)
                    assert t == 1
                    assert s % 2 == (mix+(1+eps*q)//2) % 2
                    assert a % 2 == (mix+(1-eps*q)//2) % 2
        for k in range(2, 6):
            for labels in combinations(C, k):
                distinct[k] += 1
                val, rem = divmod(sum(m*prod(x) for m, x in
                                      zip(sizes, zip(*(rows[p] for p in labels)))), f)
                assert rem == 0 and val >= 0 and val % (1 << (k-1)) == 0
    print("diagonal signed parity:", diagonal)
    print("off-diagonal signed parity:", off_diagonal)
    print("higher-Durfee orientation comparisons:", high)
    print("distinct lane divisibility (2,3,4,5):", tuple(distinct[k] for k in range(2, 6)))
    assert (diagonal, off_diagonal, high) == (41, 98, 1689)
    assert tuple(distinct[k] for k in range(2, 6)) == (49, 37, 16, 3)


if __name__ == "__main__":
    main()