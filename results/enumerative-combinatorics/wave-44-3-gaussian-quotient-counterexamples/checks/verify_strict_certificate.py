#!/usr/bin/env python3
"""Replay the finite arithmetic premises of Wave44_3.StrictCertificate.

Integer lists are coefficients in increasing degree. We construct F and f
by Gaussian Pascal recursion, then check their q-factorial identities
independently by convolution. No symbolic algebra package is needed.
"""
from functools import cache


def add(a, b):
    c = [0] * max(len(a), len(b))
    for p in (a, b):
        for i, x in enumerate(p):
            c[i] += x
    return tuple(c)


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return tuple(c)


@cache
def gaussian(n, k):
    if k == 0 or k == n:
        return (1,)
    return add(gaussian(n - 1, k - 1), (0,) * k + gaussian(n - 1, k))


@cache
def qfactorial(n):
    return mul(qfactorial(n - 1), (1,) * n) if n else (1,)


def divide_exact(f, d):
    assert d[-1] == 1
    r = list(f)
    q = [0] * (len(f) - len(d) + 1)
    for i in reversed(range(len(q))):
        q[i] = r[i + len(d) - 1]
        for j, x in enumerate(d):
            r[i + j] -= q[i] * x
    assert not any(r)
    q = tuple(q)
    assert mul(d, q) == f
    return q


def main():
    F, f = gaussian(27, 13), gaussian(33, 7)
    G, g = (1, 1, 2, 1, 1), (1, 1, 1, 1, 1)
    assert mul(mul(qfactorial(13), qfactorial(14)), F) == qfactorial(27)
    assert mul(mul(qfactorial(7), qfactorial(26)), f) == qfactorial(33)
    U, V = divide_exact(F, g), divide_exact(f, G)
    assert mul(g, U) == F and mul(G, V) == f
    assert len(F) == len(f) == 183 and F[-1] == f[-1] == 1
    assert all(x >= y for x, y in zip(F, f, strict=True))
    assert f[8] < F[8]
    assert F[:4] == f[:4] == (1, 1, 2, 3)
    print("Wave 44.3: all strict-certificate premises passed (183 coefficients).")


if __name__ == "__main__":
    main()
