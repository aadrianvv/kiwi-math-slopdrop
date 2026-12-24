"""Finite tests for sparse.md using the 1992 semiorder parametrization.

Enumerate nonincreasing successor counts. Row i has its successors in
the final d[i] positions. Deleting any minimal point simply drops a row.
"""
from functools import cache
from itertools import permutations
from fractions import Fraction
from math import comb, factorial, prod


def vectors(n, cap):
    if n == 0:
        yield ()
        return
    for degree in range(1 + min(n-1, cap)):
        for suffix in vectors(n-1, degree):
            yield (degree,) + suffix


@cache
def count(d):
    if not d:
        return 1
    return sum(count(d[:i] + d[i+1:]) for i in range(len(d) - d[0]))


def nested(d):
    return sum(Fraction(1, prod(i + max(p[:i]) for i in range(1, len(p)+1)))
               for p in permutations(d))


def check(n):
    best = {}
    seen = 0
    for d in vectors(n, n):
        seen += 1
        e, m = count(d), sum(d)
        best[m] = max(e, best.get(m, 0))
        centers = n - d.count(0)
        if 1 <= centers <= 4 and d[0] <= n - centers:
            assert e == factorial(n)*nested(d[:centers])
    assert seen == comb(2*n, n)//(n+1)
    for m in range(n):
        assert best[m]*(m+1) == factorial(n)
    if n >= 7:
        example = (n-3,)*3 + (3,) + (0,)*(n-4)
        value = count(example)
        assert 4*value == 6*factorial(n-3)
        assert sum(example) == 3*n-6
        print(n, seen, best[3*n-6], value)
    return best


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    print("n vectors optimum_at_3n-6 eventual_construction")
    for n in range(1, 13):
        check(n)
