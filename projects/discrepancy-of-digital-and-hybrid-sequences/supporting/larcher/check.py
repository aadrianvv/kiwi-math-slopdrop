"""Enumerate the two-equation probabilities and the divisor identity in §2."""
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, prod


def check(n, d):
    powers = {}
    m = n
    for p in range(2, n+1):
        while m % p == 0:
            powers[p] = powers.get(p, 0) + 1
            m //= p
    primitive = [v for v in product(range(n), repeat=d) if gcd(n, *v) == 1]
    k = tuple((j+1) % n for j in range(d))
    def orthogonal(a, v):
        return sum(x*y for x, y in zip(a, v)) % n == 0
    subset = [a for a in primitive if orthogonal(a, k)]
    prob = F(1, n) * prod(F(p**d-p, p**d-1) for p in powers)
    assert F(len(subset), len(primitive)) == prob
    total = 0
    for v in primitive:
        g = gcd(n, *(k[i]*v[j]-k[j]*v[i] for i, j in combinations(range(d), 2)))
        pair = F(1, n*n)
        for p, e in powers.items():
            power = gcd(g, p**e)
            pair *= power * F(p**d-(p if power == p**e else p*p), p**d-1)
        assert pair == F(sum(orthogonal(a, v) for a in subset), len(primitive))
        total += pair
    assert total == len(primitive) * prob**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks")
    for d, moduli in [(3, [4, 6, 8, 9, 12]), (4, [4, 6])]:
        for n in moduli:
            check(n, d)
        print(f"Dimension {d} checked at {moduli}")
