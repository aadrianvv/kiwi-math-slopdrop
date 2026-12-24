"""Finite checks for the residue coupling and the local factors."""
from fractions import Fraction as F
from collections import Counter
from itertools import product


def passes(j, modulus):
    while modulus >= 4 and j % 2 == 0:
        j //= 2
        modulus //= 2
    return modulus < 4 or j % 4 == 1


def check_coupling(m):
    accepted = [a for a in range(m) if passes(a, m)]
    assert len(accepted) == m//2 + 1
    ones = [a for a in accepted if a % 4 == 1]
    twos = [a for a in accepted if a % 8 == 2]
    zeros = [a for a in accepted if a % 4 == 0][:m//8]
    h = F(8, 65)
    assert 1 - F(1, 13) - 5*h == F(4, 13)
    assert 1 - F(1, 13) - h == F(4, 5)
    assert F(1, 13) + 2*h < 1 - 2*h
    for left, right, width_l, width_r in [(ones, zeros, 2*h, 4*h), (twos, ones, 4*h, 2*h)]:
        assert h / (len(left)*width_l) == h / (len(right)*width_r) == F(2, m)
        diff = Counter((b-a) % m for a, b in product(left, right))
        assert set(diff) == set(range(3, m, 4))
        assert len(set(diff.values())) == 1
        assert h / (len(diff)*4*h) == F(1, m)


def edge(j, k, p):
    return all(z % p for z in (4*j-1, 4*k-1, k-j))


def check_factors(p):
    pairs = list(product(range(p), repeat=2))
    triples = list(product(range(p), repeat=3))
    c = 1 - F(1, (p-1)**2)
    assert F(sum(edge(j, k, p) for j, k in pairs)*p, (p-1)**3) == c
    for make_edges in (lambda j, k, t: ((j, k), (j, t)),
                       lambda j, k, t: ((j, k), (t, k)),
                       lambda j, k, t: ((j, j+t), (k, k+t))):
        count = sum(all(edge(a, b, p) for a, b in make_edges(*v)) for v in triples)
        assert F(count*p**2, (p-1)**5) == c**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks")
    for power in range(3, 11):
        check_coupling(2**power)
    for prime in (3, 5, 7, 11, 13, 17, 19, 23):
        check_factors(prime)
    cost = F(2, 13) + 1 + F(1, 5) + F(1, 9) - F(3, 13) - F(16, 65)
    assert cost == F(578, 585)
    print("Dyadic residues, odd local factors, and modulus cost checked:", cost)
