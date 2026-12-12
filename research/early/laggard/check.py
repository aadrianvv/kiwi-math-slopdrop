"""Exact integrals for the twelve-competitor bounds in trials.md."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import lcm
from pathlib import Path

K = 12
# Encode powers in base 32. Even after multiplying, each is at most 20.
UNIT = [32**j for j in range(K)]
# The moment of every product has denominator dividing DEN.
DEN = lcm(*range(1, K+21))**K
SCALE = 10**6 * lcm(*range(1, 12))


@lru_cache(None)
def moment(key):
    """DEN times the expectation of the monomial encoded by key."""
    value = DEN
    j = 1
    while key:
        key, power = divmod(key, 32)
        if power:
            value = value // (j+power) * j
        j += 1
    return value


def norm2(vector):
    total = 0
    for component in vector:
        entries = [(k, v) for k, v in component.items() if v]
        for j, (key, v) in enumerate(entries):
            cross = sum(w*moment(key+h) for h, w in entries[:j])
            total += v*(2*cross+v*moment(2*key))
    return Fraction(total, DEN*SCALE**2)


def evaluate(lower):
    filename = 'field.txt' if lower else 'test.txt'
    vector = [defaultdict(int) for _ in range(K+1)]
    vector[0][0] = SCALE if lower else -SCALE
    if not lower:
        vector[1][0] = -SCALE
    for line in Path(__file__).with_name(filename).read_text().splitlines():
        i, *exponents, coeff = map(int, line.split())
        assert len(exponents) == K and min(exponents) >= 0 and sum(exponents) <= 9
        weight = coeff * (SCALE // 10**6)
        k = sum(e*s for e, s in zip(exponents, UNIT))
        p = exponents[0]+1
        if lower:
            assert 1 <= i < K
            h = i+1+p+exponents[i]
            for key, sign, factor in [(k+1, 1, h), (k+1+UNIT[i], -1, h+1)]:
                vector[0][key] += sign*weight*factor
                vector[0][key-p] -= sign*(weight//(p+1))*factor
                for j in range(1, i+1):
                    vector[j][key] += sign*weight*p
        else:
            assert i == 0
            for key, q, sign in [(k, p, 1), (k+1, p+1, -1)]:
                vector[0][key] += sign*weight*q
                for j in range(1, K+1):
                    slope = q if j == 1 else -exponents[j-1]
                    if j < K:
                        slope += exponents[j]
                    vector[j][key] += sign*weight*slope
    cost = norm2(vector)
    if lower:
        flux = Fraction(sum(v*moment(k) for k, v in vector[0].items()
                            if k % 32 == 0), DEN*SCALE)
        return flux**2 / cost
    return cost


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    lower = evaluate(True)
    upper = evaluate(False)
    print('Outward rounded to millionths:', lower*10**6//1, -(-upper*10**6//1))
    assert Fraction(1422, 1000) < lower < upper < Fraction(1450, 1000)
