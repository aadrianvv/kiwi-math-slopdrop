#!/usr/bin/env python3
"""Exact Bernstein coefficient check for §6 of the codimension-two slicing proof.

Pure Python 3, standard library. The indeterminates of a polynomial are h,s.
Clearing unit-square Bernstein denominators via h=(2/m)u/(1+u),
s=(1+21v)/(10(1+v)), we check all its coefficients, including the two
leading directions (corresponding to endpoints). No sampling is involved.
"""
from fractions import Fraction as Q
from math import factorial as fac, comb


def add(*polys):
    result = {}
    for p in polys:
        for term, a in p.items():
            result[term] = result.get(term, Q(0)) + a
    return {term: a for term, a in result.items() if a}


def prod(*polys):
    result = {(0, 0): Q(1)}
    for p in polys:
        dest = {}
        for (i, j), a in result.items():
            for (k, l), b in p.items():
                t = (i + k, j + l)
                dest[t] = dest.get(t, Q(0)) + a * b
        result = {term: a for term, a in dest.items() if a}
    return result


def C(a):
    return {(0, 0): Q(a)}


one = C(1)
h, s = {(1, 0): Q(1)}, {(0, 1): Q(1)}
q = add(one, prod(C(-1), h))
x = add(C(Q(21, 10)), prod(C(-1), s))


def polynomial(m):
    t = prod(q, s)
    if m < 10:
        k = m - 3
        bound = prod(*([add(one, prod(C(Q(1, k)), t))] * k))
    else:
        bound = add(*(prod(C(Q(2 if j == 11 else 1, fac(j))),
                            *([t] * j)) for j in range(12)))
    # (1+2h)q^2 s - h(1+s)[(1+qx)bound - 1 - 2q].
    negative_bracket = add(one, prod(C(2), q),
                           prod(C(-1), add(one, prod(q, x)), bound))
    return add(prod(add(one, prod(C(2), h)), q, q, s),
               prod(h, add(one, s), negative_bracket))


def replay(m):
    f = polynomial(m)
    dh = max(i for i, j in f)
    ds = max(j for i, j in f)
    # h^i contributes (2/m)^i u^i (1+u)^(dh-i);
    # s^j contributes (1+21v)^j (1+v)^(ds-j) / 10^j.
    hh = [[Q(2, m)**i * comb(dh-i, a-i) if a >= i else Q(0)
           for a in range(dh+1)] for i in range(dh+1)]
    ss = [[sum(Q(comb(j, b) * 21**b * comb(ds-j, a-b), 10**j)
               for b in range(min(j, a)+1))
           for a in range(ds+1)] for j in range(ds+1)]
    coefficients = [sum(c * hh[i][a] * ss[j][b]
                        for (i, j), c in f.items())
                    for a in range(dh+1) for b in range(ds+1)]
    lo = min(coefficients)
    if lo <= 0:
        raise ArithmeticError((m, lo))
    print(m, dh, ds, len(coefficients), lo)


if __name__ == "__main__":
    for m in range(5, 11):
        replay(m)
