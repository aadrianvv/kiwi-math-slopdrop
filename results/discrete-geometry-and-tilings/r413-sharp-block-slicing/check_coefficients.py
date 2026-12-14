#!/usr/bin/env python3
"""Exact integer coefficient checks for the seven low-order Renyi inequalities."""
from math import comb, lcm

# Dictionary (power of x, power of t) -> integer coefficient.
def add(p, q, factor=1):
    out = dict(p)
    for e, v in q.items():
        out[e] = out.get(e, 0) + factor * v
    return {e: v for e, v in out.items() if v}

def times(p, q):
    out = {}
    for (i, j), u in p.items():
        for (r, s), v in q.items():
            e = (i+r, j+s)
            out[e] = out.get(e, 0) + u*v
    return {e: v for e, v in out.items() if v}

def power(p, m):
    out = {(0, 0): 1}
    for _ in range(m):
        out = times(out, p)
    return out

def certify(k):
    D = lcm(*range(1, k+4))
    # D integral_0^t y^r (1+t-y)^j dy, expanded using 1+(t-y).
    # integral_0^t y^r (t-y)^i dy = t^(i+r+1)/((r+1+i)*binom(i+r,r)).
    def moment(j, r):
        out = {}
        for i in range(j+1):
            h = (r+i+1)*comb(i+r, r)
            val, rem = divmod(D*comb(j, i), h)
            if rem:
                raise ArithmeticError((j, i, r, rem))
            out[(0, i+r+1)] = val
        return out
    def plateau(j, r):
        return {(r, i): D*comb(j, i) for i in range(j+1)}
    A = add(plateau(k, 1), moment(k, 0))
    C = add(plateau(k+2, 1), moment(k+2, 0))
    B = add(plateau(k, 3), times({(2, 0): 3}, moment(k, 0)))
    B = add(B, times({(1, 0): 6}, moment(k, 1)))
    B = add(B, moment(k, 2), 3)
    P = add(power(A, k+3), times(B, power(C, k)), -D*D)
    top = (k+1)*(k+3)
    if not all(i+j <= top and v > 0 for (i, j), v in P.items()):
        raise ArithmeticError((k, "degree or sign"))
    if P.get((0, top), 0) <= 0:
        raise ArithmeticError((k, "pure leading term"))
    print(k, top, len(P))

if __name__ == "__main__":
    for k in range(2, 9):
        certify(k)
