"""Exact finite check of both degree bounds and all equality cases through n=7.

The proofs do not use this script. Every poset has a natural labeling.
For each newly appended maximal element choose its entire lower ideal.
"""
from functools import lru_cache
from math import factorial, lcm

def posets(n):
    if n == 0:
        yield ()
        return
    for earlier in posets(n-1):
        for ideal in range(1 << (n-1)):
            if all(not ((ideal >> j) & 1) or not (row & ~ideal)
                   for j, row in enumerate(earlier)):
                yield earlier + (ideal,)

def check(down):
    n = len(down)
    full = (1 << n) - 1
    @lru_cache(None)
    def extensions(mask):
        if not mask:
            return 1
        return sum(extensions(mask ^ (1 << j))
                   for j, pred in enumerate(down)
                   if (mask >> j) & 1 and not (pred & mask))
    e = extensions(full)
    comp = []
    for i, pred in enumerate(down):
        succ = sum(1 << j for j, row in enumerate(down) if (row >> i) & 1)
        comp.append(pred | succ)
    power = lcm(*range(1, n+1))
    def degree_product(rows):
        value = 1
        for row in rows:
            a = row.bit_count()+1
            value *= factorial(a)**(power//a)
        return value
    def cliques(rows):
        return all(not (row >> j & 1) or
                   row | (1 << i) == other | (1 << j)
                   for i, row in enumerate(rows)
                   for j, other in enumerate(rows))
    inc = [full ^ row ^ (1 << j) for j, row in enumerate(comp)]
    lower_lhs = e**power * degree_product(comp)
    lower_rhs = factorial(n)**power
    upper_rhs = degree_product(inc)
    assert lower_lhs >= lower_rhs and e**power <= upper_rhs
    assert (lower_lhs == lower_rhs) == cliques(comp)
    assert (e**power == upper_rhs) == cliques(inc)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this check")
    for n in range(1, 8):
        count = 0
        for rows in posets(n):
            check(rows)
            count += 1
        print(n, count)
