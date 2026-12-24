#!/usr/bin/env python3
"""Small exact checks for the two conditional-expectation counts."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial


def code_expect(prefix, n, h):
    # Prior order is the identity by relabelling.
    unused = set(range(n))-set(prefix)
    dp = {(0, -1): 1}
    for v in prefix:
        for (j, u), count in list(dp.items()):
            if u < v and j < h:
                dp[j+1, v] = dp.get((j+1, v), 0)+count
    return sum(count*Fraction(comb(sum(v > u for v in unused), h-j),
                              factorial(h-j))
               for (j, u), count in dp.items())


def code_check():
    tests = 0
    for n in range(1, 7):
        for h in range(1, n+1):
            totals = {}
            for word in permutations(range(n)):
                good = sum(list(sub) == sorted(sub) for sub in combinations(word,h))
                for j in range(n+1):
                    prefix = word[:j]
                    totals[prefix] = totals.get(prefix,0)+good
            for prefix, total in totals.items():
                target = Fraction(total, factorial(n-len(prefix)))
                assert code_expect(prefix, n, h) == target
                tests += 1
    print("order-code prefix counts:", tests)


def matches_expect(left, right, h):
    def weight(x, y):
        return Fraction(1,2) if x == -1 or y == -1 else int(x == y)
    W = [[weight(x,y) for y in right] for x in left]
    A = W
    for _ in range(1,h):
        A = [[W[i][j]*sum(A[a][b] for a in range(i) for b in range(j))
              for j in range(len(right))] for i in range(len(left))]
    return sum(map(sum,A))


def matching_check():
    tests = 0
    for l in range(1,4):
        for r in range(1,4):
            for h in range(1,min(l,r)+1):
                for assignment in product((-1,0,1), repeat=l+r):
                    missing = assignment.count(-1)
                    total = 0
                    for rest in product((0,1), repeat=missing):
                        it = iter(rest)
                        word = tuple(x if x != -1 else next(it) for x in assignment)
                        total += sum(x == y for x in combinations(word[:l],h)
                                     for y in combinations(word[l:],h))
                    target = Fraction(total, 2**missing)
                    assert matches_expect(assignment[:l],assignment[l:],h) == target
                    tests += 1
    print("binary partial assignments and witness counts:", tests)


def constants():
    assert 4+96*16 == 1540
    assert 4*1540 <= 8192
    assert Fraction(32*24576,2**20) == Fraction(3,4)
    assert 32*(24*2**30+18) < Fraction(2**1600,4)
    # e < 3 in the per-index event sum in Harris.
    p = 2**16
    assert Fraction(36, p**2)/(1-Fraction(288,p**8)) < 1
    print("deterministic template and contraction constants: passed")


if __name__ == "__main__":
    constants()
    code_check()
    matching_check()

