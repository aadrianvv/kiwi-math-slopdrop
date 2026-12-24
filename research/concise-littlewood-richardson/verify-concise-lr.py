#!/usr/bin/env python3
"""Independent small check of the LR realization. Python 3, no dependencies."""
from itertools import product
from math import gcd


def triple(word):
    # A and B have unit gaps except for a tie in A (letter L)
    # or B (letter U). J denotes two strict gaps.
    A = [1]
    B = [1]
    for ch in reversed('J'+word+'J'):
        A.append(A[-1]+(ch != 'L'))
        B.append(B[-1]+(ch != 'U'))
    A.reverse()
    B.reverse()
    C = [a+b for a, b in zip(A, B)]
    C[0] -= 1
    C[-1] += 1
    return A, B, C


def lr(A, B, C):
    # Standard LR rule, one cell at a time; no transfer/deficit assumptions.
    assert sum(C) == sum(A)+sum(B)
    for D in (A, B, C):
        assert D == sorted(D, reverse=True)
    order = [(i, j) for i in range(len(C)) for j in range(C[i], A[i], -1)]
    values = {}
    counts = [0]*len(B)

    def visit(t):
        if t == len(order):
            assert counts == B
            return 1
        i, j = order[t]
        low = values.get((i-1, j), -1)+1
        high = values.get((i, j+1), len(B)-1)
        total = 0
        for x in range(low, high+1):
            if counts[x] == B[x] or (x > 0 and counts[x] == counts[x-1]):
                continue
            values[i,j] = x
            counts[x] += 1
            total += visit(t+1)
            counts[x] -= 1
        values.pop((i, j), None)
        return total

    return visit(0)


def target(word):
    a = b = 1
    for ch in word:
        a, b = {"L": (a+b, b), "U": (a, a+b), "J": (a+b, a+b)}[ch]
    return a+b


def word_for(k):
    def descent(a, b):
        w = []
        while a != b:
            if a > b:
                a -= b
                w.append('L')
            else:
                b -= a
                w.append('U')
        assert a == b == 1
        return ''.join(reversed(w))

    return min((descent(i, k-i) for i in range(1, k) if gcd(i, k) == 1), key=len)


if __name__ == '__main__':
    total = 0
    for n in range(6):
        for letters in product("LUJ", repeat=n):
            word = ''.join(letters)
            assert target(word) == lr(*triple(word)), word
            total += 1
    print(total, "words checked cell by cell")
    for k in range(2, 41):
        word = word_for(k)
        assert k == target(word) == lr(*triple(word)), (k, word)
    print("Every integer 2 through 40 checked cell by cell")

