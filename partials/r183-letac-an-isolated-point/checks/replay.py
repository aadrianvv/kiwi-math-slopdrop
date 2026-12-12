"""Finite exact checks for the progression-plus-outlier argument. Python 3.10+."""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial


def check_descent():
    # q_0=1. Given the earlier q's, enumerate each binary f_j consistent
    # with q_j in [0,1]. Check the initial run under condition (3).
    count = 0
    grid = [F(i, 4) for i in range(5)]
    for degree in range(1, 6):
        for coeffs in product(grid, repeat=degree):
            a = (F(1),) + coeffs
            if not a[-1] or sum(x for x, y in zip(a, a[1:] + (0,)) if not y) >= 1:
                continue
            states = [[F(1)]]
            for j in range(1, 15):
                next_states = []
                for q in states:
                    prior = sum(a[i] * q[j-i] for i in range(1, min(degree, j)+1))
                    for digit in [0, 1]:
                        if 0 <= digit-prior <= 1:
                            assert digit == 1
                            next_states.append(q + [digit-prior])
                            count += 1
                states = next_states
    return count


def check_laurent():
    # Exercise the exterior Laurent expansion with D=1. No binary-digit
    # restriction is needed for the identity. T=(1-z^b)Q, B=T(1-lambda z^b+z^n).
    # At finite truncation depth h the exact constant term has a remainder.
    count = 0
    for b, lam, gap in product(range(1, 7), [-3, -2, 2, 5], range(4)):
        n = 4*b + gap
        t = [0] * (5+b)
        for j in [0, 1, 4]:
            t[j] += 1
            t[j+b] -= 1
        numerator = [0] * (len(t)+n)
        for i, x in enumerate(t):
            numerator[i] += x
            numerator[i+b] -= lam*x
            numerator[i+n] += x

        def ct(poly, shift, power):
            # Constant coefficient of poly*z^shift / (1-lambda z^b)^power,
            # expanded in negative powers. Here power is positive.
            total = F(0)
            for i, x in enumerate(poly):
                j, residue = divmod(i + shift, b)
                if residue == 0 and j >= power:
                    total += F(x*(-1)**power*comb(j-1, power-1), lam**j)
            return total

        partial = F(0)
        for h in range(10):
            partial += (-1)**h * ct(numerator, h*n, h+1)
            remainder = (-1)**(h+1) * ct(t, (h+1)*n, h+1)
            assert partial + remainder == 1
            count += 1
    return count


def check_constants():
    # Taylor bounds for exp(x), x>=0. The remaining terms after the first
    # omitted term are bounded by a geometric series.
    def bounds(x):
        order = 64
        lower = sum(F(x)**k / factorial(k) for k in range(order))
        tail = F(x)**order / factorial(order)
        return lower, lower + tail / (1 - F(x)/(order+1))

    assert bounds(F(3, 4))[1] < F(43, 20)  # log log 9 > 3/4
    assert bounds(F(43, 20))[1] < 9
    assert bounds(F(2, 3))[1] < 2           # log 2 /4 > 1/6
    assert bounds(F(6, 5))[1] < 4          # Rouché disks lie inside
    assert bounds(F(1, 5))[1] < F(13, 10)
    assert bounds(11)[0] > 2400*2*6
    assert bounds(18)[0] > 1440*4*6000
    # Exponential majorants for the three bounds (5), using D<=2^D,
    # D+1<=2^D, A>=2 and y>=3/4.
    assert 3300*2*12 < 10**10
    assert 12*2*6000**2 < F(3, 4)*10**10
    assert 4680*8*6000 < 10**10


if __name__ == "__main__":
    print("Initial-run digit extensions:", check_descent())
    print("Laurent identities with exact remainder:", check_laurent())
    check_constants()
    print("Numerical majorants verified.")
