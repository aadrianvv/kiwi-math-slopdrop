"""Rational check of the event inequalities and split constant."""
from fractions import Fraction as Q
from itertools import product


def log_upper(x):
    v = (x - 1) / (x + 1)
    assert 0 < v < 1
    return 2 * (sum(v**j / j for j in range(1, 41, 2)) + v**41 / (41*(1-v*v)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the bounds")
    k, t = Q(73, 50), Q(93, 500)
    b = [t*t / (2*(k+z)) for z in range(2)]
    charges = [-b[z] - b[w] + (1-2*t)**2 / (2*(2*k+z+w+2))
               for z, w in product(range(2), repeat=2)]
    A = min(charges)
    assert b[0] < 2*b[1]
    assert -b[0]+(1-t)**2/(2*(k+2)) > A+b[1]
    C = t + k*A - t*t*(1/k + log_upper(1+1/k))
    bound = C / (2*log_upper(k+2))
    assert bound > Q(6659, 100000)
    print("Verified c* > 0.06659 by rational arithmetic for the proposed split.")
