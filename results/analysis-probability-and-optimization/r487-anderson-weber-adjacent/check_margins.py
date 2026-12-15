"""Exact finite arithmetic for the adjacent-size comparison; Python 3 stdlib."""
from fractions import Fraction as F
from math import factorial

def upper(size):
    """Day-one cost using Anderson-Weber at fixed wait probability 1/4."""
    j = size - 1
    # Inclusion-exclusion for two tours, as derived in the proof.
    der = sum(F((-1)**r, factorial(r)) for r in range(j + 1))
    prev = der - F((-1)**j, factorial(j))
    avoid = der + prev / j
    truncated = sum(F((-1)**r * (j-r)**2, j * factorial(r+1)) for r in range(j))
    p = F(1, 4)
    cost = (j*p*p + (j+1)*p*(1-p) + (1-p)**2*truncated)
    extra = cost / (1 - p*p - (1-p)**2*avoid)
    return 1 + F(j, size)*extra

def main():
    c = F(4, 3)
    margins = []
    for n in range(4, 128):
        if n <= 6:
            neg = F(2*(n-2), n)
            start = 2*n-2
            bonus = {4: F(76,24), 5: F(768,120), 6: F(7920,720)}[n]
        else:
            c *= F(n*n-2*n+3, n*(n-3))
            neg = c
            start = 2*n-3
            bonus = F((n-2)**2, n-1) + F((n-4)*(n+1)*(n-3), n*(n-1))
        H = 5*n-11 if n <= 24 else 7*n
        b = upper(n-1)
        assert 1 < b < n-1
        gain = (F(n*(n*n-1), 6) + min(0, bonus-neg*(H-start))) / (n*(n-1)**2)
        # Round b (and hence q=1-1/b) up to simplify replay with modest integers.
        b = F(-(-b.numerator * 10**6 // b.denominator), 10**6)
        q = 1-1/b
        gap = gain - b*q**H - (b-1)/(n*(n-2))
        assert gap > F(1, 1000), n
        margins.append((gap, n))
    gap, at = min(margins)
    print("checked:", len(margins), "minimum at:", at,
          "minimum margin floored in millionths:", int(10**6*gap))

if __name__ == "__main__":
    main()
