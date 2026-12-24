"""Sanity check for Wave 12.7 (OEIS A172572): a(n) = #(3n x 6 binary arrays, row sums 2, column sums n).

a(n) is computed exactly from a(n) = [x_1^n...x_6^n] e_2(x)^{3n} = (3n)!/(n!)^6 * E[He_n(X)^6],
X standard Gaussian, He_n the probabilists' Hermite polynomials (exp(xt - t^2/2) = sum He_n t^n/n!;
the Gaussian moment identity is the one used in Zenodo 10.5281/zenodo.24807295, and it is
cross-checked here by brute force for n <= 2).  The script then checks
  (1) a(p) == 90 (mod p^2) for all primes p <= NMAX,
  (2) a(n p^r) == a(n p^(r-1)) (mod p^(r+1)) [the entry's theorem] and (mod p^(2r)) [Bala] for n p^r <= NMAX,
  (3) the asymptotic a(n) ~ c 15^(3n) n^(-5/2) (1 - 145/(288 n) + O(n^-2)), c = sqrt(3) 5^(5/2)/(128 pi^(5/2)):
      n^2 * (a(n)/(c 15^(3n) n^(-5/2)) - 1 + 145/(288 n)) is printed; it should stay bounded.
Usage: python3 check_a172572.py [NMAX]   (default 60; ~10 s)
"""
import sys, itertools
from math import factorial
from fractions import Fraction
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 60

def hermite(n):  # coefficient lists, He_{k+1} = x He_k - k He_{k-1}
    H = [[1], [0, 1]]
    for k in range(1, n):
        a, b = H[k], H[k - 1]
        c = [0] + a
        for i, v in enumerate(b):
            c[i] -= k * v
        H.append(c)
    return H

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return c

def gauss_moment(poly):
    s, df = 0, 1  # df = (2j-1)!!
    for j in range(0, len(poly), 2):
        if j: df *= (j - 1)
        s += poly[j] * df
    return s

H = hermite(NMAX)
a = {}
for n in range(1, NMAX + 1):
    h2 = mul(H[n], H[n]); h6 = mul(mul(h2, h2), h2)
    v = Fraction(factorial(3 * n) * gauss_moment(h6), factorial(n) ** 6)
    assert v.denominator == 1
    a[n] = v.numerator

def brute(n):
    pairs = list(itertools.combinations(range(6), 2)); cnt = 0
    for rows in itertools.product(pairs, repeat=3 * n):
        col = [0] * 6
        for i, j in rows: col[i] += 1; col[j] += 1
        cnt += all(c == n for c in col)
    return cnt
assert a[1] == brute(1) == 90 and a[2] == brute(2) == 67950
print("a(1..5) =", [a[n] for n in range(1, 6)], "(brute force agrees for n <= 2)")

primes = [p for p in range(2, NMAX + 1) if all(p % q for q in range(2, int(p ** .5) + 1))]
assert all((a[p] - 90) % (p * p) == 0 for p in primes)
print("a(p) == 90 mod p^2 for all primes p <=", NMAX)
cnt = 0
for p in primes:
    r = 1
    while p ** r <= NMAX:
        for n in range(1, NMAX // p ** r + 1):
            d = a[n * p ** r] - a[n * p ** (r - 1)]
            assert d % p ** (r + 1) == 0 and d % p ** (2 * r) == 0, (n, p, r)
            cnt += 1
        r += 1
print("a(n p^r) == a(n p^(r-1)) mod p^(2r) (hence mod p^(r+1)) for all", cnt, "triples with n p^r <=", NMAX)

from mpmath import mp, mpf, sqrt, pi
mp.dps = 60
c = sqrt(3) * mpf(5) ** mpf(2.5) / (128 * pi ** mpf(2.5))
for n in [5, 10, 20, 40, NMAX]:
    r = a[n] / (c * mpf(15) ** (3 * n) / mpf(n) ** mpf(2.5))
    print(f"n={n}: ratio={mp.nstr(r, 12)}  n*(ratio-1)={mp.nstr(n*(r-1), 8)}  n^2*(ratio-1+145/(288n))={mp.nstr(n*n*(r-1+mpf(145)/(288*n)), 6)}")
print("-145/288 =", mp.nstr(mpf(-145) / 288, 8))
