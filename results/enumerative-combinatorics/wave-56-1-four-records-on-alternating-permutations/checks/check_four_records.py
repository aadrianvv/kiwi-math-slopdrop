"""Independent check of the four-record transfer and finite-difference formula.

For every signature sigma of length n-1 (n <= NMAX_ALL) and for both alternating
signatures up to n = NMAX_ALT, compute the joint enumerator of
(lrmin, lrmax, rlmin, rlmax) over permutations of [n] with that signature
(strict comparisons, strict records) in two ways:
  (a) brute force over all permutations;
  (b) the transfer over words on [q] (q = 0..n) followed by the n-th forward
      difference at 0, exactly as described in PROOF.md.
Polynomials are dicts from exponent 4-tuples to integer coefficients.
"""
import sys
from itertools import permutations, product
from math import comb
from collections import defaultdict

INF = float('inf')
E = (INF, -INF)  # empty extrema pair


def join(B, x):
    return (min(B[0], x), max(B[1], x))


def cmp_ok(y, s, x):
    return y < x if s == '<' else y > x


def records(w):
    n = len(w)
    lmin = sum(all(w[i] < w[j] for j in range(i)) for i in range(n))
    lmax = sum(all(w[i] > w[j] for j in range(i)) for i in range(n))
    rmin = sum(all(w[i] < w[j] for j in range(i + 1, n)) for i in range(n))
    rmax = sum(all(w[i] > w[j] for j in range(i + 1, n)) for i in range(n))
    return (lmin, lmax, rmin, rmax)


def brute(sigma):
    n = len(sigma) + 1
    F = defaultdict(int)
    for p in permutations(range(1, n + 1)):
        if all(cmp_ok(p[i], sigma[i], p[i + 1]) for i in range(n - 1)):
            F[records(p)] += 1
    return dict(F)


def add_shift(D, key, poly, e):
    tgt = D[key]
    for k, c in poly.items():
        kk = (k[0] + e[0], k[1] + e[1], k[2] + e[2], k[3] + e[3])
        tgt[kk] = tgt.get(kk, 0) + c


def transfer(sigma, q):
    """P_sigma(q; z): enumerator over words of length n on [q] with signature sigma."""
    n = len(sigma) + 1
    if q == 0:
        return {}
    pairs = [(l, h) for l in range(1, q + 1) for h in range(l, q + 1)]
    states = defaultdict(dict)
    for B in pairs:
        states[(E, B, None)][(0, 0, 0, 0)] = 1
    for i in range(n):
        last = (i == n - 1)
        new = defaultdict(dict)
        for (A, B, y), poly in states.items():
            for x in range(B[0], B[1] + 1):
                if i > 0 and not cmp_ok(y, sigma[i - 1], x):
                    continue
                cands = [E] if last else pairs
                for C in cands:
                    if join(C, x) != B:
                        continue
                    e = (int(x < A[0]), int(x > A[1]), int(x < C[0]), int(x > C[1]))
                    add_shift(new, (join(A, x), C, x), poly, e)
        states = new
    P = defaultdict(int)
    for (A, C, y), poly in states.items():
        assert C == E
        for k, c in poly.items():
            P[k] += c
    return dict(P)


def formula(sigma):
    n = len(sigma) + 1
    F = defaultdict(int)
    for j in range(n + 1):
        sgn = (-1) ** (n - j) * comb(n, j)
        for k, c in transfer(sigma, j).items():
            F[k] += sgn * c
    return {k: c for k, c in F.items() if c}


def brute_words(sigma, q):
    n = len(sigma) + 1
    P = defaultdict(int)
    for w in product(range(1, q + 1), repeat=n):
        if all(cmp_ok(w[i], sigma[i], w[i + 1]) for i in range(n - 1)):
            P[records(w)] += 1
    return dict(P)


if __name__ == '__main__':
    NMAX_ALL = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    NMAX_ALT = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    tested = 0
    # word-level transfer against literal words with repeated letters
    for n in range(1, 6):
        for sigma in product('<>', repeat=n - 1):
            for q in range(1, 5):
                assert transfer(sigma, q) == brute_words(sigma, q), (sigma, q)
    print('word transfer = literal word enumeration for n <= 5, q <= 4, all signatures')
    for n in range(1, NMAX_ALL + 1):
        for sigma in product('<>', repeat=n - 1):
            assert formula(sigma) == brute(sigma), sigma
            tested += 1
    print(f'four-record formula = brute force for all {tested} signatures with n <= {NMAX_ALL}')
    for n in range(NMAX_ALL + 1, NMAX_ALT + 1):
        for start in '<>':
            sigma = tuple((start if i % 2 == 0 else ('>' if start == '<' else '<')) for i in range(n - 1))
            assert formula(sigma) == brute(sigma), sigma
        print(f'n = {n}: both alternating signatures agree')
    print('all checks passed')
