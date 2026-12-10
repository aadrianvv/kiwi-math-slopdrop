"""SANITY-ONLY independent check of the counting identities in PROOF.md (Audit 2.3).

Standard library only.  Nothing in the proof depends on this script; it re-derives,
by direct enumeration, every displayed identity that is a finite computation:

  (a) the 144-scaled dual weights: every sextic type has quintic-divisor weight
      sum <= 144, with slack exactly 18, 16, 27, 53 on types 222, 33, 42, 6 and
      0 on all other types;
  (b) L(n) = (sum of all quintic weights)/144 for n = 1..40;
  (c) the colour-1 class size T(n) equals the aperiodic-necklace count L2(6, n)
      and satisfies 144(T-L) = I(6 C(n,2) + 21 n) + 8 J n + 24 I J, together
      with the slack-type counts N33, N6, N42, N222 of Section 3 (n = 1..40);
  (d) for n = 1..8 and many random integral covers C (random subsets completed
      greedily to covers), the exact accounting identity (1) and the summed
      inequalities (2)-(5) hold;
  (e) exact minimum cover for n = 1..3 (branch and bound over the multiples of
      the first uncovered quintic) equals T(n).
"""
import random
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb
from collections import Counter

W = {(1, 1, 1, 1, 1): 24, (2, 1, 1, 1): 30, (2, 2, 1): 42, (3, 1, 1): 38,
     (3, 2): 64, (4, 1): 53, (5,): 91}


def typ(m):
    return tuple(sorted(Counter(m).values(), reverse=True))


def divisors5(M):
    return {M[:i] + M[i + 1:] for i in range(6)}


def mobius(k):
    r, p, x = 1, 2, k
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            r = -r
        p += 1
    return -r if x > 1 else r


def L2(r, d):
    from math import gcd
    g = gcd(r + d, r)
    s = sum(mobius(k) * comb((r + d) // k, r // k) for k in range(1, g + 1) if g % k == 0)
    assert s % (r + d) == 0
    return s // (r + d)


def Lformula(n):
    v = Fraction(n * (n + 6) * (n ** 3 + 9 * n ** 2 + 31 * n + 24), 720)
    return v


# (a) slack table (types only need 6 variables)
slack = {}
for M in combinations_with_replacement(range(6), 6):
    t = typ(M)
    s = 144 - sum(W[typ(m)] for m in divisors5(M))
    assert slack.setdefault(t, s) == s
assert all(v >= 0 for v in slack.values())
assert {t: v for t, v in slack.items() if v} == {(2, 2, 2): 18, (3, 3): 16, (4, 2): 27, (6,): 53}, slack
print('(a) slack table OK:', {''.join(map(str, t)): v for t, v in slack.items() if v})


def colour_class_size(n, c=1):
    # number of 6-multisets of Z_n with sum = c (mod n), via DP over residues
    # dp[k][r] = number of multisets of size k using residues < current with sum r
    dp = [[0] * n for _ in range(7)]
    dp[0][0] = 1
    for a in range(n):
        new = [row[:] for row in dp]
        for k in range(7):
            for r in range(n):
                if dp[k][r]:
                    for e in range(1, 7 - k):
                        new[k + e][(r + a * e) % n] += dp[k][r]
        dp = new
    return dp[6][c % n]


# (b), (c)
for n in range(1, 41):
    # count quintics by type via falling factorials
    cnts = {(1, 1, 1, 1, 1): comb(n, 5), (2, 1, 1, 1): n * comb(n - 1, 3), (2, 2, 1): comb(n, 2) * (n - 2) if n >= 2 else 0,
            (3, 1, 1): n * comb(n - 1, 2), (3, 2): n * (n - 1), (4, 1): n * (n - 1), (5,): n}
    if n <= 9:  # cross-check type counts by enumeration
        enum = Counter(typ(m) for m in combinations_with_replacement(range(n), 5))
        assert all(enum.get(t, 0) == c for t, c in cnts.items()), n
    assert Fraction(sum(W[t] * c for t, c in cnts.items()), 144) == Lformula(n), n
    T = colour_class_size(n)
    assert T == L2(6, n), (n, T, L2(6, n))
    I, J = int(n % 2 == 1), int(n % 3 != 0)
    assert 144 * (T - Lformula(n)) == I * (6 * comb(n, 2) + 21 * n) + 8 * J * n + 24 * I * J, n
    # slack-type counts in the colour-1 class
    N33 = sum(1 for i, j in combinations(range(n), 2) if (3 * i + 3 * j) % n == 1 % n)
    N6 = sum(1 for i in range(n) if (6 * i) % n == 1 % n)
    N42 = sum(1 for i in range(n) for j in range(n) if i != j and (4 * i + 2 * j) % n == 1 % n)
    N222 = sum(1 for i, j, k in combinations(range(n), 3) if (2 * (i + j + k)) % n == 1 % n)
    assert N33 == J * (n - I) // 2 and N6 == I * J and N42 == I * (n - J) and 3 * N222 + N42 == I * comb(n, 2), n
print('(b),(c) L(n), T(n)=L2(6,n), 144(T-L) and slack-type counts OK for n=1..40')


# (d) accounting identity and defect inequalities on random covers
def check_cover(n, C):
    Q = list(combinations_with_replacement(range(n), 5))
    cov = Counter(m for M in C for m in divisors5(M))
    assert all(cov[m] >= 1 for m in Q)
    s = {m: cov[m] - 1 for m in Q}
    L = Lformula(n)
    Nt = Counter(typ(M) for M in C)
    lhs = 144 * (len(C) - L)
    rhs = sum(slack[t] * c for t, c in Nt.items()) + sum(W[typ(m)] * s[m] for m in Q)
    assert lhs == rhs
    St = Counter()
    for m in Q:
        St[typ(m)] += s[m]
    I, J = int(n % 2 == 1), int(n % 3 != 0)
    N = lambda t: Nt.get(t, 0)
    S = lambda t: St.get(t, 0)
    if I:
        assert n <= N((4, 2)) + N((6,)) + S((4, 1)) + S((5,))                       # (2)
        assert comb(n, 2) <= N((4, 2)) + 3 * N((2, 2, 2)) + S((3, 2)) + S((2, 2, 1))  # (3)
    if J:
        assert n <= N((6,)) + 2 * N((3, 3)) + S((3, 1, 1)) + S((4, 1)) + S((5,)) + S((3, 2))  # (4)
    assert lhs >= I * (6 * comb(n, 2) + 21 * n) + 8 * J * n                          # (5)
    assert len(C) >= colour_class_size(n)


rng = random.Random(20261210)
for n in range(1, 9):
    S6 = list(combinations_with_replacement(range(n), 6))
    Q = list(combinations_with_replacement(range(n), 5))
    trials = 200 if n <= 6 else 40
    for _ in range(trials):
        p = rng.random() * 0.5
        C = {M for M in S6 if rng.random() < p}
        cl = {M for M in S6 if sum(M) % n == 1 % n}
        if rng.random() < 0.5:  # perturb the optimal class
            C |= {M for M in cl if rng.random() < 0.9}
        covered = {m for M in C for m in divisors5(M)}
        for m in Q:
            if m not in covered:
                M = tuple(sorted(m + (rng.randrange(n),)))
                C.add(M)
                covered |= divisors5(M)
        check_cover(n, C)
    check_cover(n, {M for M in S6 if sum(M) % n == 1 % n})
print('(d) identity (1) and inequalities (2)-(5) hold on random covers, n=1..8')

# (e) exact minimum cover for small n by branch and bound
def min_cover(n, upper):
    Q = list(combinations_with_replacement(range(n), 5))
    best = [upper]

    def rec(covered, k):
        if k >= best[0]:
            return
        unc = [m for m in Q if m not in covered]
        if not unc:
            best[0] = k
            return
        # each sextic covers at most 6 quintics
        if k + -(-len(unc) // 6) >= best[0]:
            return
        m = unc[0]
        for x in range(n):
            M = tuple(sorted(m + (x,)))
            rec(covered | divisors5(M), k + 1)

    rec(frozenset(), 0)
    return best[0]


for n in (1, 2, 3):
    T = colour_class_size(n)
    b = min_cover(n, T)  # searches for a cover of size < T
    assert b == T, (n, b, T)
    print(f'(e) n={n}: exact minimum cover = {b} = T(n)')
print('ALL SANITY CHECKS PASSED')
