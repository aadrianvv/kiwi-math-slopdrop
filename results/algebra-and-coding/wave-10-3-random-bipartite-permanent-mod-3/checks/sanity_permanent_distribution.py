"""SANITY-ONLY check for Wave 10.3 (verification campaign 2026-12).

Independent of the proof and of replay_random_permanent_lemmas.py.  It
(a) enumerates all n x n 0/1 matrices for n <= 4 and prints the exact
    distribution of per(A) mod 3 (Barbados model: entries iid uniform bits);
(b) estimates P(per(A) = x mod p) by Monte Carlo for larger n, using an
    exact Ryser-formula evaluation mod p (integer arithmetic, no floats), for
    the Barbados model and two non-uniform / other-prime entry laws.

Nothing here is used by the proof: the theorem is asymptotic and a finite
computation can neither prove nor refute it.  The output only illustrates that
the distribution approaches uniform.  Fixed seed; numpy required for (b).
"""
import itertools
import random
import sys

import numpy as np


def per_exact(A):
    n = len(A)
    tot = 0
    for s in itertools.permutations(range(n)):
        t = 1
        for i in range(n):
            t *= A[i][s[i]]
            if not t:
                break
        tot += t
    return tot


def exact_small(nmax=4, p=3):
    for n in range(1, nmax + 1):
        counts = [0] * p
        for bits in itertools.product((0, 1), repeat=n * n):
            A = [bits[i * n:(i + 1) * n] for i in range(n)]
            counts[per_exact(A) % p] += 1
        tot = 2 ** (n * n)
        print(f"exact  p={p} n={n}: counts={counts}  P(0)={counts[0] / tot:.4f}")


def per_mod_p_ryser(A, p):
    """Exact per(A) mod p via Ryser: per = (-1)^n sum_S (-1)^|S| prod_i sum_{j in S} a_ij."""
    n = A.shape[0]
    sums = np.zeros((1, n), dtype=np.int64)
    sign = np.ones(1, dtype=np.int64)
    for j in range(n):
        sums = np.vstack([sums, (sums + A[:, j]) % p])
        sign = np.concatenate([sign, -sign])
    prod = np.ones(sums.shape[0], dtype=np.int64)
    for i in range(n):
        prod = (prod * sums[:, i]) % p
    return int(((-1) ** n * int((sign * prod).sum())) % p)


def monte_carlo(n, p, law, trials, rng):
    vals, probs = zip(*law.items())
    counts = [0] * p
    for _ in range(trials):
        A = rng.choice(vals, size=(n, n), p=probs).astype(np.int64)
        counts[per_mod_p_ryser(A, p)] += 1
    freqs = [c / trials for c in counts]
    tv = 0.5 * sum(abs(f - 1 / p) for f in freqs)
    se = (1 / p * (1 - 1 / p) / trials) ** 0.5
    print(f"MC     p={p} n={n:2d} law={law} trials={trials}: "
          f"freqs={[round(f, 4) for f in freqs]} TV~{tv:.4f} (1-sigma per cell ~{se:.4f})")


def main():
    # sanity of the Ryser routine against brute force
    rr = random.Random(1)
    for _ in range(200):
        n = rr.randint(1, 6)
        p = rr.choice([3, 5, 7])
        A = [[rr.randrange(p) for _ in range(n)] for _ in range(n)]
        assert per_exact(A) % p == per_mod_p_ryser(np.array(A, dtype=np.int64), p)
    print("ryser-vs-bruteforce: 200 random cases agree")
    exact_small(4, 3)
    rng = np.random.default_rng(20261210)
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    for n in (6, 10, 14):
        monte_carlo(n, 3, {0: 0.5, 1: 0.5}, trials, rng)       # Barbados model
    monte_carlo(14, 3, {0: 0.8, 1: 0.2}, trials, rng)          # sparse bits, eta = 0.8
    monte_carlo(14, 5, {0: 0.5, 1: 0.5}, trials, rng)          # p = 5
    monte_carlo(14, 3, {0: 0.1, 1: 0.1, 2: 0.8}, trials, rng)  # concentrated on a nonzero value


if __name__ == "__main__":
    main()
