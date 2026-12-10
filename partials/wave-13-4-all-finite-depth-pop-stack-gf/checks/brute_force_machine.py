"""SANITY-ONLY (verification campaign, 2026-12): brute force against the sorting machine.

Independent of the walk/automaton encoding used in PROOF.md.  For every inversion
sequence e (e_i in {0,...,i-1}, i = 1..n) it decides, by exhaustive search over ALL
push / pop-all choices (no greedy assumption), whether a pop stack of depth k sorts e,
where "depth k" means at most k distinct values in the pop stack at any time
(Mansour-Skogman-Smith, arXiv:2401.06662v6, Definition 3.9) and "sorts" means the
output is weakly increasing.  The counts are compared with the coefficients of the
matrix generating function of PROOF.md, computed by replay_all_depth_pop_stack.py.

Run from this directory:  python3 brute_force_machine.py   (about 20 s)
"""
import sys
from functools import lru_cache
from replay_all_depth_pop_stack import matrices

N, KMAX = 8, 6


def sortable(e, k):
    n = len(e)

    @lru_cache(maxsize=None)
    def can(i, s, last):
        # the pop stack holds e[s:i] (bottom to top); `last` is the last output value
        if i == n and s == n:
            return True
        if s < i:  # pop everything: the top (most recent entry) leaves first
            prev, ok = last, True
            for t in range(i - 1, s - 1, -1):
                if e[t] < prev:
                    ok = False
                    break
                prev = e[t]
            if ok and can(i, i, prev):
                return True
        if i < n and len(set(e[s:i + 1])) <= k:  # push e[i]
            if can(i + 1, s, last):
                return True
        return False

    return can(0, 0, -1)


def inversion_sequences(n):
    if n == 0:
        yield ()
        return
    for e in inversion_sequences(n - 1):
        for v in range(n):
            yield e + (v,)


if __name__ == '__main__':
    gf = {k: matrices(N, k) for k in range(1, KMAX + 1)}
    for n in range(N + 1):
        seqs = list(inversion_sequences(n))
        counts = [sum(sortable(e, k) for e in seqs) for k in range(1, KMAX + 1)]
        for k in range(1, KMAX + 1):
            assert counts[k - 1] == gf[k][n], (n, k, counts[k - 1], gf[k][n])
        print(f'n={n}: brute-force counts for depths 1..{KMAX} = {counts} (match GF)')
    print(f'brute force agrees with the matrix GF for n<={N}, depths 1..{KMAX}')
    sys.exit(0)
