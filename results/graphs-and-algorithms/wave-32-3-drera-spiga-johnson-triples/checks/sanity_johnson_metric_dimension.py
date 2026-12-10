#!/usr/bin/env python3
"""SANITY-ONLY check for Wave 32.3 (metric dimension of J(n,3) and J(n,4)).

Independent implementation (verification campaign, 2026-12).  Requires
z3-solver (review/requirements.txt).  It checks:

  1. the 13-point, 8-landmark witness printed in PROOF.md: every landmark
     is a 3-subset, and all C(13,3) = 286 triples have distinct distance
     vectors, so dim J(13,3) <= 8 (matching the lower bound 8);
  2. exact values dim J(n,3) for n = 6, 7, 8 by a SAT/pseudo-Boolean model
     (landmark set must separate every pair of 3-subsets), compared with
     Drera-Spiga Table 1 and with the proved lower bound ceil(8(n-1)/13)
     and the published upper bound 8*floor(n/13) + 2*(n mod 13);
  3. exact dim J(8,4) compared with the companion lower bound
     ceil((58n-59)/117).
  (n = 9 for k = 3 had not finished when the run was interrupted after
  roughly a quarter of an hour, so it is not included; no symmetry breaking
  is used.)
"""
import itertools
import math

import z3


def witness_check():
    cols = ["5", "036", "012", "7", "257", "2", "4", "3", "", "07", "134", "456", "16"]
    n, m = len(cols), 8
    c = [[1 if str(r) in s else 0 for r in range(m)] for s in cols]
    rows = [[i for i in range(n) if c[i][r]] for r in range(m)]
    assert all(len(rw) == 3 for rw in rows), rows
    assert len(set(map(tuple, rows))) == m
    sums = set()
    for T in itertools.combinations(range(n), 3):
        sums.add(tuple(sum(c[i][r] for i in T) for r in range(m)))
    assert len(sums) == math.comb(n, 3)
    print(f"witness: {m} landmarks (3-subsets) of a 13-set separate all {len(sums)} triples")


def separates(L, T, U):
    return len(L & T) != len(L & U)


def metric_dimension(n, k, lo, hi):
    verts = [frozenset(s) for s in itertools.combinations(range(n), k)]
    x = [z3.Bool(f"x{i}") for i in range(len(verts))]
    base = z3.Solver()
    for T, U in itertools.combinations(verts, 2):
        base.add(z3.Or([x[i] for i, L in enumerate(verts) if separates(L, T, U)]))
    # symmetry breaking is NOT used, so the minimum is exact
    for m in range(lo, hi + 1):
        s = z3.Solver()
        s.add(base.assertions())
        s.add(z3.PbLe([(xi, 1) for xi in x], m))
        if s.check() == z3.sat:
            return m
    return None


def main():
    witness_check()
    table = {6: 4, 7: 5, 8: 5, 9: 6, 10: 7}
    for n in range(6, 9):
        low = math.ceil(8 * (n - 1) / 13)
        up = 8 * (n // 13) + 2 * (n % 13)
        d = metric_dimension(n, 3, 1, up)
        print(f"dim J({n},3) = {d}; Drera-Spiga Table 1: {table[n]}; proved lower bound {low}; published upper {up}")
        assert d == table[n] and low <= d <= up
    for n in (8,):
        low = math.ceil((58 * n - 59) / 117)
        d = metric_dimension(n, 4, 1, 12)
        print(f"dim J({n},4) = {d}; companion lower bound {low}")
        assert low <= d
    print("SANITY-ONLY check passed")


if __name__ == "__main__":
    main()
