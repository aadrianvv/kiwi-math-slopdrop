#!/usr/bin/env python3
"""Independent SAT cross-check for Wave 51.7 (added in the 2026-12 verification campaign).

Direct Boolean encoding, solved by z3 (no parity decomposition, no hand-written search):
variables x[n][c] for n in [a,b], c in {0,1,2,3}; every n gets at least one colour; for
every x <= y with x + y = z <= b and every colour c, not all of x, y, z have colour c
(x = y allowed).  The only symmetry breaking is "colour of a is 0", which is valid
because the constraints are invariant under permuting colours.

Instances (the scaled integer interval [a,b] corresponds to the real grid [a,b]/s):
  [4,164]  quarter grid {1, 5/4, ..., 41}    expected UNSAT  -> I(4) <= 41 (THEOREM-CRITICAL)
  [2,84]   half grid    {1, 3/2, ..., 42}    expected UNSAT  -> I(4) <= 42
  [4,163]  quarter grid {1, ..., 163/4}      expected SAT    (control: the floor colouring
                                                              of [1,41) restricts to it)
A SAT answer is re-verified directly against all triples.

Usage: python3 check-interval-schur-z3.py            (z3-solver 4.x/5.x, a few minutes)
"""
import sys
import time
import z3

K = 4


def solve(a, b):
    X = {(n, c): z3.Bool(f"x_{n}_{c}") for n in range(a, b + 1) for c in range(K)}
    s = z3.SolverFor("QF_FD")
    for n in range(a, b + 1):
        s.add(z3.Or([X[n, c] for c in range(K)]))
    for x in range(a, b + 1):
        for y in range(x, b + 1):
            z = x + y
            if z > b:
                break
            for c in range(K):
                s.add(z3.Or([z3.Not(X[t, c]) for t in sorted({x, y, z})]))
    s.add(X[a, 0])
    t = time.time()
    r = s.check()
    dt = time.time() - t
    if r == z3.sat:
        m = s.model()
        col = {n: next(c for c in range(K) if z3.is_true(m.eval(X[n, c], model_completion=True)))
               for n in range(a, b + 1)}
        for x in range(a, b + 1):
            for y in range(x, b + 1):
                if x + y <= b:
                    assert not (col[x] == col[y] == col[x + y])
    return str(r), dt


expected = [((4, 164), "unsat"), ((2, 84), "unsat"), ((4, 163), "sat")]
ok = True
for (a, b), want in expected:
    got, dt = solve(a, b)
    print(f"[{a},{b}] with {K} colours: {got} (expected {want}, {dt:.0f}s)", flush=True)
    ok &= got == want
print("ALL AS EXPECTED" if ok else "MISMATCH")
sys.exit(0 if ok else 1)
