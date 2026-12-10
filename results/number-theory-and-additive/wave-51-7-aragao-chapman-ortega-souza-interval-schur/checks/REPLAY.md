# Replay — Wave 51.7 (interval Schur number I(4) = 41)

Run from the entry directory
`results/number-theory-and-additive/wave-51-7-aragao-chapman-ortega-souza-interval-schur/`.
Environment used in the 2026-12 verification campaign: Linux x86-64, `g++` (C++17),
Python 3.13, `z3-solver` 5.5 (`pip install -r review/requirements.txt` from the repository root).
Timings were taken on a shared, heavily loaded 4-core machine and are upper bounds.

| Role | Script | What it decides |
|---|---|---|
| THEOREM-CRITICAL | `check-interval-schur-quarter.cpp` | integers 4..164 (quarter grid of [1,41]) have no sum-free 4-colouring, so I(4) ≤ 41 |
| THEOREM-CRITICAL (independent method) | `check-interval-schur-z3.py` | same instance by a direct SAT encoding in z3; plus [2,84] UNSAT and the control [4,163] SAT |
| cross-check | `check-interval-schur.cpp` | integers 2..84 (half grid of [1,42]): I(4) ≤ 42 |
| sanity (prior lower bound) | `check-interval-schur-lower.py` | the S*(4) witness on [1,40] and a Schur colouring of [1,44] |

## Lean replay of the exact threshold

From the repository root, run the following with the pinned Lean toolchain and Python 3.

```bash
bash formalization/replays/wave51-7-lean.sh
```

The entry point builds `KiwiLean.Wave51_7Full`, checks the source files with
warnings as errors, and audits the axioms of the threshold and conjecture
refutation. Python decompresses the certificate into proposed Lean inferences.
The kernel checks the seed clauses against the colouring rules, derives the
empty clause, and transfers the obstruction to arbitrary real-interval
colourings. The lower-bound colourings of the half-open real interval and the
integer interval are checked directly. The exact classical upper bound
$S(4)\le45$ and equality for one through three colours are credited prior
results. The strict refutation uses the checked $S(4)\ge45$ witness.
The [certificate format and independent decoder](RESOLUTION.md) describe the
finite replay. A full kernel replay took 9 min 17 s and peaked at 6.3 GiB on the campaign machine.

## Commands and expected output

```bash
g++ -std=c++17 -O3 checks/check-interval-schur-quarter.cpp -o /tmp/check-schur-quarter
/tmp/check-schur-quarter
# UNSAT scaled [4,164]. Integer restrictions 74484; half-grid colorings 10496; quarter-grid completions 0. Half/quarter nodes 3686683/971661.
# (about 2 s; the program also asserts these counts)

g++ -std=c++17 -O3 checks/check-interval-schur.cpp -o /tmp/check-interval-schur
/tmp/check-interval-schur
# UNSAT on scaled integer interval [2,84]: 65901 valid canonical even colorings, all rejected (3195444 odd search nodes)
# (about 1.5 s)

python3 checks/check-interval-schur-lower.py
# Checked explicit [1,41) interval coloring and [1,44] integer coloring.

python3 checks/check-interval-schur-z3.py
# [4,164] with 4 colours: unsat (expected unsat, 163s)
# [2,84] with 4 colours: unsat (expected unsat, 234s)
# [4,163] with 4 colours: sat (expected sat, 25s)
# ALL AS EXPECTED
# (campaign run: 7 min wall, 2 min CPU on a loaded machine; on an idle core the
#  three instances took about 60 s, 77 s and 6 s; exit status 0)
```

## Notes on coverage

- The C++ searches colour the integer points first (colours canonicalised by first
  appearance, a valid symmetry reduction since the constraints are colour-symmetric), then
  extend to the odd points of each finer grid with forward checking. The extension rules
  list every equation $x+y=z$ that involves an odd point (odd+odd=even with $x=y$ allowed,
  odd+even=odd), so every completion is examined; all integer arithmetic is exact.
- The z3 model has no parity decomposition and only the colour-of-the-first-point symmetry
  break; it encodes exactly "no monochromatic $x+y=z$ with $x\le y$, $x,y,z\in[a,b]$".
  A returned model is re-verified against all triples. In the campaign it was run on an
  unrelated control as well: `[1,44]` SAT and `[1,45]` UNSAT, matching $S(4)=45$.
- Any finite set of reals in $[1,41]$ would do; the quarter grid is simply one that is
  already infeasible, while the quarter grid of $[1,41)$ (i.e. $[4,163]$) is feasible.
