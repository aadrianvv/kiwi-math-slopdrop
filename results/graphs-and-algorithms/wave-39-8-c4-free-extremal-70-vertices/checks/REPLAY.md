# Replay — Wave 39.8 (ex(70, C4) = 301)

Dependencies: Bash, `g++` with C++17, Python 3 (standard library only).
Verification-campaign run: Linux x86-64, g++ (C++17), Python 3.13.18, 2026-12-10.

## Kernel replay

From `formalization/`, run `bash replays/check-wave39-8.sh`.
The headline `KiwiLean.Wave39_8.ex_70_C4` states
`SimpleGraph.extremalNumber 70 (SimpleGraph.cycleGraph 4) = 301`.
Lean proves the upper bound using the single cut at degree eight and checks
the witness directly. The following C++ and Python commands reproduce the
original, independent computational argument.

## 1. Bundled replay (THEOREM-CRITICAL)

```bash
bash results/graphs-and-algorithms/wave-39-8-c4-free-extremal-70-vertices/checks/replay_c4free70.sh
```

Runtime about 13 s wall (8 s CPU) including compilation. Expected output (verbatim; the script
also `diff`s the first line against `c4free70_degree_certificate.log` and exits non-zero on mismatch):

```text
302 edges: 19515506 12660670 3426307 8151 0
70 vertices, 301 edges, every pair has at most one common neighbor
```

The five numbers are the degree profiles surviving: the defect/parity budget, the first and
second neighbour-budget tests, the disjoint-group cut tests, and the complementary cut tests.
The final `0` is the upper bound.

## 2. Independent cross-checks (verification campaign)

```bash
bash results/graphs-and-algorithms/wave-39-8-c4-free-extremal-70-vertices/checks/replay_independent.sh
```

Runtime about 3 min 10 s wall (1 min 40 s CPU). Expected output (verbatim):

```text
m=302 budget=206 mode=bundled-cuts: 19515506 12660670 3426307 8151 0
m=302 budget=206 mode=all-cuts: 19515506 12660670 3426307 8151 0
sanity: for 10<=n<=40 no attainable value ex(n,C4) is excluded
73 points, edges 324 absolute points 9
70 vertices: 70 edges: 301 pairs with >=2 common nbrs: 0 degree profile: [(7, 7), (8, 14), (9, 49)]
max edges over all 3-vertex deletions of ER_8: 301
```

- `independent_degree_certificate.cpp` (THEOREM-CRITICAL cross-check): re-derived from PROOF.md,
  enumerates degree multisets in the opposite order, applies each necessary condition
  separately. `all` tests every disjoint pair of thresholds `0<=a<j<=69` and every
  complementary cut `0<=a<=68`. Positive control: `./ic 301` gives
  `80177697 51874611 15655486 80853 33`, and the witness profile `7=7 8=14 9=49` is among the 33.
- `sanity_known_small_n.cpp` (SANITY-ONLY): the same conditions for general `n` (centre degree
  `c = floor(2m/n)`), all thresholds. For every `10<=n<=40` the number of surviving profiles at
  `m = ex(n,C4)` (OEIS A006855) is positive, so the conditions never reject an attainable
  value. (They do prove the known values for `15<=n<=21` and `n=34`.) Also `n=72, m=316` and
  `n=73, m=324` (attained by ER_8 minus a vertex / ER_8) survive with 58 and 29 profiles.
- `independent_polarity_witness.py`: GF(8) as F2[t]/(t^3+t^2+1) (the bundled script uses
  t^3+t+1); checks the 70-vertex graph has 301 edges and no pair with two common neighbours,
  and that 301 is the maximum over all 3-vertex deletions of ER_8.
