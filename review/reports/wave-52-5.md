---
id: Wave 52.5
rank: 239
path: results/graphs-and-algorithms/wave-52-5-king-strips-height-four/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Allikvere arXiv:2607.28813 §19 leaves the row open (data to n = 18, capped at 6); Zelenskiy–Kovalska–Darmosiuk–Smorzhevsky (Zenodo 23509363, 20 Oct 2026) give ceil(n/3) ≤ f(n), not the exact row
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: dim_m(P_4 ⊠ P_n) = floor(n/3) + 2 + [n ≡ 1 mod 3] for n ≥ 9 (with f(4..8) = 6,5,5,5,5) is proved by a finite min-plus certificate plus a reflection argument and spliceable witnesses; checks replay, an independent count reproduces the key local minima, and an October 2026 Zenodo paper (not cited before) already had the ceil(n/3) lower bound and the companion "three landmarks never suffice".
---

## 1. Statement reviewed

f(n) = dim_m(P_4 ⊠ P_n) (king strip, Chebyshev distance, multiset resolving sets). Claim: f(4) = 6,
f(5) = … = f(8) = 5, and for every n ≥ 9, f(n) = ⌊n/3⌋ + 2 + [n ≡ 1 (mod 3)]; side remarks f(1) = 1,
f(2) = ∞, f(3) = 5. Source: Allikvere, arXiv:2607.28813 v1 (30 July 2026), §19, which I downloaded
and read: "Determining dim_m(P_4 ⊠ P_n) exactly appears to require new ideas and is left open." The
entry answers exactly this. The formula agrees with every entry of the source's height-4 row
(n = 4..18: 6,5,5,5,5,5,6,5,6,>6,6,>6,>6,>6,>6). Side remarks: f(3) = dim_m(P_3 ⊠ P_4) = 5 is the
source's Theorem 1.3 ✓; f(1) path ✓; f(2): the two cells of a column are true twins, so exactly one
landmark per column, and landmarks in mirror columns then have equal multisets ✓. Catalog and
ranking wording ("Exact multiset dimension f(n) = … for height-4 king strips") match the file. No
Lean entry.

## 2. Correctness

Read in full: the same-column reduction, the lower-bound certificate and its periodicity argument,
the symmetry argument, the cross-column argument for the constructions; the C++ and upper-bound
Python code.
- Same-column reduction: for landmarks at horizontal distance ≥ 3 the distance equals the
  horizontal distance (vertical ≤ 3); bins ≥ 4 are row-independent and bin 3 is fixed by |S| and
  bins 0–2 ✓. The predicate `good` uses exactly a 5-column window and bins 0,1,2 ✓; starting state
  (0,0,a,b) and acceptance by two zero-padding arcs cover all n columns ✓.
- Lower bound: the transfer operator depends on t mod 6 only (flag update uses t%6); equality
  d_30 = d_24 + 2 on all 262,144 labelled states then propagates by min-plus homogeneity ✓, so the
  checked minima for 9 ≤ n ≤ 30 extend to all n. For n ≡ 1 (mod 3) the nondeviant words are exactly
  the two 6-periodic words (both start flags on; they differ at mask 0), each with ⌊n/3⌋+1
  landmarks. Checked the symmetry claim: (1,0,0,8,0,0) is invariant under i ↦ −i mod 6, so for
  n = 6m+1 the column reflection fixes S; for n = 6m+4 the column map i ↦ 3 − i mod 6 composed with
  the row swap 1 ↔ 8 fixes S; both are automorphisms moving vertices, giving collisions ✓. Hence
  f(n) ≥ deviant minimum = ⌊n/3⌋+3 in that residue, and ≥ ⌊n/3⌋+2 otherwise ✓.
- Upper bound: splices are closed walks in the local automaton, so all windows stay legal ✓. Cross
  -column: with nonempty end columns and n ≥ 15 the maximum distance is max(x, n−1−x), so only
  mirror pairs can collide; with t the earliest mirror mismatch (t ≤ 2) and d = q − x ≥ n/2 − t ≥ 5,
  the far-shell counts differ by −A_t + A_(2x−q) = −A_t ≠ 0 ✓ (I re-derived this).
- Independent checks (my own scripts, scratch): (a) a numpy count of all words passing the
  same-column test, by cost, for n ≤ 25: 844,416 arcs; for n ≡ 1 (mod 3), n ≥ 7, exactly 2 words of
  cost ⌊n/3⌋+1, none of cost ⌊n/3⌋+2, next cost ⌊n/3⌋+3; for other n the minimum is ⌊n/3⌋+2 —
  matching the C++ "local"/"deviant" figures by a different method (counting instead of flags),
  10 s. (b) my own literal multiset check of the six bases with 0–14 splices (90 words, n up to
  104): all resolving with exactly the formula's size.

## 3. Edge cases and hypotheses

n = 9..14 use explicit witnesses (literal check) plus the certificate lower bound; n = 4..8 by
exhaustive enumeration in `verify_king4_upper.py`. The cross-column argument needs n ≥ 15 and is
only used there. Assertions must stay live (no `-DNDEBUG`).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Allikvere, arXiv:2607.28813 v1 (§19, Thm 1.3, Thm 1.4) | the question; f(3); finite data | PDF downloaded and read (§§1, 12, 18–19) |
| Farhan–Klavžar–Kuziak–Yero, arXiv:2607.10311, Problem 1 | context (supporting file) | via Allikvere's and Zelenskiy et al.'s description; not opened |
| Zelenskiy–Kovalska–Darmosiuk–Smorzhevsky, Zenodo 23509363 (added) | credit: Thm 1.1 (⌈n/(h−1)⌉), Thm 1.2 (dim ≥ 4) | PDF downloaded and read (abstract, §§1, 3, 8) |

## 5. Prior work

arXiv API `abs:"multiset dimension"` sorted by date (15 hits; newest: outer multiset dimension of
toroidal grids, Sept 2026; edge multiset dimension of hypercubes, Aug 2026): nothing on P_4 ⊠ P_n
after the source. Zenodo `"multiset dimension"` (18), `"king strip"` (4), `"2607.28813"` (0),
`multiset AND king` (4), `"strong product" AND "multiset"` (4), `"multiset resolving"` (7),
`"king grid" AND dimension` (4), `Allikvere` (41). Relevant: Allikvere's three deposits of July 2026
(the source's parts; Part III record 21609917 has only one version, created 2026-07-26T18:25:10
UTC); and **Zelenskiy, Kovalska, Darmosiuk, Smorzhevsky, "On the multiset dimension of rectangular
king grids", Zenodo 23509363, created 2026-10-20T18:48:37 UTC (single version)**. That paper proves
dim_m(P_h ⊠ P_n) ≥ ⌈n/(h−1)⌉ (so ⌈n/3⌉ at height 4, the correct slope), dim ≥ 4 for all n ≥ h ≥ 3,
and dim = 4 for 5 ≤ h ≤ n ≤ ⌊3h/2⌋−1; it does not determine the height-4 row (it quotes the
non-monotonicity of Allikvere's data as an open phenomenon). He Zixuan's "defective king strips"
note (24700751, 1 Dec 2026) concerns colourings, unrelated. Web search found nothing further.
Classification: NO-EARLIER-MATCH for the theorem (the exact formula for all n); the slope-1/3
lower bound was known before 2 December 2026 and is now credited. For the supporting file: its
companion "three landmarks never suffice" is Theorem 1.2 of the October paper (KNOWN-RESULT, now
credited in place); its fixed-height eventual quasi-affinity statement was not found there.

## 6. Reproducibility

Clean worktree, g++ 13, Python 3.13:
- `g++ -std=c++17 -O2 -o k4 checks/verify_king4_exact.cpp && ./k4` → n = 9..30 lines and "All
  262144 states at lengths 24 and 30 repeat with +2 weight", exit 0, 0.4 s (compile 1.5 s).
- `python3 checks/verify_king4_upper.py` → six base/splice lines, short exact 4..8, short witnesses
  9..14, exit 0, 0.2 s.
- `python3 checks/check_king_fold.py` (supporting file) → exit 0, 18 s.
- `python3 checks/verify_king_no_three.py '(> M N)'` (supporting file) fails as shipped with
  `OSError: libz3.so.4` (as in `review/replay-baseline.tsv`); with a symlink named libz3.so.4 to the
  pip z3 library on `LD_LIBRARY_PATH` it prints `(-1, '')` (UNSAT), 88 s.
- `checks/verify_finite_clumsy_l.py` is a helper library for the previous script; its own modes are
  not used by the entry; not run.
The main theorem rests on the first two only (THEOREM-CRITICAL). Added a Reproducibility section
with commands, runtimes and roles.

## 7. Changes made

- a934cde [Wave 52.5] Credit rectangular king-grid bounds; document replay
- [Wave 52.5] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` credit column for Wave 52.5: "Question: Allikvere (2026), arXiv:2607.28813 §19 (open; data to n = 18). Lower bound ceil(n/3): Zelenskiy, Kovalska, Darmosiuk, Smorzhevsky, Zenodo 23509363 (Oct 2026). Exact formula for all n new here."
- `review/replay-baseline.tsv`: the theorem-critical C++ check is not in the baseline; `verify_king_no_three.py` needs libz3 under the soname libz3.so.4 (or the script could use the `z3` Python module); `verify_finite_clumsy_l.py` is a library and should not be run without a mode.
- Rank 239 looks fine: it closes an explicitly open row with a full proof.
