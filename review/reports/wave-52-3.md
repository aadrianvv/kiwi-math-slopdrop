---
id: Wave 52.3
rank: 153
path: results/discrete-geometry-and-tilings/wave-52-3-finite-free-t-classification/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — source's own bounds (Miller–O'Connor–Shank 2024, Thms 3.16–3.17); no other treatment of Question 4.4 found
replay: PASS-AFTER-FIX
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: Wave 52.2 (critical-anchor lemma)
summary: The classification of c(T_{a,b}) ∈ {2,3,4} answers Miller–O'Connor–Shank Question 4.4 in full; shapes, witnesses and case regions match the text, all 28 parametric Z3 queries are UNSAT in both encodings after a library-loading fix, and the bundled cell enumerator agrees for all a,b ≤ 10.
---

## 1. Statement reviewed

For integers a,b ≥ 1, $T_{a,b}$ = a row of 2a+1 cells with a stem of b cells under its middle cell (2a+b+1 cells), packed on the n×n board, n = 2a+b+1, by translates and the four rotations (no reflections); c(a,b) = least size of a maximal (non-extendable) valid packing. Claim: for a ≥ b, c = 2 iff 2a ≤ 3b+1, c = 3 iff 3b+1 < 2a and a ≤ 2b+1, c = 4 iff a ≥ 2b+2; for b > a, c = 2 iff b ≤ 2a+1 or 3a+1 ≤ b ≤ 4a+1, c = 3 iff 2a+2 ≤ b ≤ 3a or 4a+2 ≤ b ≤ 6a+2, c = 4 iff b ≥ 6a+3. Source: same paper as Wave 52.2 (arXiv:2203.06675v1 opened: Definition 3.13, Theorems 3.16–3.17, Figure 13 text, Question 4.4 in §4.3), which asks when c = 2, 3, 4. Conventions match (the entry's y-axis points up and the stem up from the bar: a reflection of the whole board, which does not change c). The entry answers the whole question and says that Question 4.5 is not treated. Statements credited to the source (c(a,a) = 2, 2 ≤ c ≤ 4, the T_{4,3} three-tile example) checked in the source.

## 2. Correctness

The method is that of Wave 52.2 (lemma and reduction read in full there). Here read in full: the four shapes (recomputed the rotation (x,y)↦(−y,x) and normalization for each orientation; anchor domains [0,b]×[0,2a] and [0,2a]×[0,b]); the script's shape/anchor data against the text (diff against the L script: only shapes, domains, the constraint a ≥ 1, b ≥ 1 with no ordering, case regions and witnesses differ); each of the 13 upper witnesses against the table (the parameter regions in the script equal those of the table; together with the diagonal they cover every (a,b) of each c-region, and the two four-tile queries cover a ≥ b and b > a); the lower-bound regions (t = 2 region = complement of the c = 2 region, t = 3 region = the c = 4 region, t = 1 everywhere). Non-vacuity: replacing the t = 2 region by a = b, or by 3a+1 ≤ b ≤ 4a+1, and the t = 3 region by a c = 3 region, makes the queries SAT. The bundled enumerator's search was read: it branches on the chosen tile blocking a fixed surviving placement, which is exhaustive, and asserts maximality of the packing it returns. No error found.

## 3. Edge cases and hypotheses

a = b (2 tiles); a = 1 (the bands b ≤ 3 → 2, b = 4,5 → 2 via 3a+1 ≤ b ≤ 4a+1, b = 6..8 → 3, b ≥ 9 → 4; the empty band 2a+2 ≤ b ≤ 3a is handled since its query region is then empty); boundary values b = 2a, 2a+1, 4a+2 have their own witnesses. All agree with the enumeration for a,b ≤ 10.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Miller–O'Connor–Shank 2024 / arXiv:2203.06675 | question, definitions, Thms 3.16–3.17, T_{4,3} example | arXiv v1 PDF opened and read; journal page blocked by a bot check, metadata via OpenAlex |
| Wave 52.2 | critical-anchor lemma | reviewed (report wave-52-2.md) |
| Google DeepMind formal-papers-2022, `arxiv/2203.06675` (added) | background: Lean proofs of Thms 3.16–3.17 | README opened via raw.githubusercontent.com; github.com itself not reachable |

## 5. Prior work

Same searches as Wave 52.2 (arXiv `clumsy` queries, Semantic Scholar/OpenAlex citations, Zenodo `"clumsy packing"`, `clumsy AND polyomino`, `"2203.06675"`, `"clumsy free packing"`, `pump.v7i0.3638`: 0 relevant), plus Zenodo `"T-polyomino"` (0), `"T polyomino"` (0), `T-polyomino AND packing` (604 hits, none relevant in the newest 25) and a grep of the local He records for `T[- ]polyomino|T-shaped|T-tetromino|Miller|O'Connor|Shank` (only false positives). The DeepMind formalization covers the source's Section 3 only. Classification NO-EARLIER-MATCH: the regions, including the non-monotone second 2-tile band and c(4,3) = 2, are new; c(a,a) = 2 and 2 ≤ c ≤ 4 (and the four-tile witness) are the source's.

## 6. Reproducibility

`verify_finite_clumsy_t.py` (THEOREM-CRITICAL) hard-coded `libz3.so.4` like Wave 52.2 and failed to load in the campaign environment; same loader fix. After it: modes `upper`, `1`, `2`, `3`, with and without `--dual`: exit 0, 13+1+4+10 UNSAT lines per encoding, 4.8 s total; the 56 emitted SMT-LIB files were used for the non-vacuity tests above. `finite-clumsy-t.py` (SANITY-ONLY): exit 0, 0.7 s, 100 lines for 1 ≤ a,b ≤ 10 (baseline last line `10 10 (2, …)` reproduced); compared every value with the table: 0 mismatches. The text referred to a nonexistent `FINITE-FREE-L-CLASSIFICATION.md` and a `Screens/` path; both fixed. Replay commands added.

## 7. Changes made

- 752ae68 [Wave 52.3] Load libz3 from the z3-solver wheel when libz3.so.4 is absent
- d56cf4f [Wave 52.3] State the source question, credit the source's bounds, fix stale paths, document the replay

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `review/ARCHIVE-REQUESTS.md` §C row for Wave 52.3 can be closed (mode argument documented; loader fixed).
- `catalog.tsv` credit column (optional): "Answers Miller–O'Connor–Shank 2024 Q4.4 in full; c(a,a) = 2 and 2 ≤ c ≤ 4 are the source's Thms 3.16–3.17. 28 parametric QF_LIA checks in two encodings; cell enumeration agrees for a,b ≤ 10."
- Rank 153 (shared with Wave 52.2) looks appropriate.
