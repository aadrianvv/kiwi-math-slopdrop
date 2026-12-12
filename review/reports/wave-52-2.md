---
id: Wave 52.2
rank: 153
path: results/discrete-geometry-and-tilings/wave-52-2-finite-free-l-classification/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — source's own bounds (Miller–O'Connor–Shank 2024, Lemma 3.9, Thms 3.10–3.11, Cor 3.12); no other treatment of Question 4.3 found
replay: PASS-AFTER-FIX
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The classification c(L_{a,b}) ∈ {2,3,4} with the stated regions answers Miller–O'Connor–Shank Question 4.3 in full; the critical-anchor reduction is correct, all 22 parametric Z3 queries are UNSAT in both encodings after a library-loading fix, and a cell-level search on all boards n ≤ 13 agrees.
---

## 1. Statement reviewed

For integers 1 ≤ a ≤ b, $L_{a,b}$ = L with legs of a+1 and b+1 cells (a+b+1 cells), packed on the n×n board, n = a+b+1, using translates and the four rotations (no reflections). A free packing is a valid (disjoint, on-board) set of copies to which no further copy can be added; c(a,b) is the least size of one. Claim: c = 2 iff b ≤ a+1 or (a,b) = (1,3); c = 3 iff (not the former and) b ≤ 2a+2 or (a,b) = (1,5); c = 4 otherwise; c = 5 never.

Source: Miller, O'Connor, Shank, *Clumsy packing of polyominoes in finite space*, PUMP J. Undergrad. Res. 7 (2024) 51–68 (doi metadata via OpenAlex), arXiv:2203.06675v1 (opened: definitions §2, §3.2, §4). Question 4.3 asks under which conditions c = 2, 3, 4, 5. The entry's conventions (board size, leg lengths, rotations only, maximality) match the source's Definitions 2.2–2.7 and 3.7 (the source counts rows from the top; this is a reflection of the whole board and does not change c). The entry answers the whole question. The journal page itself (journals.calstate.edu) returned a bot check and could not be opened; numbering checked in arXiv v1 (Question 4.3, §4.2), as in the entry.

## 2. Correctness

Read in full: the orientation table (recomputed the rotation (x,y)↦(−y,x) with normalization for orientations 0–3 and the anchor ranges [0,b]×[0,a] / [0,a]×[0,b]); the difference-rectangle formula for intersecting placements; the critical-anchor lemma (round down to the largest critical coordinate; a covering box would have to end before the original point, making r_i+1 a closer critical value — correct, and the rounded point stays in the domain); the lower-bound symmetry reduction (rotate the board so one tile has orientation 0; the other t−1 orientations form a multiset; 1+4+10 queries); the logic that UNSAT of the negated maximality formula over each case region proves the upper witnesses and UNSAT of the maximality formula proves the lower bounds. Read the script line by line against the text: shapes, anchors, pairwise disjointness, coverage at every in-domain critical anchor, case regions and witnesses all match the table. Checked non-vacuity: replacing the t = 2 region by a = b, and the t = 3 region by b = 2a+2, makes the queries SAT, and for (a,b) = (1,3) and (1,5) exactly some orientation patterns become SAT, as the exceptions require. A parse failure cannot produce a false UNSAT (an empty or truncated assertion set is SAT). Independent sanity search (cell bitsets, exhaustive over t ≤ 4 placements, reviewer's scratch code, not bundled): all 36 pairs with a+b+1 ≤ 13 agree with the formula. No error found.

## 3. Edge cases and hypotheses

a = b and b = a+1 (2 tiles); the exceptional pairs (1,3) and (1,5) have separate witnesses and are excluded from the corresponding lower-bound regions; a = 1 large b (pinwheel, value 4, consistent with the source's Corollary 3.12); t = 0 is excluded trivially (a tile fits on an empty board). The board size n = a+b+1 is the source's.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Miller–O'Connor–Shank 2024 / arXiv:2203.06675 | question, definitions, known bounds, conjectured values c(3,6)=3, c(2,7)=4 | arXiv v1 PDF opened and read (§§2, 3.2, 4); journal page blocked by a bot check, metadata (vol. 7, pp. 51–68, 9 Feb 2024) via OpenAlex |
| Google DeepMind, formal-papers-2022, `arxiv/2203.06675` (added) | background: Lean proofs of the source's Section 3 | README opened via raw.githubusercontent.com (github.com itself is not reachable from this environment) |
| Gyárfás–Lehel–Tuza 1988; Walzer–Axenovich–Ueckerdt 2014 (added, background) | none | bibliographic data from the source's reference list and OpenAlex |

## 5. Prior work

Queries. arXiv API (sorted by date): `all:clumsy` (only the source is relevant), `abs:"clumsy packing"`, `abs:"clumsy packings"`, `all:clumsy AND all:polyomino(es)` (source only), `abs:"maximal packing" AND abs:polyomino` (0). Semantic Scholar citations of arXiv:2203.06675: none. OpenAlex: source has 0 citations; `clumsy packing polyomino` returns the source, Walzer et al. (2013/2014), a Lean formalization record (Google DeepMind, 2 Dec 2026) and unrelated items. Zenodo API (newest, all authors): `"clumsy packing"`, `clumsy AND polyomino`, `"2203.06675"`, `"clumsy free packing"`, `polyomino AND "maximal packing"`, `pump.v7i0.3638`, `clumsy AND tromino` → 0 each; `polyomino` (59 hits) and `packing AND polyominoes` (3) — nothing on clumsy packing of L-polyominoes. Local copy of the 7,297 He records (grep `clumsy|polyomino|tromino|2203.06675|maximal packing|free packing`): 25 hits, none on this question. The four suggested L-tromino records were checked from their abstracts: 24798728 (L-tromino tilings of Aztec diamonds, transfer-matrix enumeration), 24809139 (entropy of L-tromino tilings), 24808521 (faultfree L-tromino tilings, Aanjaneya–Pal), 24807394 (bad pairs of removed cells, Ash–Golomb) — all are about tilings by L-trominoes, none about clumsy packings or L_{a,b}; no PDF comparison needed. 25026477 ("clumsy Latin fillings") and 25034657 (domino-packing number of polyominoes) are unrelated.

The DeepMind Lean formalization covers the source's proved Section 3 statements and explicit examples (its README notes that the five-piece construction of Theorem 3.11 needs 2 ≤ a < b and that Questions 4.1–4.5 are not formalized); it does not contain the classification. Classification NO-EARLIER-MATCH; the regions for c = 2, 3, 4 and the non-occurrence of 5 are what is new; c ≥ 2, c(a,a) = 2, c ≤ 5 and c(1,b) ≤ 4 are the source's.

## 6. Reproducibility

The 22 UNSAT queries are the proof (THEOREM-CRITICAL). As shipped, `checks/verify_finite_clumsy_l.py` failed to start in the campaign environment: it loads `libz3.so.4` by name, while only the z3-solver wheel (`libz3.so`, z3 5.5) is installed (baseline: exit 2 because it was run without its required `mode` argument). Ran first with a scratch symlink (all 22 UNSAT in both encodings), then fixed the loader to fall back to the wheel's library and re-ran: `upper`, `1`, `2`, `3`, each with and without `--dual`: exit 0, 7+1+4+10 lines `-1` (UNSAT) per encoding, 3.0 s total. Also emitted all 44 SMT-LIB files with `--artifacts` and re-solved them through the z3 Python API: all UNSAT. The bounded enumerations mentioned in the text (406 pairs through b = 28; 21,660 pairs) are not bundled; the text now says so. Replay commands, dependencies and expected output added to the proof file.

## 7. Changes made

- 48afc52 [Wave 52.2] Load libz3 from the z3-solver wheel when libz3.so.4 is absent
- 74f5b94 [Wave 52.2] State the source question, credit the source's bounds, document the replay

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `review/ARCHIVE-REQUESTS.md` §C row for Wave 52.2 can be closed: the script needs a mode argument (now documented) and, without a system libz3.so.4, the loader fix.
- `catalog.tsv` credit column (optional, adds the source's own bounds): "Answers Miller–O'Connor–Shank 2024 Q4.3 in full; c ≥ 2, c(a,a) = 2, c ≤ 5 and c(1,b) ≤ 4 are the source's Lemma 3.9, Thms 3.10–3.11, Cor 3.12. 22 symbolic QF_LIA obligations replayed in two encodings."
- Rank 153 looks appropriate: a complete answer to a stated (undergraduate-journal) open question, computer-assisted.
- Affects Wave 52.3: same script structure (needs the same loader fix).
