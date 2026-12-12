---
id: Wave 34.8
rank: 165
path: results/enumerative-combinatorics/wave-34-8-rook-polynomial-projections/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: PARALLEL-WORK — same 3×5 witness pair and negative answer in Z. He, Zenodo 25030476 (created 2026-12-10 03:23 UTC); dimension classification only in the entry
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The negative answer to MO 491249 (equal ordered projections, rook polynomials 1+9t+22t²+14t³ vs …+15t³) and the exact dimension classification are correct; He's Zenodo note created 10 Dec 2026 03:23 UTC has the identical 3×5 pair with a dilation family but not the classification.
---

## 1. Statement reviewed

Boards with bounding box m×n (all rows and columns nonempty), rows and columns intervals,
edge-connected. (a) Equal ordered projections h, v do not determine the rook polynomial. (b) A
counterexample with bounding box m×n exists iff m,n ≥ 3 and (min ≥ 4 or max ≥ 5). (c) For equal
projections r_0, r_1, r_2 agree and Δr_3 = ΔS, S = Σ_{occupied (i,j)} h_i v_j. Statement block added.

Source: MO 491249 (Chess, 18 Apr 2025; fetched through the StackExchange API; no answers, no
comments returned). The question asks for "any reference that describes a method to compute the
rook polynomial of a general convex polyomino (in terms of its projection vectors)", on the false
premise that projections determine a convex polyomino. The entry's "no" (via (a)) answers the
question as titled ("Is the rook polynomial … determined?"); (b), (c) go beyond it.

Lean (SCOPES.md row: 🟡, `KiwiLean/Wave34_8.lean`, statement read): `projection_counterexample` —
∃ D E : Board 3 5, Convex ∧ Connected (both), equal `horizontal` and `vertical`, coefficient 3 equal
to 14 and 15, polynomials unequal. Convex = row and column intervals, Connected = reflexive-transitive
closure of edge adjacency from a root, `rookCount` = partial injective row→column maps on cells. This
is exactly part (a) with the entry's 3×5 pair. Badge and "Checked scope" ("the dimension
classification is not formalized") are accurate.

## 2. Correctness

Lean covers (a). Read in full the uncovered parts (b), (c):
- (c): inclusion–exclusion for independent triples of the line graph L of the row/column bipartite
  graph: C(E,3) − (E−2)e + Σ C(deg_L,2) − #K_3(L), checked term by term; K_3(L) are row/column stars
  (bipartite), so Σ C(h_i,3) + Σ C(v_j,3); deg_L(i,j) = h_i + v_j − 2; expanding
  Σ C(h_i + v_j − 2, 2) leaves only Σ h_i v_j position-dependent. Correct.
- Witnesses recomputed by hand: 3×5 projections (3,4,2)/(2,2,2,2,1), S(A) = 15+32+8 = 55,
  S(B) = 18+32+6 = 56, Δr_3 = −1 ✓; 4×4 projections (2,3,3,1) both ways, row differences of column
  sums (1,−1,1,−1) ✓, convexity and row overlaps ✓.
- Families: 3×(5+s) with column 3 (pattern 110) repeated: Δ = (3+s)(−1) + (4+s)·0 + 2·1 = −1−s ✓;
  (4+r)×(4+s) with column 2 (1110) repeated and r singleton rows in column 2 prepended: column 2 and
  new rows have identical incidences in both boards, Δ = (2+s) − (3+s) + (3+s) − 1 = 1+s ✓;
  convexity (column 2 becomes 1^r 1110, repeats 0^r 1110) and connectivity ✓; transposes ✓.
- "Only if": dims ≤ 2 have r_k = 0 for k ≥ 3 and r_0..r_2 fixed ✓; 3×3, 3×4 by the computation
  (§6); 4×3 by transposition ✓.
No error.

## 3. Edge cases and hypotheses

Bounding-box convention (every row and column nonempty) made explicit; it is what the enumeration
and the families use. Translation is irrelevant. Ordered (not sorted) projections as in the source.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 491249 | question | opened (StackExchange API: body; no answers/comments) |
| He, Zenodo 25030476 (added) | — (same counterexample) | PDF opened and read in full (4 pp.) |
| Chrobak–Dürr, arXiv:cs/9906021, IPL 69 (1999) 283–289 (added) | context: reconstruction | abstract and metadata |
| Barcucci–Del Lungo–Nivat–Pinzani, TCS 155 (1996) (added) | context: non-unique reconstruction | not opened; reference as cited by He (via Dulio et al. §2.1) and Chrobak–Dürr's abstract |

## 5. Prior work

arXiv API: `abs:"rook polynomial" AND abs:polyomino` (5: Qureshi–Rinaldo–Romeo-type Hilbert-series
papers and switching rook polynomials; none on projections), `abs:rook AND abs:projections` (3,
unrelated), `all:491249` (0). Zenodo API: `"rook polynomial" polyomino` (63; top hit relevant:
**He 25030476**, created 2026-12-10 03:23 UTC; other He polyomino/rook notes unrelated), `"491249"`
(0 relevant), `"rook polynomial" projections` (noise). Local He records: `rook` (24),
`polyomino…projection` (2: 25030476 and an unrelated dual-convex enumeration).

PDF comparison with He 25030476 (created 2026-12-10 03:23:59 UTC, inside the window 2 Dec –
10 Dec 07:26 UTC): same definitions (connected row- and column-convex polyominoes, ordered
projections), **identical 3×5 pair** (row intervals [1,2],[1,4],[3,5] vs [4,5],[1,4],[1,3]
bottom-to-top = the entry's A, B), same polynomials, negative answer (Thm 1), with a three-row formula
r_3 = |C1||C2||C3| − |C1∩C2||C3| − |C3∩C2||C1|. Only in He: column dilation A_s, B_s with
r_3 = 24s³ − 10s² vs 24s³ − 9s² (Thm 2, boards 3×5s), the O(mn 2^min(m,n)) DP for a known board,
reconstruction references. Only in the entry: the 4×4 pair, the families giving every admissible
dimension, the exhaustive 3×3/3×4 negative check, hence the exact dimension classification, and the
general Δr_3 = ΔS identity. Classification PARALLEL-WORK.

## 6. Reproducibility

`python3 checks/rook_projections.py` from the entry directory: exit 0, 0.03 s, output as recorded in
the file (68 / 222 convex boards; 57 / 190 projection pairs; 56 family members), matching the
baseline. Code read: `convex` checks nonempty interval rows and columns and overlapping consecutive
rows (equivalent to edge-connectivity for such boards); rows are enumerated as all nonempty
intervals, so every convex board with a 3×n bounding box is reached; `rook` (mask DP) is
cross-checked with brute force on the witnesses; equality of full polynomials is asserted per
ordered projection pair — this tests the claim, not a proxy. Theorem-critical part: the 3×3 and
3×4 enumeration. Reproducibility section added (Python ≥ 3.10 needed for `int.bit_count`).

## 7. Changes made

- 9c7c7bb [Wave 34.8] Credit He's Zenodo note for the same 3x5 counterexample; state the theorem and prior reconstruction work

## 8. Open gaps and coordinator requests

No mathematical gap. What is only in the entry: the exact dimension classification (4×4 pair,
(4+r)×(4+s) and 3×(5+s) families, exhaustive 3×3/3×4) and the ΔS identity; the headline negative
answer and its witness pair are in He's note. Requests:
- `catalog.tsv` credit column: "Same 3×5 witness pair and negative answer: Z. He, Zenodo 10.5281/zenodo.25030476 (created 10 Dec 2026, 03:23 UTC), with a column-dilation family. Non-unique reconstruction of convex polyominoes: Barcucci–Del Lungo–Nivat–Pinzani (1996); Chrobak–Dürr (1999). Only here: exact dimension classification and the r3-difference statistic."
- `catalog.tsv` scope / `RANKING.md` blurb: "MO491249: ordered projections do not determine the ordinary rook polynomial of convex polyominoes (same witnesses as He's Zenodo note of 10 Dec 2026); exact classification of the board dimensions admitting a counterexample."
- Rank 165: the headline is shared with He's note and the remaining content is modest; leave or move slightly down.
