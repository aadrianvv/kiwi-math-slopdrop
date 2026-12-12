---
id: Wave 41.7
rank: 250
path: results/graphs-and-algorithms/wave-41-7-sweepout-counting-hardness/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: KNOWN-RESULT — Arenas–Schild–Subercaseaux, arXiv:2606.29157 v1 (28 June 2026) §7: split-graph #P-hardness of counting successive vertex orderings by the same construction
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The #P-completeness of counting non-disconnecting deletion orders on connected split graphs is correct and already stated (with the same construction) in arXiv:2606.29157 v1 §7; the entry correctly presents itself as a companion; header category and two citations made precise; replay passes.
---

## 1. Statement reviewed

Counting orderings of the vertices of a connected graph whose deletion never disconnects the
remaining graph (equivalently, by reversal, successive vertex orderings: every prefix induces a
connected subgraph) is #P-complete under polynomial-time Turing reductions, already for connected
split graphs. Source: MO 419579 (D. Thurston, 4 April 2022, "Can this be computed in any reasonable
way?"); I read the question and all comments via the Stack Exchange API — there are no answers.
Hardness answers the question negatively (unless FP = #P) without giving an algorithm, as the
entry says. Catalog/ranking text describes it as a verification companion for a known result,
which is accurate. The proof file header said "Result on Externally Posed Problem" while the
catalog says "Prior-Result Companion"; I aligned the header. No Lean entry (the
lefttosolve.com page for MO 419579, read on 12 Dec 2026, has a Lean statement of the subset
recursion only, marked there as a mis-stated version).

## 2. Correctness

Read in full. Leaf interpolation: for an SVO of H with r at position p, the L labelled leaves can
be placed after r in L!·C(N−p+L, L) ways; for p = 1 the extra "leaf, then r" orders number
L!·C(N+L−2, N−1); the total divided by L! has degree ≤ N−1 with leading coefficient
2R/(N−1)! (R = rooted count) ✓. Probability formula: integrating copy times gives
Π_j (1−x_j)^{m c_j}; with y = 1 − x and successive integration of y_N, …, y_1 the j-th
denominator is (N−j+1) + m C_j ✓; one simplex per candidate order, no N! ✓. Limit: a term is
Θ(m^{−k}) with k = number of candidates before full cover ≥ h; k = h exactly for orders starting
with an exact cover, giving Π_{j≤h} 1/(3(h−j+1)) · 1/(N−h)! per order, and h!(N−h)! such orders
per cover, so m^h P(m) → #X3C/3^h ✓. Clearing: the pairs (a, b) = (N−j+1, C_j) with b ≥ 1 are
distinct within one term and all occur in Q(m) = Π_{a≤N, b≤M}(a + bm) ✓, so QP is a polynomial
of degree ≤ NM and its coefficient of degree NM − h is q·#X3C/3^h ✓. Sizes polynomial ✓.

## 3. Edge cases and hypotheses

Uncovered elements (would give isolated copies) and N < h are handled before the reduction ✓;
L = 0 term vanishes for N ≥ 2 ✓; split structure (clique: r and candidates; independent: copies
and leaves) ✓; connectivity ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Arenas–Schild–Subercaseaux, arXiv:2606.29157 v1 §7, v2 §8 | the same theorem and method | v1 and v2 HTML fetched; §7 of v1 and §8 of v2 read (split-graph remark); v1 dated 28 Jun 2026 02:37 UTC, v2 4 Nov 2026 |
| Hunt–Marathe–Radhakrishnan–Stearns, SIAM J. Comput. 27 (1998) 1142–1167, Cor. 3.11 | #X3C is #P-complete | scanned PDF at the linked URL opened (first page and p. 1156); citation completed |
| MO 419579 | the question | fetched via API |
| lefttosolve.com/p/mo-419579 | "public formal subset recursion" | page fetched; statement is the subset recursion plus evenness |

## 5. Prior work

Known before this collection: arXiv:2606.29157 v1 (28 June 2026), whose concluding §7 says "a
straightforward modification of the proof gives #P-hardness for split graphs … turn the root
vertex together with all set vertices into a clique … the reduction from rooted to unrooted SVOs
also preserves this structure, as it only adds leaves adjacent to the root"; v2 §8 repeats this.
The entry's construction is this one. Other work: Agrawal–Erturk–Louis, arXiv:2604.07408 (exact
inclusion–exclusion formula for the number of SVOs; no hardness). Zenodo: `"419579"` (0),
`"sweepout number"` (0), `"successive vertex orderings"` (1: a code repository by P. Agrawal,
July 2026), `"connected vertex orderings"` (0), `sweepout AND "#P"` (2, unrelated),
`"split graphs" AND "#P" AND ordering` (1, unrelated). Classification KNOWN-RESULT; the entry
already says so and claims only an exposition. The credit line in the file now gives authors,
title, date and the exact location.

## 6. Reproducibility

`python3 checks/sweepout-hardness-replay.py` → one line ending "all pass", exit 0, 0.6 s. The
theorem does not depend on it (SANITY-ONLY). It does not exercise the Q(m) interpolation step;
that step is elementary. Added a one-paragraph reproducibility note.

## 7. Changes made

- d5e0d69 [Wave 41.7] Make the prior-work credit precise; fix category and X3C citation
- [Wave 41.7] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` credit column for Wave 41.7: "Known theorem: Arenas, Schild, Subercaseaux, arXiv:2606.29157 v1 (28 June 2026), sec. 7 (v2 sec. 8); same construction. #X3C hardness: Hunt, Marathe, Radhakrishnan, Stearns (1998)."
- Rank 250: as a companion to a published-preprint theorem it carries no new mathematics; a rank near the bottom of the list would be consistent with that.
