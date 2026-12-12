---
id: Wave 7.4
rank: 112
path: bijections-and-methods/wave-7-4-parking-function-simplex-matrix-bijection/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — Minkowski decomposition is Bayer et al. (DCG 2026, arXiv:2403.07387, Prop. 2.13 at b = 1); one fine cell per draconian type is Postnikov (arXiv:math/0507163, §§9, 14); new is the explicit staircase triangulation and simplex–matrix reading asked in Problem 5.4
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The bijection (fine mixed cell of the draconian type of the rows, then the staircase path read in row order) between maximal simplices of an explicit unimodular triangulation of PF_n and two-ones-per-row matrices with positive permanent is correct; the two structural ingredients were uncredited prior results (Bayer et al.; Postnikov), now credited.
---

## 1. Statement reviewed

For n ≥ 2, fix generic heights on the triangles T_ij = conv(0, e_i, e_j) (1 ≤ i < j ≤ n) and
vertex orders 0 < e_i < e_j; the coherent fine mixed subdivision of PF_n − 1 = Σ T_ij, refined by
staircase triangulations of its product cells, is a unimodular triangulation of PF_n, and its
maximal simplices are in explicit bijection with n×n 0/1 matrices with two ones per row and
positive permanent (row r ↦ the factor advanced at step r of the staircase path in the cell of
the row multiset's type). Source (fetched, arXiv 2212.06885 v2; Ann. Comb. 28 (2024) 575–613):
§5.1, Problem 5.4, posed conditionally on Conjecture 5.2 (regular unimodular triangulation),
asks for a bijection between the simplices of *a* unimodular triangulation and these matrices
(Theorem 2.9(vii)). The entry supplies one triangulation (regularity not claimed) and the
bijection; this matches the question's wording. Conjecture 5.2 itself was settled by Bayer et al.
(arXiv:2403.07387, via Backman–Liu), which the file already mentioned.

## 2. Correctness

Read in full: support-function proof of the Minkowski decomposition (summation by parts; maximizer
is a translated parking function; values Σ_{j≤h} w_{i_j}(n−j) agree); lower-face structure of
the fine mixed subdivision, independence of component directions under generic heights; the
direction matrix as reduced incidence matrix of a spanning tree on {0,…,n} (det ±1); the
volume-coefficient argument (scaling invariance, splitting into copies gives N_d = squarefree
coefficient = mixed volume; monotonicity squeeze to 1 for Hall-admissible types; O(t^{k−1})
vanishing otherwise); staircase triangulation by sorting cumulative barycentric coordinates,
restriction to faces, unimodularity; gluing across cells (common face is the product of
F_i ∩ F'_i). Bijection and inverse: each factor (ij) is advanced d_ij = dim F_ij times; counts
match (n!/Π d_ij! paths per cell = row arrangements of the multiset). Cross-check (scratch): the
number of matrices equals the source's Theorem 2.9(iii) for n = 2..5 (1, 24, 954, 59040).

## 3. Edge cases and hypotheses

n = 1 excluded correctly (PF_1 a point; no 1×1 matrix with two ones). Repeated rows (d_ij ≥ 2)
handled by the multiset type and the path. "Positive permanent" ⇔ SDR of the row pairs ⇔
Postnikov's dragon marriage condition for the sets {0,i,j}.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Hanada–Lentfer–Vindas-Meléndez, arXiv:2212.06885 / Ann. Comb. 28 (2024) | Problem 5.4, Thm 2.9(vii), Conj. 5.2 | opened, §2.9 and §5.1 read |
| Bayer et al., arXiv:2403.07387 / DCG 76 (2026) 339–377 | Minkowski decomposition (Prop. 2.13 in arXiv v1; cited as Prop. 2.14 by Hill et al., probably the journal numbering), regular unimodular triangulation via Backman–Liu | opened, Prop. 2.13 and the paragraph before it read; specialization to b = 1 computed |
| Hill–Luo–Trinh–Vindas-Meléndez, arXiv:2607.15503, Cor. 6.1 | explicit decomposition Σ Δ_{i} + Σ Δ_{i,j,n+1} | opened, read |
| Postnikov, arXiv:math/0507163 (IMRN 2009) | Prop. 5.4, Thm 9.3 and its mixed-volume proof, Lemmas 14.2, 14.7, 14.8, proof of Thm 11.3 | opened, those passages read |
| Liu–Thawinrak, arXiv:2512.14199, Cor. 7.7 | volume via draconian sequences | opened, read |
| Postnikov link in the original file (fine mixed subdivisions) | standard facts | same paper |

## 5. Prior work

Queries: arXiv API `abs:"parking function polytope"`, `abs:"parking function polytopes"`
(2403.07387, 2512.14199, 2607.15503, 2607.03854, 0806.0440), `all:"parking function" AND
all:triangulation`, `all:"positive permanent" AND all:parking` (none); full-text greps of
2403.07387, 2512.14199, 2607.15503 for "triangulat", "permanent", "Problem 5.4", "draconian",
"Minkowski". Findings: §1 of the entry is Bayer et al.'s decomposition at b = 1; §2 is
Postnikov's one-fine-cell-per-draconian-sequence theorem (the entry re-proves it by mixed
volumes); the volume identity is in Liu–Thawinrak. No paper gives the explicit simplex–matrix
bijection or mentions Problem 5.4 as solved. NEW-EXTENSION: what is added is the assembly into
one explicit unimodular triangulation with a row-order reading.

## 6. Reproducibility

No computation used or bundled; added a Reproducibility line recording the scratch volume
cross-check above.

## 7. Changes made

- 42dd086 [Wave 7.4] Quote Problem 5.4; credit Bayer et al. for the decomposition and Postnikov for the cell structure
- (this commit) [Wave 7.4] Add review report

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` scope/credit column replacement: "Credits Bayer et al.
(DCG 2026) for the Minkowski decomposition and regular unimodular triangulations (via
Backman–Liu), Postnikov (IMRN 2009) for the one-fine-cell-per-draconian-type structure, and
Liu–Thawinrak for the volume formula; retained contribution is the explicit simplex–matrix
bijection of Problem 5.4 for one explicit (not necessarily regular) unimodular triangulation."
RANKING blurb: replace "The volume and existence of a triangulation were known." by "The volume,
the Minkowski decomposition, the fine-cell structure (Postnikov) and regular unimodular
triangulations (Bayer et al.) were known." Rank 112 looks somewhat high: both structural
ingredients are in the literature and the new step is a direct assembly.
