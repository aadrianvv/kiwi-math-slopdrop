---
id: Audit A4
rank: 1831
path: results/discrete-geometry-and-tilings/audit-a4-connected-clumsy-palette-density/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NEW-EXTENSION — extends Walzer–Axenovich–Ueckerdt (Comput. Geom. 2014) Thm. 4 / Lemma 1 from one connected polyomino to mixed connected palettes of size ≤ k
replay: formalization/replays/check-audit-a4-cold.sh — strict 42-module cold replay, 65 allowed-axiom reports
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The forest/surplus-charge proof that every palette of connected polyominoes with ≤ k cells has clumsiness ≥ k/Q_k (sharp by the WAU L) is correct; fixes were a missing formal statement, the exact source question (paper §4 and the authors' talk), and an internal "Wave 52" credit that does not resolve.
---

## 1. Statement reviewed

For every k ≥ 1 and every finite palette D of edge-connected polyominoes with at most k cells
(translates only), every maximal packing has lower occupied density (over centred n×n squares)
≥ k/Q_k, Q_k = k² − ⌊(k−1)/2⌋² − ⌈(k−1)/2⌉²; equality for one L (periodic). Hence
min_D clum(D) = k/Q_k over such palettes.

Source: WAU 2014 §4 (fetched, KIT preprint) asks "What is the smallest clumsiness of a set
consisting of polyominoes of order k?"; the authors' talk (fetched, PDF p. 43) asks "What is
the clumsiest set of polyominoes each of size at most k?". In the source polyominoes need not be
connected (their Fig. 7 left is disconnected), so the entry answers the connected restriction,
for sizes ≤ k (which contains the order-k version). The header said this; it was correct in
substance. Added a Statement section with definitions and the quotations; the scope line's
"aperiodic examples" credit (irrelevant — WAU Thm 2 is not used) was replaced by the actual
credited ingredients.

## 2. Correctness

Read in full: the forest count (projection injective on vertices and edges of each fiber, so
δ_AC ≥ 0 is the excess component count); (1) by incidence counting with O(n) boundary error;
derivation of (2) (P ≤ d² − H² − V², H + V = d − P; re-derived); odd case (f increasing, s ≤ k);
even case: s > k−1 (f(k) − f(k−1) > 1/2 > 1/(2k)), |m| < 1 (m² < s/k ≤ 1), elimination of
sizes b ≤ k−1 (re-derived the chain to k/2 + 1 − 1/(k−1) < Q_k/k, k = 2 included);
surplus charge (3) (one charge per anchor, because the charging tile owns the fixed cell
y + z); straight-run charge (4) (Hall with list sizes 1..ℓ−a; leftmost blocker uncharged);
Case 1 (differing step words ⇒ δ_AC ≥ 1 for every A realizing z, others covered by (3), so
surplus + deficits ≥ P, giving P(Q_k − 1/2) ≥ 1); Case 2 (zero self-deficit ⇒ adjacency
graph is a tree via the all-edges-vs-tree fiber count; unit-step fiber contiguity via the
forbidden unit square; e_C ≥ P(u_C − m)/2 with span_x A ≤ h_A; u_C + m(u_C − 1) ≥ 1). All OK.
The choice of C with m·u_C ≥ 0 is valid (m is the p-weighted mean of the odd, nonzero u_A).
Recomputed (scratch, not bundled; exact arithmetic) for k = 1..15: Q_k = 2M + 1; the L map
x − (a+1)y mod Q_k is nonzero on all nonzero differences (disjointness) and onto Z_Q_k from
L − L (maximality); Q_k/k = f(k) (odd) and f(k) − 1/(2k) (even).

## 3. Edge cases and hypotheses

k = 1: Q = 1, density 1 (trivial). k = 2: 2/3, consistent with GLT. Palettes containing smaller
sizes are handled (elimination step); palettes with no size-k type are excluded by s > k−1.
P > 0 follows from (1). Lower density (liminf) is used, which implies the source's limsup
convention. Rotations are not used, matching the source.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Walzer–Axenovich–Ueckerdt, Comput. Geom. 47(1) (2014) 52–60, doi 10.1016/j.comgeo.2013.08.011 (Zbl 1284.05057) | single-shape bound, L witness, Lemma 1 tree method, §4 question | KIT preprint opened and read (§1, Lemma 1, Thm 4 proof, §4); DOI resolves to Elsevier (not read there); bibliographic data from zbMATH. Fig. 8 caption "8/19" is a typo for 8/39 (noted in file) |
| Axenovich–Ueckerdt–Walzer talk (kam.mff.cuni.cz MCW slides) | open question "each of size at most k" | opened, p. 43 read (rendered) |
| Gyárfás–Lehel–Tuza, Discrete Math. 71 (1988) 33–46 | k = 2 | opened (renyi.hu PDF), abstract and intro read |
| Goddard, Discrete Math. 137 (1995) 361–365 | domino mistilings | not opened; existence via WAU ref. [6] |
| "Wave 52" (original text: "Wave 52 proved the odd-case lower bound for arbitrary connected palettes.") | odd case | does not resolve to any entry in the repository (Wave 52.2–52.5 are other results). Not needed: the odd case follows from (2) in this file; reworded to say so |

## 5. Prior work

Queries: arXiv API `all:clumsy` (50 results; relevant: 2203.06675 Miller–O'Connor–Shank finite
boards, 1807.05041 clumsy packings of graphs); web searches "clumsy packing polyominoes set of
connected polyominoes order k minimum clumsiness", "\"clumsiest set of polyominoes\" OR
clumsiness polyomino palette mixed set lower bound connected", and a WAU-citing query; zbMATH
`clumsy packing` / API `clumsy` (GLT 1988, WAU 2014, Miller–O'Connor–Shank 2024 Zbl 1534.05022,
clumsy graph packings 2019, pentagon packings 1994). None treats mixed palettes in the plane;
the talk lists the question as open. Classification NEW-EXTENSION: WAU prove the single
connected polyomino case and supply the extremal L; the entry adds the palette lower bound.

## 6. Reproducibility

No computation in the proof; none bundled. Added a one-line Reproducibility section. The exact
attainment/identity check above (k ≤ 15, < 1 s) was scratch only.

## 7. Changes made

- 4e8c172 [Audit A4] Add statement, source question and prior-work credit; drop unresolvable Wave 52 dependence
- (this commit) [Audit A4] Add review report

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` scope/credit column replacement: "Credits Walzer–Axenovich–
Ueckerdt (Comput. Geom. 2014) Thm. 4 and Lemma 1 for the sharp single-connected-polyomino
bound, its L-shaped extremal packing and the spanning-tree difference count, and Gyárfás–
Lehel–Tuza (1988) for k = 2. Scoped to the connected restriction of the open question
"clumsiest set of polyominoes each of size at most k" (paper §4; authors' talk): sharp minimum
over palettes of connected polyominoes with at most k cells (not the exact clumsiness of each
individual palette; palettes containing disconnected polyominoes unclaimed)." RANKING blurb:
replace "(including even sizes and the aperiodic regime)" by "(all k; extends the authors'
single-polyomino Theorem 4)". Archive request: what was "Wave 52"? Rank 44 looks reasonable.

## Ranked-closure campaign audit (2026-12-25)

Added `audit_a4_ranked_closure`, packaging the universal lower-density bound for every finite nonempty connected mixed palette and every infinite maximal translational packing together with an explicit Unit palette whose actual occupied-square density tends to `k/Qₖ`. The statement uses actual connected finite cell sets and contains no periodicity hypothesis.

The strict 42-module cold replay exited zero with 65 reports using only `propext`, `Classical.choice`, and `Quot.sound`. Disconnected palettes and prescribed rotational orbits remain outside scope. See `formalization/AUDIT-A4-SCOPE.md`.
