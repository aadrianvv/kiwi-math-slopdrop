---
id: Wave 54.4
rank: 183
path: partials/wave-54-4-weak-dual-leaf-cycle-ratios/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Higashitani–Matsumoto (DM 346 (2023), arXiv 2105.02361) §5 question; their L_m already gives the l=2 case of the even/odd lower bound
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For every fixed number l ≥ 2 of weak-dual leaves the maximal odd/even and even/odd cycle ratios of 2-connected outerplanar graphs with N bounded faces are Θ(N^{l−2}) and Θ(N^{⌊l/2⌋}), with leading constant 2/l^{l−1} for the first when l ≥ 3; all steps check, and the catalog line understates the scope (the constant is proved).
---

## 1. Statement reviewed

For fixed ℓ ≥ 2, over 2-connected outerplanar graphs with N bounded faces whose weak dual has ℓ
leaves: max c_o/c_e = Θ_ℓ(N^{ℓ−2}) and max c_e/c_o = Θ_ℓ(N^{⌊ℓ/2⌋}) (ratios with positive
denominator); for ℓ ≥ 3, max c_o/c_e = (2/ℓ^{ℓ−1} + o(1)) N^{ℓ−2}; with even outer face, max
c_o/c_e = Θ(N) for ℓ ≥ 3.

Source: Higashitani–Matsumoto, arXiv 2105.02361 v1 (PDF read), published Discrete Math. 346(4)
(2023) 113285 (journal text not opened; arXiv HTML §5 link in the file resolves). §5 asks to
"evaluate the ratio using the number of leaves of a dual tree" — open-ended. The entry gives the
asymptotic order of both maxima at fixed ℓ, which is a reasonable reading of "evaluate"; it does
not give exact maxima or the c_e/c_o constant, and says so. The file's header scope line is fine;
the catalog's "sharp constants ... not addressed" is inaccurate (see §8).

## 2. Correctness

Read in full (no computation involved):
- Reduction: cycle ↔ nonempty subtree of the weak dual; parity = number of odd faces mod 2.
  Realization of any marked tree by attaching polygons of size ≤ 2deg+5 with prescribed parity
  along unused sides: correct (simple, 2-connected, weak dual and parities as prescribed).
- c_o/c_e upper: subtree determined by ≤ ℓ leaves ⇒ O+E = O(N^ℓ); a path of Ω(N/ℓ) vertices
  exists after suppressing degree-2 vertices (≤ 2ℓ−3 edges); even intervals ≥ C(p,2)+C(q,2) ≈
  m²/4. ✓
- c_e/c_o upper: even sets with marks split along a terminal limb of the Steiner tree of the
  marks into two odd connected sets; the side of T − e with ≤ ⌊ℓ/2⌋ original leaves carries a
  rooted set determined by ≤ ⌊ℓ/2⌋ terminals; ≤ ℓ boundary edges per connected set (each
  outside component contains an original leaf — rechecked). Unmarked even sets: extension to the
  nearest mark, ≤ N·O. ✓
- Constructions: spider (odd centre, unmarked arms): O = ∏(a_i+1), E = Σ C(a_i+1,2);
  double spider: O = A+B, E ≥ AB, ratio ≥ min(A,B)/2. ✓
- Leading constant: core/arms decomposition (exactly ℓ arms); sets avoiding the core have ≤ ℓ−1
  leaves, so O(N^{ℓ−1}); hence all a_i ≫ N; min(x_i, y_i) = O(N^{3−ℓ}) = O(1) for ℓ ≥ 3;
  E ≥ (1/2 + o(1)) Σ a_i²; AM–GM and Cauchy–Schwarz give 2 s^{ℓ−2}/ℓ^{ℓ−1} ≤ 2N^{ℓ−2}/ℓ^{ℓ−1};
  balanced spider matches. Recomputed. ✓
- Even outer face: adjoining an odd branch gives an even set; ≤ 2(N−1) preimages; spider with
  one extra marked leaf gives Ω(N). ✓ The remark on HM Theorem 3.2 (needs an even chord) is
  accurate.

No issue found.

## 3. Edge cases and hypotheses

ℓ = 2 (path dual): exponents 0 and 1; the double-spider has two degree-2 centres, leaves = 2
(checked). O > 0 requires a mark (stated). Constants depend on ℓ; N → ∞ with ℓ fixed.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Higashitani–Matsumoto, DM 346(4) 2023, arXiv 2105.02361 | §5 question; cycle–subtree correspondence; Thm 3.2 (comparison remark) | arXiv PDF opened and read (§§1–3, 5); journal version not opened |

## 5. Prior work

Queries: arXiv `abs:outerplanar AND abs:"even cycles"` (only the source), `abs:"odd subtrees"`
(0); OpenAlex title search (source journal version, cited_by 0); zbMATH entry 7655636 (no citing
documents found by `rf:` search). Zenodo: `outerplanar AND "odd cycles" AND "even cycles"`,
`"2105.02361"`, `outerplanar AND "weak dual" AND leaves`, `"outerplanar" AND "ratio"` (all 0),
`Higashitani AND Matsumoto` (1, unrelated), `outerplanar AND cycles AND parity` (2, unrelated),
`"odd and even cycles"` (1, unrelated), `outerplanar` (37; titles screened, none on cycle
parity ratios). Web: one search (source and indexes only). Finding: no later treatment of the
leaf-count question. Within the source, the ℓ = 2 lower bound c_e/c_o = Ω(N) is Proposition 2.1(2)
(L_m, path dual); now credited. Classification NO-EARLIER-MATCH.

## 6. Reproducibility

No computation. NONE-NEEDED.

## 7. Changes made

- 0e06b38 [Wave 54.4] Add prior-work section with journal reference

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` scope/credit column (current text says sharp constants are not addressed, but the file proves the odd/even constant): "Higashitani–Matsumoto §5 leaf-count question: for every fixed weak-dual leaf count l both maximal cycle-parity ratios have sharp orders N^(l−2) and N^(floor(l/2)), with leading constant 2/l^(l−1) for odd/even when l ≥ 3; even/odd constant and exact finite maxima open. Credits the source's cycle–subtree correspondence and its path, star and broom examples (L_m gives the l=2 even/odd lower bound)."
- `RANKING.md` blurb: "Higashitani–Matsumoto leaf-count question: sharp growth orders of both odd/even cycle ratios at every fixed weak-dual leaf count, plus the exact odd/even leading constant."
- Rank 183 looks about right.
