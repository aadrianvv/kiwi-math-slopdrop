---
id: Wave 4.5
rank: 1697
path: results/posets-and-topology/wave-4-5-sperner-multicolor-proof/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — closest: Calvo et al. (arXiv:2506.05581 / PLOS ONE 2026) for j=2 on the regular triangulation
replay: formalization/replays/check-wave4-5-cold.sh — strict nine-module cold replay, 13 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The signed-volume identity for the face-preserving map x+t·f(x), read coefficientwise in t with Hadamard's inequality, correctly gives Σ_{C∈T_j} diam(C)^{d−j+1} ≥ d!·vol(Δ)/D^{j−1}, hence the conjectured Ω(q^{k−j}) for every fixed j, with a matching O(q^{k−j}) on equal-volume grids.
---

## 1. Statement reviewed

Source: Mirzakhani–Vondrák, *Sperner's Colorings, Hypergraph Labeling Problems and Fair
Division*, SODA 2015, §8 (quoted verbatim in the file): "We conjecture that for constant j ≤ k
and q → ∞, the number of cells containing at least j colors is Ω(q^{k−j})", for a "regular
simplicial subdivision (e.g., the one defined in Section 6)" of Δ_{k,q} and Sperner-admissible
labelings. **Theorem:** for any triangulation T of a d-simplex Δ (diameter D) and any Sperner
labeling, and 1 ≤ j ≤ d+1, Σ_{C ∈ T_j} diam(C)^{d−j+1} ≥ d!·vol_d(Δ)/D^{j−1}, where T_j is the
set of cells with ≥ j labels; hence |T_j| ≥ d!·vol(Δ)/(D^{j−1}δ^{d−j+1}) if all cells have
diameter ≤ δ. Application: Ω_k(q^{k−j}) for the Section 6 subdivision (explicit constant now
given) and any mesh-O(1/q) triangulation; matching O(q^{k−j}) for equal-volume grid
subdivisions via the first-choice labeling. The exact minimum is not claimed.

## 2. Proof read

1. f = affine extension of the labeling; f(F) ⊆ F for each face F. OK (carrier of x ∈ F lies
   in F since F is a face; written out in the file).
2. G_t = (x + t f(x))/(1+t) is face-preserving (convex combination, origin at a vertex) and
   piecewise affine; Σ_C svol(G_t(C)) = vol(Δ) by degree / by the elementary cone-induction
   (re-derived: cone decomposition, interior facets cancel, facets through the apex give zero,
   induction on the opposite facet). OK. Rescaling gives (1+t)^d vol(Δ). OK.
3. Coefficient of t^r: multilinear expansion over r Y-columns; vanishes for cells with < j = r+1
   labels (Y columns span ≤ j−2 dims). OK.
4. |coefficient| ≤ binom(d,r) D^r diam(C)^{d−r}/d! by Hadamard; RHS coefficient binom(d,r)vol(Δ).
   Recomputed; inequality and constant correct. Made the final inequality explicit in the file.
5. Edge cases j = 1 (Hadamard: d!vol(C) ≤ diam^d) and j = d+1 (bound ≤ 1, consistent with
   Sperner's lemma) consistent.
6. Application: MV Lemma 6.2 (opened) gives q^{k−1} cells of equal volume and ‖x−x′‖∞ ≤ 2, so
   normalized δ ≤ 2√k/q; d!vol(Δ_{k,1}) = √k, D = √2 — explicit bound
   √k q^{k−j}/(2^{(j−1)/2}(2√k)^{k−j}) added. OK.
7. Upper bound (first-choice labeling): a cell with ≥ j labels has a label ≥ j, so a vertex with
   x_1 = … = x_{j−1} = 0; the cell lies in {x_i ≤ 2/q, i < j}, volume O(q^{−(j−1)}); equal cell
   volumes q^{−(k−1)} give O(q^{k−j}) cells. OK. Numerically: counts/q^{k−j} bounded for k = 3, 4,
   q ≤ 16.

## 3. Edge cases and hypotheses

Works for any triangulation (no regularity, no general position, degenerate images allowed),
d ≥ 1. Needs vertices of T on faces to be labeled by vertices of that face (Sperner rule) — the
source's admissibility. Constants depend on k and j only; for j = 2 the constant is weaker than
Calvo et al.'s exact bound.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Mirzakhani–Vondrák, SODA 2015, §§2, 6 (Lemma 6.2), 8 | question, subdivision, first-choice labeling | opened and read |
| Mirzakhani–Vondrák, arXiv:1611.08339 | longer version (question without the Ω conjecture) | opened, grep of open-questions section |
| Calvo et al., arXiv:2506.05581 / PLOS ONE 21(8) e0356507 (28 Aug 2026), Thms 1.1–1.2 | j = 2 prior result | arXiv v1 intro read; journal page read via fetch (formulas as images) |
| Papaz–Jojić, arXiv:2511.03036 | different MV question (2-colour hyperedge labelings) | abstract |
| Hadamard's inequality; degree of face-preserving maps | standard | — |

## 5. Prior work

Queries: arXiv API (`Sperner AND "multicolored"`; `Sperner AND colors AND simplices AND "lower
bound"`; `Mirzakhani AND Vondrak AND Sperner`; `"Sperner" AND "degree" AND "volume"`), web search
(Sperner labeling at least j colors Mirzakhani Vondrák conjecture). Only Calvo et al. (j = 2,
regular triangulation, sharp constant up to their range) addresses the conjecture; no general-j
result or the coefficient-extraction argument was found. Classification NO-EARLIER-MATCH (negative
search result). The ingredients (degree identity, Hadamard) are classical and credited.

## 6. Reproducibility

The proof uses no computation; both scripts are SANITY-ONLY. Code review of
`check_sperner_mixed.py`: exact integer determinants on the Kuhn grid in order-simplex
coordinates; verified that its Sperner rule (label i allowed iff z_i < z_{i+1}) is the
barycentric-support rule. Runs: `python3 check_sperner_mixed.py` — PASS (2,470 instances,
0.7 s). Added `check_irregular_triangulations.py` (random stellar subdivisions incl. boundary,
non-regular simplex, exact rationals, d = 1..3; identity, vanishing and the inequality; grid
first-choice counts) — PASS, ≈ 1 s. Added `checks/REPLAY.md` with outputs and hashes.

## 7. Changes made

- a36b4b4 [Wave 4.5] Quote the source conjecture and spell out the coefficient bound
- 19dd061 [Wave 4.5] Add prior-work credits and label the checks
- 6a3bd58 [Wave 4.5] Add irregular-triangulation sanity check and replay notes

## 8. Open gaps and coordinator requests

No open gaps. The catalog's source title is wrong. Requested `catalog.tsv` replacement of the
source column for Wave 4.5:

> Mirzakhani–Vondrák, Sperner's Colorings, Hypergraph Labeling Problems and Fair Division, SODA 2015, §8

and of the credit column:

> Credits Calvo, Merchán, Raboso, Rodrigo, Rodríguez (arXiv:2506.05581, June 2025; PLOS ONE Aug 28, 2026, Thms 1.1–1.2) for j=2 on the regular triangulation with sharper constants; the signed-volume/degree identity and Hadamard's inequality are classical. Retained scope: all fixed j, arbitrary triangulations with mesh O(1/q) (explicit constant), matching O(q^(k−j)) on equal-volume grids; exact minimum open.

## Ranked-closure campaign audit (2026-12-25)

Added `wave4_5_ranked_closure`, packaging the arbitrary-subdivision weighted diameter theorem with the actual Section 6 grid’s universal admissible-label lower bound and first-positive-color upper bound. The closure therefore includes both ranked growth directions rather than only the general inequality.

The strict nine-module cold replay exited zero with 13 reports using only `propext`, `Classical.choice`, and `Quot.sound`. External Python checks remain sanity-only; exact finite-`q` minima and optimal constants remain open. See `formalization/WAVE4-5-SPERNER-SCOPE.md`.
