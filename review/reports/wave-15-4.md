---
id: Wave 15.4
rank: 215
path: partials/wave-15-4-weighted-ehrhart-exposed-fibers/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — extends De Loera–Valencia–Villarreal–Wang (arXiv:2412.17679; Ann. Comb. 2026) Thm 2.4 (compatibility ⇒ positivity) to a converse on the exposed-weight class and for polygons
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: When every vertex weight of a lattice polytope is an exposed vertex of the weight image, the reduced q-weighted Ehrhart denominator is ∏(1−q^{b_i}x)^{d_i+1} and numerator positivity ⇔ a compatible triangulation ⇔ P is the join of its weight fibers; for polygons with any weight, positivity ⇔ compatibility ⇔ triangle or the stated quadrilateral; correct, partial answer to the source's §6 question.
---

## 1. Statement reviewed

(A) P lattice polytope, dim d, w integral linear map, distinct vertex weights b_1..b_s all exposed
vertices of w(P), P_i = P ∩ w^{-1}(b_i), d_i = dim P_i. Then the reduced denominator (constant term 1)
of F(q,x) = Σ_n Σ_{a∈nP} q^{w(a)} x^n is ∏(1−q^{b_i}x)^{d_i+1}, and: numerator ≥ 0 ⇔ a
w-compatible lattice triangulation exists ⇔ P is the join of the P_i ⇔ Σ(d_i+1) = d+1. (B) For every
lattice polygon and every weight: the reduced denominator has one factor per distinct vertex weight,
two for an extreme fiber that is an edge; positivity ⇔ compatibility ⇔ triangle, or quadrilateral
whose two non-extreme vertices share a weight and whose extreme fibers are single vertices.

Source: De Loera, Valencia, Villarreal, Wang, *Ehrhart functions of weighted lattice points*,
arXiv:2412.17679v3, Ann. Comb. (published 5 May 2026) (opened; §1, §2.1, §6 read). Definition 1.4
(compatible triangulation) and Theorem 2.4 (compatible ⇒ positive numerator) are as cited; Example 2.5
shows compatibility is not necessary in general. §6 asks for "a sufficient and necessary condition" and
"perhaps … a classification of those polytopes that have compatible triangulations". The entry answers
both on the exposed-weight class and for all polygons, and says so in its Scope; accurate. (The
catalog calls the entry "Self-posed"; the question is posed in the source's §6 — see §8.)

## 2. Correctness

Read in full: denominator upper bound (vertex triangulation, half-open decomposition, ≤ d_i+1 simplex
vertices in P_i) ✓; no-cancellation (real specialisation q = e^c with c strictly exposing b_i; lower
bound by the Ehrhart series of the face P_i, pole of order d_i+1 at x₀ = e^{−c·b_i}, other factors
nonzero there because c·b_j < c·b_i) ✓; q = 1 argument ((1−x)^{D₀−d−1}h*_P, nonzero constant term) ✓;
join ⇔ direct sum of homogenised spans (vertices lie in the fibres, so the spans fill the cone's span)
✓; compatible ⇒ m_i ≥ d_i+1 via the restriction to the exposed face P_i ⇒ join ✓; join ⇒ compatible
by joining fibre triangulations ✓; compatible ⇒ positive is the source's Theorem 2.4 ✓.
Polygon part: the Laplace-limit inequality (substitution 1 − e^{−(z+b)ε} = (z+b)ε(1+O(ε)) gives a
rational limit with denominator dividing ∏(z+b)^{e_b}) ✓; ∫ l(t)(z+t)^{−3} dt with l concave piecewise
linear: internal vertex heights give simple poles (strictly negative jump of l′, no cancellation when
both boundary chains have a vertex at the same height), endpoints give a double pole iff the extreme
fibre has positive length ✓; fan triangulation from an extreme vertex for the matching upper bound ✓;
the degree-3 case analysis (triangle / quadrilateral; pentagons need ≥ 2 internal weights) ✓; rank two
reduces to (A) ✓. Coherence only: the Riemann-sum limit (standard).

## 3. Edge cases and hypotheses

Rank-zero weights (trivial); weights not exposed (Example 2.5 of the source is outside (A) and is not
contradicted); vertex weights in (B) for rank-one vector weights handled by a primitive direction and a
monomial change of x ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| De Loera–Valencia–Villarreal–Wang, arXiv:2412.17679v3 / Ann. Comb. 2026 | Def. 1.4, Thm 2.4, Ex. 2.5, §6 | opened, read; Crossref metadata for the journal version |
| Stanley / Miller–Reiner relative-cone reciprocity | mentioned only (not claimed) | not checked |
| half-open decompositions, Ehrhart series of simplicial cones | denominator bound | standard |

## 5. Prior work

Queries: arXiv `abs:"q-Ehrhart"` (Chapoton line: 1408.1329, 1704.05621, 2206.15029, 2505.22900, graded
Ehrhart 2407.06511/2508.19176/2608.27438), `abs:"weighted Ehrhart series"` (2611.40016, 2303.09614,
1211.5178), `abs:"weighted Ehrhart" AND abs:positivity`, `abs:"compatible triangulation" AND
abs:Ehrhart` (0), `abs:Chapoton AND abs:Ehrhart`; Semantic Scholar citations of 2412.17679 (3: 2511.10373
Ehrhart theory over abelian group rings, 2511.02649, 2511.00463 — none on positivity); Zenodo
`description:"weighted Ehrhart"` (0), `description:"compatible triangulation"` (2, unrelated),
`"2412.17679"` (0), `description:"q-weighted" AND description:Ehrhart` (0). Beck–Kunze 2505.22900
(Brion-type formulas for Chapoton's q-Ehrhart polynomials, generic positive forms) and Huang et al.
2611.40016 (order polytopes) read at abstract level and searched for denominators/positivity: no
characterisation of numerator positivity. Class NO-EARLIER-MATCH; the converse to the source's
Theorem 2.4 on these classes is the new part.

## 6. Reproducibility

From the entry directory: `python3 checks/replay_weighted_ehrhart_polygons.py` → exit 0, 0.14 s, `168
polygons, 1176 exact weighted numerator and denominator checks passed`. `python3
checks/scan_weighted_ehrhart_polygons.py` → exit 0, 0.64 s, `Counter({(4, True): 1104, (3, False): 773,
(5, True): 484, (6, True): 69})`. Code read: exact series truncated at the denominator degree (enough,
the numerator has degree < D), multiplication by the predicted denominator, exact division test per
factor, assertion of the predicted reduced denominator and sign. The 3D scans described in the text are
not bundled (recorded in the file). SANITY-ONLY. `__pycache__` removed after the run.

## 7. Changes made

- f227c34 [Wave 15.4] Pin down source and its open question; document replay
- (this report) [Wave 15.4] Add review report

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv`: the entry answers a question posed in §6 of the source; consider category "Partial Theorem" with source "De Loera–Valencia–Villarreal–Wang (2024/2026), §6" instead of "Self-posed".
- `catalog.tsv` credit: "Compatibility ⇒ positivity is Theorem 2.4 of De Loera–Valencia–Villarreal–Wang (arXiv:2412.17679; Ann. Comb. 2026), which asks in §6 for a necessary and sufficient condition. New: the converse (positivity ⇔ compatible ⇔ join, with exact pole orders) when all vertex weights are exposed, and the full polygon classification."
- Rank 215 reasonable. The unbundled 3D scans could be added to `ARCHIVE-REQUESTS.md` (not needed for the theorem).
