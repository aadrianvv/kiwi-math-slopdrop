---
id: Wave 55.7
rank: 215
path: partials/wave-55-7-rectangle-coding-periodic-mixtures/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — same phase-averaged theorem and method in Z. He, Zenodo 24768075 (created 2026-12-03 09:30 UTC), Thm 1; also stated in Duda's preprint v19, Zenodo 25019585 (created 2026-12-09 17:34 UTC); fixed-phase extension only in the entry
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For all real α, β the 2×2 marginal of the rectangle coding 1[{u+αi}+{v+βj}<1] (uniform phases, and also each fixed phase under rectangular averaging) is a finite mixture of periodic marginals; correct, and the phase-averaged statement is He's Theorem 1 of 3 Dec 2026 by the same method.
---

## 1. Statement reviewed

For all real α, β, with u, v independent uniform on R/Z and x_ij = 1[{u+αi}+{v+βj} < 1], the law of
the 2×2 window is a finite convex combination of marginals of doubly periodic binary configurations;
the same holds for the orbit marginal (limit of rectangular averages) of each fixed (u, v).

Source: MO 516372 (J. Duda, posted 25 Oct 2026; question, update, all 13 comments read via the SE
API; no answers). Main question: are all extreme points of the 2×2 marginal body K periodic? The
28 Oct update: the irrational-rectangle colorings suggested by V. Salo "give 2×2 marginals that, in
every case tested, are mixtures of periodic types … A proof for all α, β would be a nice partial
result." The entry proves exactly this clause (with independent uniform phases, the setting tested in
the update) plus the fixed-phase variant; its Scope paragraph says it does not settle the main
question. Accurate. A consequence (not stated as such): no rectangle-coding marginal is a
non-periodic extreme point of K.

## 2. Correctness

Read in full: chamber reduction; area formula; breakpoint orders; the barycentric quadratic identity;
the diagonal decomposition for 0 < a ≤ 1/3 and 1/3 ≤ a ≤ 1/2; the R_L symmetrisation; the fixed-phase
section.
- Diagonal weights recomputed by hand: Σ a²π_L M_L = a²(Var π + m² + m) = 1 − a + a²Var π, total
  1 − a + (2 + Var π)a² ≤ 1 for a ≤ 1/3 ✓; R_L contributes a²(m − 1) = s on 10, 12 and a²/2 on
  2, 4, 11, 13 ✓; for a ≥ 1/3 the weights 6s, 2s, 4(a² − s) = 4a(3a − 1) are ≥ 0, total 4a(1 − a) ≤ 1, and
  every tile of the table matches ✓.
- R_L symmetrisation: the orbits of {transposition, complement∘half-turn} on the occurring tiles are
  {1,7}, {10,12}, {2,4,11,13}; raw counts L−1, L−1 / L, L−2 / 1, 1 average to (L−1)/M_L and 1/(2M_L) ✓.
- Fixed phases: two irrational increments — the rectangle average factorises into a product of two
  Weyl-equidistributed empirical measures ✓; two rational — doubly periodic ✓; exactly one rational —
  piecewise affine in (u, β) on finitely many cells, vertices at rational β₀ are limits of points of
  the (closed, finite) hull of periodic marginals on one fixed torus via the 4|β − β₀| bound, and
  convex combinations of finitely many such hulls stay in the hull of periodic marginals ✓.
- The coefficient vectors F_i, B_ij and the periodic representations of F_1, B_12, D, F_2 are only
  asserted in the text; they are confirmed by the bundled exact check (below), and B_01 = B_11, B_12
  agree with He's Table 1 after transposition. I also checked the script's exact law `marg(a,b)`
  against an independent 3000×3000 midpoint integration of the coding at seven parameter points
  (max deviation 2.2·10⁻⁴, consistent with the grid resolution).

## 3. Edge cases and hypotheses

a = 0 (constant mixture), a = 1/3 (both diagonal regimes apply), a = 1/2, r = λ₀ + λ₂ = 0 (only B_12/F_1
terms) and integral m are covered; the script includes all boundary grid points.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 516372 and 28 Oct update | the question | opened via SE API, read in full with comments |
| Duda, Zenodo 23685391 (v16) "P10" | context | version list read; v18 and v19 PDFs searched (below) |
| Weyl equidistribution | fixed-phase case | standard |
| He, Zenodo 24768075; Duda v19, Zenodo 25019585 (added) | — (parallel work) | He's PDF read in full; v19 remark read |

## 5. Prior work

Queries: SE API for MO 516372 (question, answers, comments); Zenodo `"516372"` (1: He 24768075),
`description:"2x2 marginals" OR …` (0), `description:"periodic mixture" AND description:rotation` (0),
`description:Duda AND description:plaquette` (0), `description:"extreme points" AND
description:"shift-invariant" AND description:periodic` (1: He); Zenodo version list of Duda's concept
23541901 (23 versions); arXiv `au:Duda AND abs:Markov AND abs:types`, `abs:"circle rotation" AND …` (0).

- **Named candidate confirmed.** Z. He, Zenodo 24768075, v1.0, created **2026-12-03 09:30:38 UTC** (only
  version), "Exact periodic mixtures for two-by-two marginals of rectangular torus rotations".
  Theorem 1 is the entry's phase-averaged theorem for all real steps, by the same method: same area
  formula, quadratic expansion in barycentric coordinates on the closed triangle, identical reduction
  P = r²P_t + (λ₁² + 2λ₀λ₁)B₁₁ + 2λ₁λ₂B₁₂, diagonal mixture of staircase tori averaged over the same two
  operations plus the 0011 diagonal stripe, interpolation between the two integers bracketing 1/t.
  Only in He: Theorem 2 (period-area lower bound L² ≥ (4−7t)/(3t); no fixed finite template library).
  Only in the entry: the fixed-phase orbit-marginal statement. Inside the 2–10 Dec window → PARALLEL-WORK.
- Duda's preprint v19 (Zenodo 25019585, created 2026-12-09 17:34 UTC), Remark "hard rules and rectangle
  codings (Sol)", states that for all real a, b the phase-averaged plaquette marginal is a mixture of
  at most eight periodic types (staircase interpolation in the supplement; supplement not opened). Also
  inside the window. v18 (2026-11-14) does not contain the result (searched).
- Before 2 Dec: only the MO update (tested cases, numerical) and Salo's heuristic comment. No
  pre-2-December proof found.

## 6. Reproducibility

`python3 -I checks/rectangle-coding-replay.py` from a clean worktree: exit 0, 2.2 s, prints `Passed 3275
exact chamber decompositions and 29 directly enumerated rectangle tori.` Code read: exact Fractions
throughout; the law is computed by the area formula with all breakpoints, and checked to equal the
mixture at every chamber grid point with denominators 2n, n ≤ 25; staircase tori enumerated for
L = 2..30. Not a proxy: it checks the stated decomposition. MIXED: the coefficient vectors and small
periodic representations (stated without derivation) are checked only here; the rest is analytic.
Reproducibility paragraph added to the proof file.

## 7. Changes made

- 3c2cbee [Wave 55.7] Credit MO discussion and parallel Zenodo work; document replay
- (this report) [Wave 55.7] Add review report

## 8. Open gaps and coordinator requests

No open gap.
- Add the "Independent overlapping work" notice for Z. He, Zenodo 10.5281/zenodo.24768075 (created 2026-12-03 09:30 UTC), with `review/tools/overlap_notices.py`; consider also Duda, Zenodo 10.5281/zenodo.25019585 (v19, created 2026-12-09 17:34 UTC), Remark on rectangle codings.
- `catalog.tsv` credit column: "Same phase-averaged theorem by the same staircase-mixture method in Z. He, Zenodo 10.5281/zenodo.24768075 (3 Dec 2026), Thm 1 (He also bounds the period area); also stated in Duda's preprint v19, Zenodo 10.5281/zenodo.25019585 (9 Dec 2026). Coding suggested by V. Salo in the MO 516372 comments. Fixed-phase version only here."
- `catalog.tsv` scope / `RANKING.md` blurb: "MO 516372 update (rectangle codings): for all real increments the 2×2 marginal is a finite mixture of periodic marginals, with uniform phases (same theorem in He's Zenodo note of 3 Dec 2026) and for every fixed phase; the main periodic-extreme-point question remains open."
- Rank 215: the headline is shared with parallel work; no change needed beyond the notice.
