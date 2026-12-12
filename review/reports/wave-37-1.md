---
id: Wave 37.1
rank: 123
path: results/posets-and-topology/wave-37-1-cartan-inertia-negative-majority/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — Q1 for connected posets already refuted at Left to Solve (2026-12-06, PR 91025; counterexample not inspectable); adds bounded and infinite families and an exact structured inertia
replay: ADDED-PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The fourth Cartesian power of the PG(2,3) incidence poset has U = C + Cᵀ of inertia (187016, 269960, 0), and bordering gives bounded counterexamples to MO 397124 Q1; argument correct; the cited "included replay" was missing and has been added (exact, passes); body text updated to credit the earlier Left to Solve refutation.
---

## 1. Statement reviewed

P = Q⁴ (product order), Q the point–line incidence poset of PG(2,3); U_P = C + Cᵀ has inertia
(187016, 269960, 0); adjoining 0̂, 1̂ to P or to m disjoint copies gives bounded posets with negative
majority (excess ≥ 82944m − 2). Source: MO 397124 (Mare 2021, fetched; 0 answers; comments by
Steinberg, Grinberg, Stanley read), Question 1 for finite connected posets, with the remark that it
holds for n ≤ 7 and for bounded n ≤ 9. The entry answers Q1 negatively including for bounded posets;
Q2, Q3 not claimed (stated). The header credits the prior Left to Solve refutation, but the body's
"Sources and status" said no successful refutation had been found — inconsistent; fixed by a new
Prior work section that supersedes it.

## 2. Correctness

Read in full: BBᵀ = 3I + J (13 points/lines, 4 per line, unique line through two points) — singular
values 4 (once) and √3 (12 times); reduction of C = [[I,B],[0,I]] by orthogonal congruence to ⊕D_s;
zeta matrix of the product order = Kronecker product, so U_P ≅ ⊕ (X + Xᵀ) over 13⁴ tensor blocks.
Good blocks: S = sym(D_√3) has det 1/4, S^{-1/2} D S^{-1/2} = I + √3 J (2×2 identity AᵀJA = det(A) J),
normal with eigenvalues 2e^{±iπ/3}; the 4-fold tensor's symmetric part has sign cos((4−2j)π/3) with
multiplicity C(4,j), giving (6,10,0). Bad blocks: D₄⁻¹D₄ᵀ has trace −14, det 1, real eigenvalues ≠ 1,
eigenvectors are D-isotropic, so D₄ ≅ [[0,a],[b,0]] and the block symmetric part is [[0,M],[Mᵀ,0]] with
balanced signature. Deficit 4·12⁴ = 82944; counts 12⁴(6,10) + 7825·(8,8) = (187016, 269960) provided
the bad blocks are nonsingular — that is the only point needing computation. Interlacing for the
bordered poset and additivity over disjoint unions checked. Connectedness of Q⁴ checked.

## 3. Edge cases and hypotheses

By the same block method (floating point, review scratch): Q, Q², Q³ have inertia (25,1,0),
(338,338,0), (12244,5332,0), so the fourth power is the first power of Q with a negative majority
(Q² is exactly balanced; its count is also checked directly in the replay).
Bounded example: deficit 82944 ≫ 2. Zero eigenvalues: none (computed).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 397124 (Mare 2021) | source | opened via API, question and comments read |
| Stanley's MO comment | reformulation, height-two case | opened (comment text) |
| Left to Solve page mo-397124 / PR 91025 | prior refutation of Q1 | page opened ("Refutation accepted · statement being verified", 2026-12-06); counterexample not shown; PR not accessible (github.com unreachable). "39-element" size taken from the catalog, unverified |
| Ballantine–Frechette–Little, arXiv:math/0403401 (added) | det(C+Cᵀ) = χ_comp(−2) context | abstract opened |
| PG(2,3) parameters, Sylvester, Cauchy interlacing | proof | standard; BBᵀ checked by replay |

## 5. Prior work

Queries: MO API (question, answers, comments, linked/related, search "Cartan matrix poset
eigenvalues"); arXiv API: "Frobenius-Cartan"; poset AND "zeta matrix" AND eigenvalues; "comparability
graph" AND "least eigenvalue"; "comparability graph" AND eigenvalues AND poset; web "poset zeta matrix
C + C^T eigenvalues positive negative inertia comparability graph eigenvalues less than −2"; Left to
Solve page. Only the Left to Solve refutation answers Q1; it is not visible whether its example is
bounded or what its excess is. `NEW-EXTENSION` relative to that refutation: bounded examples, an
infinite family with linearly growing excess, and the exact inertia via a block congruence.

## 6. Reproducibility

The PROOF said "The included rational replay also gives the individual exact counts", but no
script was bundled (directory had only PROOF.md; nothing in `replay-baseline.tsv`). Added
`checks/inertia_replay.py` (sympy + numpy): exact inertia of the five integer 16×16 block types via
characteristic polynomial and Descartes' rule (exact for real-rooted polynomials), aggregation with
multiplicities C(4,m)·12^{4−m}, and a direct numpy check of the block method on Q² (676×676).
`python3 results/posets-and-topology/wave-37-1-cartan-inertia-negative-majority/checks/inertia_replay.py`
→ exit 0, 2.9 s, final line "inertia (pos, neg, zero) = (187016, 269960, 0)". MIXED: the negative
majority is computation-free; the exact counts (and n₀ = 0) rely on the replay.

## 7. Changes made

- 6f23a1d [Wave 37.1] Add the exact inertia replay referred to but not bundled
- 6a12e05 [Wave 37.1] Add statement, prior-work credit and reproducibility sections
- ce4f5a3 [Wave 37.1] Add review report — campaign header line
- (follow-up) [Wave 37.1] Correct the small-power inertia remark in the review report

## 8. Open gaps and coordinator requests

None mathematical. Archive request (ARCHIVE-REQUESTS.md): the original agent should supply the
"included rational replay" it refers to, if it existed, and the source of the "39-element"
description of the Left to Solve counterexample. `review/computation-roles.tsv` should list this
entry as MIXED (reviewed). Rank 123 is reasonable given that the basic negative answer is prior.
