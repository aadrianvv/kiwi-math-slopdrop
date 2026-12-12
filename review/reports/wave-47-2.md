---
id: Wave 47.2
rank: 107
path: results/posets-and-topology/wave-47-2-order-polytope-boundary-box-ratio/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 79646 unanswered; Left to Solve PR 206305 has only coarse bounds; Stanley's triangulation credited; contact count = OEIS A049600
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For k ≥ d the chain uniquely maximizes the boundary/inside box ratio of order polytopes, with exact value (T_d(k) − C(k−d−1,d))/C(k,d) and mesh threshold (1+o(1))d²/ln μ (μ the plastic number); verified by reading and an unbundled brute force over all posets with d ≤ 4; statement and credit sections added.
---

## 1. Statement reviewed

Closed anchored mesh of side 1/k on [0,1]^d; B(P) = boxes meeting ∂O(P), I(P) = boxes inside O(P).
For k ≥ d the chain is the unique maximizer of B/I, with ratio (T_d(k) − C(k−d−1,d))/C(k,d),
T_d(k) = coefficient of z^d in (1−z)^{k−2}(1−2z)^{1−k} (T_d(k+2) for the ambient convention); the least k making every
ratio ≤ 1 is ~ d²/ln μ; half-open variant ratio (C(k+d−1,d) − C(k−2,d))/C(k,d), threshold ~ d²/ln 2.
Source: MO 79646 (Adini 2011, fetched: 0 answers, 0 comments) asks "how large can the ratio … be"
for order polytopes, pointing to MO 79378 whose update (answer 79511 by the asker) asks how small the
mesh must be to guarantee ratio ≤ 1. The entry answers both for order polytopes under an explicit,
natural convention (anchored axis-parallel mesh; closed or half-open boxes). The question is
informal, so convention choices are unavoidable; they are now stated in a Statement section.

## 2. Correctness

Read in full: extremality (each boundary point of O(P) lies on the boundary of some extension
simplex, so B(P) ≤ e(P)B(C_d); boxes inside an extension simplex have strictly increasing labels
along it, so they are distinct and I(P) ≥ e(P)C(k,d); a non-chain admits an inside box with a tie on
two incomparable consecutive elements, giving strictness); the contact criterion a_i − 1 ≤ a_j
(running-maximum witness), the interior criterion and the count C(k−d−1,d); the record-block
generating function (product (1 + z/(1−z))(1 + z/(1−2z))^{k−1}); the clipping argument for ambient
boxes; the half-open contact (weakly increasing) and interior (distinct labels in 2..k−1) criteria,
re-derived; the asymptotics (dominated convergence of Σ_j C(k−b,d−j)C(d−1,j)2^j/C(k,d) → e^{2λ},
C(k−d−1,d)/C(k,d) → e^{−λ}, e^{2λ} − e^{−λ} = 1 ⇔ μ³ = μ + 1) and the subsequence argument turning
pointwise limits into the threshold statement (terse in the text, but complete). No issues.
Unbundled checks: (a) brute force over all naturally labelled posets with d ≤ 4, k = d..d+3, both
closed conventions, using exact feasibility/containment tests for boxes: chain formula matches and
every non-chain ratio is strictly smaller (all pass); (b) least k with chain ratio ≤ 1 for
d = 5, 10, 20, 40, 80 is 76, 328, 1365, 5574, 22526, i.e. 0.855, 0.922, 0.960, 0.980, 0.990 times
d²/ln μ, and the ratio stays ≤ 1 for the next 200 values of k.

## 3. Edge cases and hypotheses

k < d: I(C_d) = 0 < B(C_d), so no uniform bound (stated). d = 1: O(P) = [0,1], ratio 2/k (the two end
cells), which the formula gives (T_1(k) = k, C(k−2,1) = k−2); checked by the brute force. Binomials with top < d are 0 (stated). The ambient
convention changes only the contact count.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 79646, MO 79378 (+ answer 79511) | source and threshold formulation | opened via API |
| Stanley, Two poset polytopes, DCG 1 (1986) 9–23 | triangulation of O(P) by linear extensions | PDF opened; §5 "Triangulations", Cor. 4.2 volume located |
| Left to Solve page mo-79646 / PR 206305 | prior coarse bounds | page opened (statement quoted there); PR itself not accessible (github.com unreachable) |
| OEIS A049600 (added) | identification of T_d(k) | opened; formula Σ_j C(k+j,j)C(n−1,j) matches for small values |

## 5. Prior work

Queries: MO API for 79646, 79378 and answers; web "number of grid cubes intersecting boundary of
order polytope simplex ratio interior cubes mesh size d^2"; OEIS searches of the rows/columns of
T_d(k) (hits A049611, A049612, A006416 = slices of A049600); Left to Solve page. Nothing treats the
boundary/inside box ratio of order polytopes beyond the coarse Lean bounds. `NO-EARLIER-MATCH`.

## 6. Reproducibility

No computation in the proof; none bundled. The scratch checks above are review cross-checks only.

## 7. Changes made

- 50aada8 [Wave 47.2] Add statement, prior-work and reproducibility sections
- (this commit) [Wave 47.2] Add review report — campaign header line; wording fix (posets vs. cyclic inequality systems)

## 8. Open gaps and coordinator requests

None. Rank 107 is reasonable: an exact, complete answer, but to an informal question with
convention-dependent constants.
