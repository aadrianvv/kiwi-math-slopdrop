---
id: Wave 42.6
rank: 1914
path: results/analysis-probability-and-optimization/wave-42-6-random-permutation-compression/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 450851 (Wen 2023) gives the Frobenius upper bound and conjectures O(√(p/d)); unanswered there, no paper found
replay: formalization/replays/check-wave42-6.sh — strict 29-module cold replay, 41 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The worst-subspace order F(d,p) ≍ min{1, p/√d} is correct (asker's Frobenius bound plus a sparse balanced-block construction with an exact one-overlap probability ≥ e^{−4}/4), refuting the asker's O(√(p/d)) guess; only section structure and replay documentation were added.
---

## 1. Statement reviewed

For d ≥ 2, 1 ≤ p ≤ d−1, F(d,p) = sup over orthonormal V ∈ ℝ^{d×p} with V^T 1 = 0 of
E_P‖V^T P V‖_op (P uniform permutation matrix). Claim: c·min{1, p/√d} ≤ F(d,p) ≤ C·min{1, p/√d}
with absolute constants; F → 1 when p/√d → ∞, F = 1 when 2p > d−1. Source MO 450851 (Kaiyue
Wen, 2023, fetched; no answers, three clarification comments): for a fixed p-dim subspace ⊥ 1,
"what bound can I reach on E_P‖V^T P V‖_2", with the asker's O(p/√n) Frobenius argument and a
suspected O(√(p/n)). The entry answers the uniform (worst-subspace) version and shows the guess
fails for some subspaces; it does not bound specific subspaces better. Header and scope line
accurate. (The asker's displayed trace tr(V^T P V V^T P V) should be tr(V^T P^T V V^T P V); the
entry uses the correct Frobenius form.)

## 2. Correctness

Read in full and rechecked: averaging E[P^T Π P] = p/(d−1)(I − J/d) (invariance, kills 1, trace
p), so E‖·‖_F² = p²/(d−1); lower construction (d ≥ 64, p ≤ √d/4: m = 2⌊√d/(2p)⌋ ≥ 4 even,
√d/2 ≤ q = pm ≤ √d, 1/m ≥ p/√d); exact probability of |π(S) ∩ S| = 1 (disjoint choices of the
ordered pair, then a uniform injection of q−1 points into d−1 slots avoiding q−1 of them);
product bound (each term ≤ (√d−1)/(d−√d+1) ≤ 1/2, sum ≤ (q−1)²/(d−q+1) ≤ 1 ≤ 2); monotonicity of
the compression norm under enlarging the subspace; p_0 = ⌊√d/4⌋ ≥ √d/8; d < 64 via a ±
coordinate-pair vector and probability 1/C(d,2); limit via hypergeometric overlap (mean
(p+1)²/d, variance ≤ mean, Chebyshev) and the dimension count for 2p > d−1. No issues.

## 3. Edge cases and hypotheses

d = 2, p = 1: the only subspace gives norm 1 always (consistent). p = d−1: whole 1^⊥, norm 1.
Constants: lower e^{−4}/4·min(1/8·…) absolute; upper √2 (from p/√(d−1)).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 450851 (Wen 2023) | source, Frobenius upper bound | opened (API): body, 3 comments, 0 answers |

No other external results are used.

## 5. Prior work

Queries: web "expected operator norm compression random permutation matrix subspace orthogonal
to all-ones vector V^T P V bound"; arXiv API `abs:"random permutation matrix" AND abs:"operator
norm" AND abs:subspace`, `abs:"random permutation" AND abs:compression AND abs:norm`,
`abs:"permutation matrices" AND abs:projection AND abs:"spectral norm" AND abs:expected` (no
hits); MO search "random permutation matrix operator norm projection" (only the source). Closest
hits (arXiv:2610.38588, 2604.10446, 1904.10592) concern singular values of random combinatorial
matrices, not this quantity. `NO-EARLIER-MATCH`; the result is elementary.

## 6. Reproducibility

Proof relies on no computation. `python3 checks/replay_permutation_compression.py`: exit 0,
0.13 s, five exact small cases and the 64 ≤ d ≤ 160 grid pass (matches baseline). Added a
Reproducibility section.

## 7. Changes made

- e1990fe [Wave 42.6] Add prior-work section and replay documentation
- (this commit) [Wave 42.6] Add review report

## 8. Open gaps and coordinator requests

None. No shared-file change needed. The current `integration/ranking.tsv` assigns rank 1914.

## Ranked-closure campaign audit (2026-12-25)

Confirmed that the ranked claim is sharp order up to absolute constants, not exact optimizer
classification. Added matrix-form counterexample and limit wrappers and packaged the actual matrix
supremum bounds, ratio-bound refutation, large-ratio limit, and `matrixWorst = worstMean` identification
as `wave42_6_ranked_closure`.

The strict replay rebuilt all 29 local modules from empty local oleans with warnings as errors and
`--error=hasSorry`. It exited zero with 41 reports containing only `propext`, `Classical.choice`, and
`Quot.sound`. The deterministic high-rank companion and exact matrix-product identities were rebuilt
and audited as well.
