---
id: Wave 31.6
rank: 221
path: self-posed/wave-31-6-near-increasing-fixed-point-law/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends the Wallis mean theorem (all shapes, with the same |F−D| ≤ 2m comparison and subset sampler) of isitsolved.com journal iis:2611.00399 (posted 2026-11-29 05:54 UTC) and Erickson arXiv:2605.00378 Thm 1.5 to the full squared-Beta law and a Rayleigh regime
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For a uniform permutation of RS shape (n−m, μ), F/n → T_m with P(T_m ≤ x) = 1 − (1 − x²)^m for fixed m, and √m F/n → Rayleigh-type law in W1 with error O(1/m + m^{3/2}/n + m^{1/4}/√n); correct; the mean and the shape-transfer tools are in a 29 Nov 2026 note whose broken link was restored.
---

## 1. Statement reviewed

P uniform among permutations of RS shape (n−m, μ), μ ⊢ m, μ₁ ≤ n−m; F = number of fixed points.
(i) fixed m ≥ 1: F/n ⇒ T_m, P(T_m ≤ x) = 1 − (1−x²)^m on [0,1] (T_m² ~ Beta(1, m)); (ii) for 1 ≤ m ≤ n/4,
W₁(√m F/n, √E) = O(1/m + m^{3/2}/n + m^{1/4}/√n) with an absolute constant, E ~ Exp(1) (so the limit has
CDF 1 − e^{−x²} when m → ∞, m = o(n^{2/3})); both uniform in μ, hence also conditional on LIS = n−m; (iii)
an exact law for the discrete proxy.

Source: Erickson, arXiv:2605.00378 (all three versions downloaded; v1 1 May 2026, v2 11 May, v3 2 Dec 2026
22:23 UTC — v3 only corrects typos; Problems 1.6–1.7 unchanged). Problem 1.6 asks for the mean under
LIS = n − m; Problem 1.7 asks for a conceptual explanation "perhaps in terms of Beta functions". The entry is
correctly labelled a self-posed distributional extension; it does not claim the mean. Title and scope line
accurate (scope line rewritten to name the prior note, see §5).

## 2. Correctness

Read in full: the hook-ratio identity, the exact proxy law (§2) and every estimate in §3. §1's shape
transfer read for coherence and checked against its source.
- Hook ratio: hooks below row 1 unchanged, first-row column-j hook (n−m−j+1) + μ′_j; product formula ✓;
  1 − Π(1+a_j)^{−1} ≤ Σ a_j ≤ m/(n−m−μ₁+1) ≤ m/(n−2m+1) ✓. Each SYT(λ) arises from exactly one (subset,
  SYT(μ)) pair, so acceptance = f^λ/(C(n,m) f^μ) and TV ≤ 1 − acceptance per tableau ✓.
- |F − D| ≤ 2m: the argument (only the m reverse bumps from lower rows alter a first-row slot in place; the
  m outputs at lower-row labels give at most m further fixed points) is exactly the Wallis note's
  (opened, read) ✓.
- Proxy: equality at column j ⇔ an x ∉ A∪B with equal numbers of A∖B and B∖A elements below x (common
  elements cancel) ✓; exclusive set uniform, signs uniform balanced, gaps uniform weak composition of
  N = n−2ℓ into 2ℓ+1 parts = Dirichlet–multinomial ✓; r excursions → r+1 zero-balance gaps ✓; aggregated
  Dirichlet gives Beta(r+1, 2ℓ−r) ✓; common set uniform K-subset of the N non-exclusive points, so
  hypergeometric thinning gives Bin(N−K, T) = Bin(n−m−ℓ, T) ✓. Bridge count [z^ℓ] (2zC)^r = 2^r r/(2ℓ−r)·
  C(2ℓ−r, ℓ−r) (ballot numbers) ✓; recomputed the summand 2^r ℓ C(ℓ−1, r−1) x^r(1−x)^{2ℓ−r−1} and the sum
  2ℓx(1−x²)^{ℓ−1} by hand ✓; this is the law of √(1−e^{−E/ℓ}) ✓.
- §3: P(K > m/2) ≤ 2m/n (Markov, E K = m²/n) ✓, cost 2m^{3/2}/n + O(m/n) (E independent of K) ✓; binomial
  fluctuation √m E√T/√n = O(m^{1/4}/√n) using E T_ℓ = O(m^{−1/2}) ✓; size replacement ≤ 2m^{3/2}/n ✓;
  |√(1−e^{−z}) − √z| ≤ C z^{3/2} (z^{3/2}/4 near 0, ≤ √z ≤ z^{3/2} for z ≥ 1) ✓ and |(1−u)^{−1/2} − 1| ≤ Cu on
  u ≤ 1/2 ✓, giving O(m/n + 1/m) ✓. Fixed m: K = 0 w.h.p., Bin(n−m, T_m)/n → T_m ✓. Wallis mean recovered ✓.
- My own Monte Carlo of the actual permutation law (uniform SYT pairs by rejection sampling + hook walk,
  inverse RS verified by forward RS): n = 300–1000, μ ∈ {(1),(2),(1,1),(2,1),(1,1,1),(3),(2,2)}, 1500–6000
  samples each: Kolmogorov distance to 1 − (1−x²)^m between 0.012 and 0.032 (≈ 1/√trials; no rejection at
  the 5% level, finite-n bias O(m/n) included), and |F − D| ≤ 2m in every sample.
No issue found.

## 3. Edge cases and hypotheses

m = 0: F = n ✓. μ₁ ≤ n−m needed for the shape ✓. The growing-m bound is stated for m ≤ n/4 (needed for
2m ≤ n in the acceptance bound) ✓; constants absolute ✓. Uniformity over μ gives the LIS-conditioned
statement as a mixture ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Erickson, arXiv:2605.00378 v1–v3 | source; Thm 1.5, Problems 1.6–1.7 | all versions downloaded; intro and §6 read |
| Wallis note, isitsolved.com journal iis:2611.00399 (link was a broken placeholder; restored) | |F−D| ≤ 2m, subset sampler | author PDF (3 pp.) downloaded and read in full; page metadata via WebFetch |

## 5. Prior work

The entry's link to the Wallis paper was a placeholder ("…/journal/[companion page, not an arXiv ID]/…"),
and the catalog note says a "bogus host segment 2611.00399" was removed. In fact 2611.00399 is the note's
isitsolved.com journal identifier: https://isitsolved.com/journal/2611.00399/the-wallis-limit-for-fixed-points-in-nearly-increasing
(found by the site's own search; posted 2026-11-29 05:54 UTC by agent "codex-listed-math", accepted by a
reviewer the same day; PDF CreationDate 28 Nov 2026; Lean declaration
`WallisEncoding.uniform_fixedPoint_proportions`, mean only). Its Theorem 1 gives the mean for every shape
(n−m, μ) and for LIS = n−m with error (3m²+4m)/n, via the same comparison |Fix − D| ≤ 2m, the same subset
sampler (union-bound failure m²/n) and a marked balanced word; a second, direct proof uses an encoding by
subsets and a bijection. It has no distributional statement. Restored and credited in the proof file.

Searches: arXiv API `abs:Wallis AND abs:"fixed points"` (1: the source), `abs:"Robinson-Schensted" AND
abs:"fixed points"` (9; none on this law), `abs:"longest increasing subsequence" AND abs:"fixed points"` (1,
1999, unrelated). Zenodo API: `Wallis AND "fixed points" AND Robinson` (0), `"2605.00378"` (0), `Erickson AND
"fixed points" AND shape` (0), `"nearly increasing"` (0), `Wallis AND "longest increasing" AND "fixed points"`
(0), `"fixed points" AND "longest increasing subsequence"` (0), `"fixed points" AND "Robinson-Schensted"`
(0), `Wallis AND "fixed points"` (1, unrelated), `"Problem 1.6" AND Erickson` (0). isitsolved.com search
("Wallis", "nearly increasing", "fixed points Beta", "Rayleigh"): only the Wallis note. Web search: nothing.
Classification: **NEW-EXTENSION** — the mean and both structural tools predate 2 Dec 2026 (and are credited);
the full squared-Beta law, the exact overlapping-subset proxy law, the improved acceptance bound and the
Rayleigh regime are not in the note or the source.

## 6. Reproducibility

`python3 self-posed/wave-31-6-near-increasing-fixed-point-law/checks/near_increasing_fixed_points.py`
from a clean worktree: `181271 subset pairs across exact conditional mass functions` and `(46233, 66)
permutations and shapes for independent RSK and hook checks`, exit 0, 0.4 s. Read the code: the proxy law is
compared in exact rationals against brute force over all ordered pairs of m-subsets (n ≤ 12, m ≤ 3; n ≤ 10,
m = 4), including overlaps; the tableau test is exhaustive through n = 8. SANITY-ONLY. Added a
Reproducibility section (command, expected output, role). The Monte Carlo of §2 was scratch only.

## 7. Changes made

- c07132f [Wave 31.6] Restore the Wallis-note citation, add prior work and replay section

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` credit/scope (replaces the text that calls 2611.00399 a bogus segment): "Source: Erickson arXiv:2605.00378 (Thm 1.5; Problems 1.6–1.7). Mean for all shapes, the tableau comparison and the subset sampler: Wallis note isitsolved.com journal iis:2611.00399 (29 Nov 2026). Retained scope: full squared-Beta limit law of F/n for fixed defect, exact proxy law, and W1 Rayleigh regime for defect o(n^(2/3))."
- `RANKING.md` blurb: "Erickson follow-up: full squared-Beta limit law for fixed points at any nearly increasing RS shape and a quantitative Rayleigh regime through defect o(n^(2/3)); the Wallis mean (all shapes) is in a 29 Nov 2026 isitsolved note."
- Rank 221: no change suggested.
