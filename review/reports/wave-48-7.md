---
id: Wave 48.7
rank: 171
path: results/number-theory-and-additive/wave-48-7-consecutive-weight-spectra/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 316143 unanswered; weights 1..n interval (OEIS A126972, Alekseyev 2012) and H=1 classical; Sun–Zhao 2012 is a different bound
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The one-hole classification of permutation spectra for consecutive weights is correct (Lean covers the counterexample and exceptional spectrum, the induction was read in full) and refutes MO 316143; the entry undercounted the counterexamples (for N=n every (m−1,m,…,m,m+1), m≥2, fails, not only m=2), now noted, and prior-work credits were added.
---

## 1. Statement reviewed

Theorem: for integers w_1 ≤ … ≤ w_N with consecutive differences 0 or 1, {Σ w_i π(i) : π ∈ S_N}
is the full integer interval [min, max] unless there are exactly three distinct weights and both
extremes occur once, in which case only the midpoint is missing. Corollary: Sun's MO 316143
conjecture (n ≥ 3, positive λ_k with differences 0/1 and gcd 1, p(F) > n+1, |A| ≥ n + δ_{n,3},
bound (Σλ)(|A|−n) + Σ_{k ≤ n/2}(n+1−2k)(λ_{n+1−k} − λ_k) + 1) fails over ℚ for the patterns
(1,2,…,2,3) with |A| = n ≥ 4 and (1,…,1,2) with |A| = n+1. Source opened (API: question; no
answers, no comments). The conjecture's bound equals the interval length on progressions, as
Sun explains, so one hole refutes it; recomputed (1,1,2) on {1,2,3,4}: {7,8,9,11,12,13}, bound 7.

Scope finding: for N = n there is no padding and the theorem applies to every λ_1 by translation,
so (m−1, m, …, m, m+1) is a counterexample for every m ≥ 2, n ≥ 4 (e.g. (2,3,3,4) on {1,2,3,4}:
6 values, bound 7; (3,4,4,5) likewise; (2,3,3,3,4) on [5]: 8 vs 9 — computed). The entry's
statement "exactly two exceptional patterns with λ_1 = 1" is true but its counterexample list was
incomplete; a marked campaign note now states the complete list of counterexamples given by the
classification on progressions (theorem unchanged).

Lean (`Wave48_7.lean`, statements read, no sorry): `rational_counterexample` (the n = 3 instance,
with the bound 7 literally), `exceptional_spectrum` (weights m with one m−1 and one m+1 on values
1..n: spectrum = (center−n, center+n) minus center, every m ∈ ℤ, every n). Not covered: the
interval half (induction). Badge 🟡 and SCOPES text are accurate.

## 2. Correctness

Read in full (the part Lean does not cover): width formula W = Σ_{i<j}(w_j − w_i) =
Σ c_j(N − c_j) with strictly increasing cuts; the endpoint-removal overlap criterion W ≥ 2L − 1
with L_max = Σ(H − w_i), L_min = Σ w_i, L_min + L_max = NH; the width bound W ≥ (N−1)H +
(H−2)(N−3); case H ≥ 4 ((H−2)² ≥ H−1); case H = 3, N ≥ 5 (exceptional deletion forces
multiplicities (1,1,N−3,1), L_max = N+2, W = 4N−6 ≥ 2N+3; both deletions exceptional only at N = 4);
case H = 2 (W ≥ 3N−5; exceptional deletion forces (2,N−3,1), L_max = N+1, needs N ≥ 6); base
cases H = 0, 1, the exceptional H = 2 pattern, and the three tabled patterns (0,1,2,3), (0,0,1,2),
(0,0,1,1,2) — all table tuples recomputed and correct. Exhaustiveness: N = 4 (H = 3) and N ≤ 5
(H = 2, pattern (2,N−3,1)) are exactly the tabled cases. No issue found.

## 3. Edge cases and hypotheses

n = 3 requires |A| ≥ 4 in the source, so (1,2,3) with N = n = 3 is excluded (entry handles this:
n ≥ 4 for N = n). gcd = 1 holds automatically for these patterns. λ_1 > 1 with N > n is outside
the classification (stated).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 316143 (Sun 2018) | source conjecture | opened (API), no answers/comments |
| MO 316142 (Sun 2018) | weights 1..n context | opened (API): no answers; one comment (Alekseyev → A126972). The entry's phrase "the nearby MO316142 counterexample is different" could not be traced to any posted counterexample; I computed that 316142's conjecture fails at n = 2 on {1,2,3} (values 4,5,7,8, bound 5) — the same padded (0,1,2) pattern — and reworded accordingly (original wording: "the nearby MO316142 counterexample is different and not scored here") |
| OEIS A126972 | (added) Σ kπ(k) fills range for n ≥ 4 | opened (JSON) |
| Sun–Zhao, J. Combin. Theory Ser. A 119 (2012) 364–381, arXiv:0810.0467 | (added) context | abstract read, Crossref metadata |
| Pohoata, arXiv:2601.12445 | distinction | abstract read; correctly distinguished |

## 5. Prior work

Queries: MO API (question, answers, comments, linked questions); OEIS A126972, A175929; arXiv
`abs:"linear extension" AND abs:"Erdos-Heilbronn"`, `abs:"permutations" AND abs:"distinct values"
AND abs:"sum" AND abs:"interval"`; web search for Sun's consecutive-weight conjecture and
counterexamples (found Wang–Sun, Electron. J. Combin. 33(2) (2026) P64, opened: different
restricted sumsets). No earlier refutation or classification found. `NO-EARLIER-MATCH`.

## 6. Reproducibility

`python3 checks/check-weight-spectra.py`: exit 0, 0.45 s, "1023 exact weight spectra checked; the
8 exceptional vectors have only their predicted midpoint hole." (= baseline). Code read: subset DP
over all assignments (exact), all normalized 0/1-step vectors N ≤ 10, brute-force cross-check
N ≤ 6. SANITY-ONLY (the base cases are certified by the explicit table). Added a Reproducibility
section with Lean coverage.

## 7. Changes made

- 308a301 [Wave 48.7] Complete the counterexample families and the prior-work credits
- c63c7d3 [Wave 48.7] Document the Lean coverage and the sanity-check replay
- (this commit) [Wave 48.7] Add review report — campaign header line added in 308a301

## 8. Open gaps and coordinator requests

No gaps; no Lean-statement mismatch. Shared-file requests:
- `catalog.tsv` scope column: "MathOverflow 316143 refuted even with normalized weights; exact
  consecutive-weight spectrum classification identifies the unique midpoint-hole family; on
  progressions the counterexamples are (m−1,m,…,m,m+1) for every m≥2 with |A|=n≥4, and
  (1,…,1,2) with |A|=n+1."
- `catalog.tsv` credit column (currently empty): "Weights 1..n interval known (OEIS A126972,
  Alekseyev 2012); MO 316143 unanswered; retained scope is the full classification and the
  counterexample families."
Rank 171 looks fine.
