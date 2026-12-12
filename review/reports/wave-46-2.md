---
id: Wave 46.2
rank: 102
path: partials/wave-46-2-reed-muller-runlength-high-rate/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — dual-code counting identity is Rameshwar–Kashyap arXiv:2301.05098 Thm III.1; weight bound Samorodnitsky–Sberlo arXiv:2008.07236 Prop 1.3; rate bounds R−3/8 and min(7R/8, κ₁) in arXiv:2211.05513
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The transfer-matrix bound |S(w)| ≤ 2φF_{N+2}φ^{−|w|} and its combination with the Samorodnitsky–Sberlo RM weight bound give the stated all-coset, all-ordering relative asymptotic above rate φ^{−1/(2 ln 2)}; the dual-code counting identity was Rameshwar–Kashyap's (arXiv:2301.05098) and is now credited, with a quantified statement added.
---

## 1. Statement reviewed

For RM(m, r_m) with liminf rate > φ^{−1/(2 ln 2)} = 0.7067198… (recomputed), there are c, K, m₀
such that for m ≥ m₀, every coordinate ordering and every coset y + C_m, the number of words with
no two consecutive ones is F_{N+2} 2^{−D_m}(1 + O(e^{−c 2^{r_m+1}})), uniformly. Source MO 389817
(Rameshwar 2021, fetched via API; no answers, five comments) asks for the number of codewords of
RM(m, r) under a Gray ordering with no consecutive ones, and for lower-bound techniques. The entry is
an asymptotic answer for the code itself (y = 0) at rates above the threshold, in any ordering,
plus all cosets; "Partial Theorem" and the scope line are accurate. I added a quantified statement.

## 2. Correctness

Read in full. Transfer identity S(w) = eᵀD^{w₁}T…TD^{w_N}e (checked). Norms recomputed: TDT =
[[0,1],[1,1]] (norm φ), TDTDT = diag(−1,1) (norm 1). Block bookkeeping: triple blocks use T-factors
(p−1,p),(p,p+1),(p+1,p+2) and the next triple starts at (p+2,p+3); tails and different runs are
separated, so factors are disjoint; savings ≥ number of interior marks ≥ s − 2; |eᵀMe| ≤ 2‖M‖; so
|S(w)| ≤ 2φ^{N+1−s} ≤ 2φF_{N+2}φ^{−s} using F_{N+2} ≥ φ^N. Exhaustive check of |S(w)| ≤ 2φ^{N+1−|w|}
for all w, N ≤ 16 (max ratio 0.382; not bundled). Coset identity and relative-error bound checked.
RM step: auxiliary RM family of rate → q ∈ (limsup D_m/N, 1 − 0.7067) exists (binomial-CDF jumps
O(m^{−1/2})) and contains C_m^⊥ eventually; Prop 1.3 gives a_s ≤ K(1−q*)^{−2 ln 2 s}, and
(1−q*)^{−2 ln 2}φ^{−1} < 1 ⇔ q* < 1 − φ^{−1/(2 ln 2)}; dual minimum distance 2^{r_m+1}; geometric tail.
Black-box hypotheses: Prop 1.3 is stated for an RM code of rate R with |R*−R| = o_n(1) and an O(·)
that, in its proof, comes from absorbing 2^{o(√n)} using minimum distance Ω(√n); for the auxiliary
family q < 1/2, so its degree is below m/2 and its minimum distance is ≥ √N — the hypothesis holds.
Ordering independence: dual weight enumerator is permutation-invariant and the S-bound depends only
on |w|. No issues.

## 3. Edge cases and hypotheses

Full code (r_m = m): dual {0}, exact. The threshold is a limitation of the method (weight-bound
exponent 2 ln 2 against decay φ), not claimed sharp. The constants depend on the rate margin only.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 389817 | source | opened (SE API, body + comments) |
| Samorodnitsky–Sberlo arXiv:2008.07236, Prop 1.3 | RM weight bound | opened, statement and proof of first claim read |
| Rameshwar–Kashyap arXiv:2211.05513 | context; Thms III.2, III.4 rate bounds (added) | opened, theorem statements read |
| Rameshwar–Jain–Kashyap arXiv:2309.08907 | sampling estimates | opened, intro read |
| Rameshwar–Kashyap arXiv:2301.05098 (added) | counting identity Thm III.1; (d,∞)-RLL Fourier recurrence | opened, §§III, IV.C read |
| Rameshwar–Kashyap arXiv:2201.02035 | upper-bound technique (context) | opened, §V skimmed |

## 5. Prior work

Queries: arXiv API au:Rameshwar (all 40 titles scanned); abs:"Reed-Muller" AND constrained AND
codewords; abs:"Reed-Muller" AND runlength; abs:"Reed-Muller" AND "consecutive ones" (no hits); MO
389817 comments (asker's own follow-up papers). Found: the asker's 2023 paper 2301.05098 already has
the dual-code counting identity (the entry called it "standard duality" without citation) and
exact small counts; 2211.05513 has rate bounds R − 3/8 (lower, lexicographic) and min(7R/8, κ₁)
(upper); the entry's estimate implies the exact exponent R − (1 − κ₁) for R > 0.7067, which I note
in the file as a comparison. No asymptotic all-coset count found. `NO-EARLIER-MATCH`.

## 6. Reproducibility

No computation in the proof and none bundled (baseline has no entry). Recorded the exhaustive
Fourier-bound check in the file as a remark; added a Reproducibility section.

## 7. Changes made

- 1522ac5 [Wave 46.2] Credit Rameshwar-Kashyap counting identity, add quantified statement and prior work
- (this commit) [Wave 46.2] Add review report — campaign header line; two wording fixes in the credit list

## 8. Open gaps and coordinator requests

None. `catalog.tsv` credit column replacement: "Uniform all-coset/all-order rate threshold;
counting identity from Rameshwar–Kashyap (arXiv:2301.05098, Thm III.1) and RM weight bound from
Samorodnitsky–Sberlo (Prop 1.3) credited; improves the R−3/8 rate lower bound of arXiv:2211.05513
above rate 0.7067." Rank 102 looks reasonable.
