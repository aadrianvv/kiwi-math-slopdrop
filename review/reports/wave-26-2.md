---
id: Wave 26.2
rank: 147
path: self-posed/wave-26-2-two-progressions-mixed-fold-monotonicity/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — k=2 is Chu, Integers 20 (2020) #A87 Thm 1.1; higher-fold monotonicity not found
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For a union of two same-step progressions, |(k−s)A − sA| is nondecreasing in s up to k/2 for every k; the interval-chain proof is correct in both regimes, the theorem is now stated with quantifiers, credits are completed, and a small exhaustive sanity check (previously only mentioned) is bundled.
---

## 1. Statement reviewed

A = union of two finite APs with the same nonzero step (any offsets/lengths/overlaps); for k ≥ 1
and 0 ≤ s < s+1 ≤ k/2, |(k−s)A − sA| ≤ |(k−s−1)A − (s+1)A|. Self-posed generalization of Chu's
k = 2 theorem (|A+A| ≤ |A−A|). The header and text describe it accurately; a precise Theorem
paragraph was added. The different-step remark (counterexample {0,5} ∪ {36,38,40}, k = 8) is
outside the theorem and correctly labelled.

## 2. Correctness

Read in full (no Lean): the normal form; the interval formula (1) (recomputed: maximal
j = min(s,k−l), translation by s(b+c), endpoints lb + ω(l−r)_+ and lb + ka + ω min(l+s,k));
the disjoint-residue case (derivative ω(r−s) ≥ 0); separated-start regime b ≥ 0 — monotone
endpoints in each chain, union length = span − Σ positive gaps, per-endpoint rates, the
reflection pairing l' = k−l (predecessor exists ⇔ successor exists), and the gap-difference
bracket (j−r)_+ − 2s + min(k−j+s,k) with its three cases (recomputed: b-terms cancel; values
k−2s, r−j, 0); reflection b ↦ −b−ω for b < −ω; nested regime: displacements p d and (ω−p) d,
overlap conditions pq ≤ kc and (ω−p)q ≤ kc (valid because both sides exist only when q ≤ k),
the r-independence of the infinite-chain loss sum, the excess E(d) = (ωd−pq)_+ + (ωd−(ω−p)q)_+
(recomputed), the summation ranges 1..q−r−1 and 1..q−s−1, impossibility of both sides missing
(q ≤ k+1), and the final comparison q−r ≤ q−s−2. No issue found.

## 3. Edge cases and hypotheses

ω = 0 (equal lengths) forces b = 0 in the nested regime, covered by the separated case; b = 0
(q = 1); q = k+1 and irrational b (all chains singletons); overlapping progressions (sums are
over choices, so overlaps are harmless); k = 1 (s = 0 only). The bundled check covers all
regimes for small parameters.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Chu, Integers 20 (2020) #A87, arXiv:1906.03793 | k = 2 same-step case | opened; Thm 1.1 and intro read; no higher-fold statement |
| Chu, J. Integer Seq. 22 (2019) Art. 19.3.7 | (added) Conjecture 17 | opened, §6 read |
| Kumar–Mohan–Pandey, Integers 26 (2026) #A58 | different-step k = 2 | opened; abstract/intro read: proves d1 ≠ d2 when max X1 < min X2, two cases left open (entry's "two rational-overlap regimes" is a paraphrase; reworded) |
| Iyer–Lazarev–Miller–Zhang, J. Number Theory 132 (2012) 1054–1073 | (added) generalized-MSTD context | abstract read, Crossref metadata |

## 5. Prior work

Queries: arXiv `abs:"arithmetic progressions" AND abs:"sum-dominant"`, `abs:"generalized" AND
abs:"MSTD"` (18 hits incl. 2026 He–Daniewski–Miller 2610.08394 and Khan 2611.23338, abstracts
read: random/constructive, unrelated), `abs:"sum-dominant"` (all 16 hits listed newest first),
`abs:"union of two arithmetic progressions"`, `abs:"sums and differences" AND abs:"arithmetic
progressions" AND abs:"union"`; web searches for "(k−s)A − sA", "hA − (k−h)A", "generalized
sum-dominant" with unions of two progressions. Nothing beyond k = 2 for unions of progressions.
`NEW-EXTENSION` of Chu's theorem.

## 6. Reproducibility

No check was bundled although the text said "The replay verifies these exact counts". Added
`checks/check_mixed_fold_monotonicity.py` (exhaustive: 0 ≤ a ≤ c ≤ 5, 1 ≤ q ≤ 6,
|B| ≤ q(c+3), 1 ≤ k ≤ 9; plus the counterexample). `python3 checks/check_mixed_fold_monotonicity.py`:
exit 0, 6.8 s, "51408 same-step (A,k) cases monotone; different-step counterexample counts
[241, 302, 315, 314, 315]". SANITY-ONLY. The header status line is left as ⬜ (status_change
⬜→⚙️ requested).

## 7. Changes made

- fe73db1 [Wave 26.2] State the theorem precisely and complete the prior-work credits
- 4cc6096 [Wave 26.2] Bundle a sanity check and document the replay
- (this commit) [Wave 26.2] Add review report — campaign header line added in fe73db1

## 8. Open gaps and coordinator requests

No gaps. Shared-file requests:
- Status ⬜ → ⚙️ (catalog, RANKING row, header) with the new check.
- `catalog.tsv` credit column: "Higher-fold same-step sign-balancing monotonicity (Chu 2020 k=2
  same-step and Kumar–Mohan–Pandey 2026 different-step k=2 credited). Sanity check bundled in
  the 2026-12 campaign."
Rank 147 looks fine.
