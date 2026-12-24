---
id: Wave 10.7
rank: 236
path: results/enumerative-combinatorics/wave-10-7-signed-displacement-no-pop-match/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — source Yap–Wehlau–Zaguia EJC 28(3) P3.18 §8; k=2 case Gao–Kitaev 2019 / OEIS A214663 credited; k=3..5 sequences not in OEIS
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For each k a finite transfer matrix (states = partitions of size ≤ k) counts permutations with all prefix sums of π_j − j at most k, and a complementation argument shows that for k ≥ 3 the counts never equal |Av_n(R_ℓ)|; both parts check, and the k ≤ 2 matches (ℓ = k+2) complete the picture.
---

## 1. Statement reviewed

S_(k,n) = {π ∈ S_n : D_i = Σ_(j≤i)(π_j − j) ≤ k for all i}. R_ℓ = POP of size ℓ with the single relation
"first entry > last entry" (Yap–Wehlau–Zaguia Def. 5.1), so π avoids R_ℓ iff π_i < π_j whenever
j − i ≥ ℓ−1. Theorem: (a) for every k ≥ 0, |S_(k,n)| = eᵀM_kⁿe for an explicit finite matrix M_k;
(b) for every k ≥ 3 and ℓ ≥ 2 the sequences |S_(k,n)| and |Av_n(R_ℓ)| differ.

Source (arXiv 2101.12061 PDF, §8, read; journal version EJC 28(3) (2021) #P3.18 confirmed on the EJC
site): "It could also be interesting to enumerate S_(k,n) ... for all k ≥ 3, and check if there exist any
k and ℓ such that |S_(k,n)| = |Av_n(R_ℓ)| for all n ≥ 1." The entry answers both requests ("enumerate" in
the sense of a rational generating function per k). Catalog wording "Count the signed-displacement
pattern-avoidance classes and test for higher R-equivalence. — The draft gives exact counts and disproves
the proposed higher R-equivalence" is loose: S_(k,n) is not a pattern class and the source proposed no
equivalence, it asked whether one exists. Replacement in section 8. No Lean formalization.

## 2. Correctness

Read in full. Part (b): n0 = min{n : ⌊n²/4⌋ > k}; equality forces ℓ = n0 and exactly n0!/2 forbidden
at n0. The complement map c sends D_i to i(n−i) − D_i; if π and cπ both violated, 2(k+1) ≤ D_i − D_j +
j(n−j) ≤ ab+bc+ca ≤ n²/3 (both cases of the bound on D_i − D_j checked), while k ≥ ⌊(n−1)²/4⌋ gives
2(k+1) ≥ (n−1)²/2 + 3/2 > n²/3 (n² − 6n + 12 > 0). So c injects forbidden into allowed. The zigzag
1, n, 2, n−1, … and its complement are both allowed at n0: I checked this directly for every
3 ≤ k ≤ 3000. Hence fewer than n0!/2 are forbidden. Part (a): the (U,V) encoding, the bound h ∈
{1−k, …, 1+k} on the next offset, and the bijection with transition histories are correct; reachable
states are exactly the partitions of size ≤ k (state counts 1, 2, 4, 7, 12, 19, 30, 45 for k = 0..7
equal Σ_(m≤k) p(m)).

Independent computation (scratch): a subset DP (|S_(k,n)| = number of chains ∅ ⊂ A_1 ⊂ … ⊂ [n] with
sum(A_i) − i(i+1)/2 ≤ k) agrees with the bundled transfer for k = 0..6, n ≤ 16. Brute force
|Av_n(R_ℓ)| for ℓ = 3..6, n ≤ 9: R_3 Fibonacci, R_4 = A214663 values, R_5 1, 2, 6, 24, 60, 150, …,
R_6 1, 2, 6, 24, 120, 360, …; the k = 3 values 1, 2, 6, 20, 48, … differ at n = 4 as predicted.

## 3. Edge cases and hypotheses

k = 0, 1, 2 do match R_2, R_3, R_4 respectively (k = 2 known; k = 0, 1 trivial); the theorem is stated
for k ≥ 3, as the source asks. ℓ ≥ 2 covers all R_ℓ. The n0 = 4, 5 cases of the zigzag bound are
handled separately in the text and also covered by my check.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Yap–Wehlau–Zaguia, EJC 28(3) (2021) #P3.18 (arXiv 2101.12061) §5, §8 | definitions of R_k, S_(k,n), the question | arXiv PDF read; EJC page opened |
| Gao–Kitaev, EJC 26(3) (2019) #P3.26 | k = 2 observation | via YWZ §5 and OEIS A214663 links; not opened |
| OEIS A214663 | k = 2 sequence and g.f. | opened |

## 5. Prior work

Queries. Zenodo: `"signed displacement"` (15, none about permutations' prefix sums), `"signed
displacements"` (2, unrelated), `"partial sums of signed displacements"` (0), `"2101.12061"` (0),
`"Yap" AND "Zaguia"` (0), `"partially ordered pattern" AND displacement` (0), `"A214663"` (0),
`"partially ordered patterns" AND permutations` (5: He's notes on flat POPs and TRIP–Stern nodes,
Li–Kitaev king permutations, Kitaev–McAllister; none on S_(k,n) or R_ℓ matches). arXiv full-text:
`partial sums of signed displacements` (nothing relevant), `partially ordered patterns permutations
enumeration` (11; none on this question). OEIS: k = 3, 4, 5 sequences "No results"; k = 2 is A214663.
`review/ZENODO-OVERLAPS.md`: no row. Classification NO-EARLIER-MATCH; the k = 2 case and the definitions
are credited. The transfer-matrix method itself is standard (finite-state description of bounded
prefix excess).

## 6. Reproducibility

`python3 checks/replay_signed_displacement.py` from the entry directory: exit 0, 0.10 s; prints the
transfer/brute agreement line and "Four-element poset extension counts: [1, 2, 3, 4, 5, 6, 8, 12, 24]".
The last two checks in the script (compositions; poset linear extensions) belong to other §8 questions
and are unused here; noted in the proof file. Role SANITY-ONLY. Added a Reproducibility section.

## 7. Changes made

- 1df8eab [Wave 10.7] Add scope line, prior-work section (k <= 2 matches, Gao–Kitaev, A214663) and replay notes
- (this report) [Wave 10.7] Add review report

## 8. Open gaps and coordinator requests

No open gap.
- `catalog.tsv` scope column for Wave 10.7, replace with: "Yap–Wehlau–Zaguia §8: a finite transfer matrix (rational generating function) for permutations with all prefix sums of signed displacements at most k, for every k; and for no k >= 3 does the count equal #Av_n(R_ℓ) for all n (matches exist only for k <= 2, with ℓ = k+2)."
- `catalog.tsv` credit column (currently empty): "Question: Yap–Wehlau–Zaguia, EJC 28(3) P3.18, §8. The k = 2, ℓ = 4 equality is Gao–Kitaev's observation (EJC 26(3) P3.26; OEIS A214663)."
- `RANKING.md` blurb: replace "Count the signed-displacement pattern-avoidance classes and test for higher R-equivalence. — The draft gives exact counts and disproves the proposed higher R-equivalence." by "Transfer-matrix enumeration of bounded signed-displacement prefix sums for every k, and no k >= 3 matches any POP R_ℓ."
- Rank 236 is fine.
