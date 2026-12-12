---
id: Wave 43.2
rank: 117
path: results/graphs-and-algorithms/wave-43-2-positive-alternating-prefixes/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 508213 unanswered; only ingredient is 3-PARTITION (Garey–Johnson 1975); sibling MO 508186 (Jeřábek, poly-time) is a different variant
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The 3-PARTITION reduction proving strong NP-completeness of Rempe's reflected alternating-prefix problem (MO 508213) is correct in every step I recomputed; no earlier solution found; prior-work and replay documentation added.
---

## 1. Statement reviewed

Input: a multiset of positive integers in unary. Question (MO 508213, L. Rempe, 16 Feb 2026, opened
via API): is there an ordering with Σ(−1)^j a_j = 0 and Σ_{j≤k}(−1)^{k−j}a_j > 0 for k < n,
i.e. x_k = a_k − x_{k−1}, x_0 = 0, x_1..x_{n−1} > 0, x_n = 0; "Is it in P, or is it
NP-complete?" Claim: NP-complete with unary input, even for odd n, exactly two 1s, all other
labels even, ≥ (n−1)/2 equal labels. This is exactly the question; the entry correctly
distinguishes MO 508186 (non-reflected partial sums, Jeřábek's poly-time answer, read).

## 2. Correctness

Read in full and recomputed every displayed formula: (i) the two 1s are the endpoints (interior
labels are sums of two positive integer states); (ii) halving, the alternating total mod K gives
1 + 4(m−2e) ≡ 0, and 4m ≡ 1 (mod K = 4m−1) yields 2(m−e) ≡ 0 with 0 ≤ 2(m−e) < K, so e = m and the
m distinguished labels fill the m even positions; (iii) the state formulas K S_j + 1/2 − 4j and
K(q−S_j) + 4(j+1) − 1/2 by induction (checked the j → j+1 step), the correction bounds
4(m−2)+1/2 < K and 4(m−1) − 1/2 < K, and the closing values (state 1/2 at position 2m since
S_{m−1} = q+1 = 3B+2); (iv) increments sum to q+1; forward direction (+1, triples each followed by
−3B, then +(3B+1)) keeps interior totals in [1, 3B+1]; converse: S_j mod 3 counts exceptional
increments seen, T_j ∈ [0, B], the large exceptional step and each −3B step are forced
(0 → B, B → 0), blocks between negatives go 0 → B monotonically, the large-exceptional block
contains no v_i, and B/4 < v_i < B/2 forces triples. Polynomial size: labels O(tB), O(t) labels.
All correct.

## 3. Edge cases and hypotheses

t ≥ 1 gives m ≥ 7 and n = 2m+1 ≥ 15. Smallest increment label 2K(q−3B) = 2K > 0. The j = 0 and
j = m−1 boundary states handled separately (both checked). 3-PARTITION's strong NP-completeness
holds with the strict bounds B/4 < v_i < B/2 used here.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 508213 (Rempe) | source | opened via API: body, 0 answers, 0 comments (11 Dec 2026) |
| MO 508186 | distinction | opened: question and Jeřábek's answer read |
| Garey–Johnson, SIAM J. Comput. 4 (1975) 397–411, doi 10.1137/0204035 | 3-PARTITION strongly NP-complete | metadata via Crossref (standard fact) |

## 5. Prior work

Queries: web search `"508213" mathoverflow alternating sums permutation NP-complete`; arXiv
`abs:"alternating sum" AND abs:NP-complete AND abs:ordering`, `abs:"alternating sums" AND
abs:permutation AND abs:NP`, `abs:reordering AND abs:"strongly NP" AND abs:prefix` (no hits);
Zenodo `"alternating sums" permutation NP-complete`, `508213`, `alternating prefix NP-complete
3-partition`, `Rempe alternating permutation` (no relevant hits); MO thread and sibling read in full.
No earlier solution. Classification NO-EARLIER-MATCH (negative search result).

## 6. Reproducibility

SANITY-ONLY. `python3 checks/replay-positive-alternating-prefixes.py`: exit 0, 1.7 s, "331
3-partition instances (including 94 no-instances) matched …; 75 also matched direct full-ordering
search." (matches baseline). Code read: exhaustive over 3-PARTITION instances t ≤ 3, 6 ≤ B ≤ 23;
compares brute-force triples, the increment-walk criterion and (t ≤ 2, B ≤ 20) direct search over
orderings of the constructed labels. Added command, output, runtime and role to the proof.

## 7. Changes made

- 93ca0b7 [Wave 43.2] Add prior-work statement and replay command
- (this commit) [Wave 43.2] Add review report

## 8. Open gaps and coordinator requests

None. Rank 117 seems fine: a clean answer to a recent, unanswered MO complexity question by a
standard reduction.
