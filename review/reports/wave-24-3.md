---
id: Wave 24.3
rank: 36
path: results/enumerative-combinatorics/wave-24-3-random-permutation-pattern-law/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — answers §4 questions of the withdrawn arXiv:2601.13194v1; consistent with the Féray/Godbole upper bound 0.608·2^n reported there
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: X_n/2^n → ∏(1−2^{-(a+b)})^{Z_{a,b}} with Z_{a,b} i.i.d. Poisson(2), E X_n ~ e^{-2}2^n and Var X_n ~ (e^{-34/9}−e^{-4})4^n are correctly proved; exact moments (n≤9) and Monte Carlo (n≤22) agree, including the O(1/n) size of the swap-reduction error.
---

## 1. Statement reviewed

X_n = number of distinct classical patterns (all lengths) of a uniform π ∈ S_n. Claim:
X_n/2^n → Y = ∏_{a,b≥1}(1−2^{-(a+b)})^{Z_{a,b}}, Z_{a,b} independent Poisson(2); E X_n ~ e^{-2}2^n;
Var X_n ~ (e^{-34/9} − e^{-4})4^n (= 0.0045578·4^n); plus (§4) the joint law of the
fixed-density counts X_{n,⌊αn⌋}/C(n,⌊αn⌋) with factors 1 − α(1−α)^{a+b−1} and mean
exp(−2(1−α)/α). Source: arXiv:2601.13194v1 §4 ("What is the value of lim E(X_n)/2^n …? What is
the variance of X? What is the distribution of X? How should X be normalized…") — read in the
v1 PDF. v2 (27 Mar 2026) is a withdrawal: "There was a mistake in the last section. The main
result is not true. A corrected result with a fifth (new) author will be posted in the future."

## 2. Proof read

- **Canonical-subset identity** X_n/2^n = P_S(S is the lexicographically least occurrence of
  its pattern | π): OK. A descending swap (j ∈ S, S ∩ B(i,j) = {j}) gives an earlier equal
  occurrence: re-derived. OK.
- **Model**: fixed label set S with two independent uniform orders; π is independent of the
  position set of S. Checked. OK.
- **Maps f: S→T** preserving both orders: functional graph = paths (no cycles), r moved
  sources, c paths, r+c moved labels; each path in one anchor gap per coordinate; per-gap
  bound C(q,p)²p!; total ≤ h!4^{r+c}c!C(h+c,c); probability ≤ 4^{r+c}(h+c)!/(h+r+c)!; for
  n/3 ≤ k ≤ 2n/3 the r denominator factors have product ≥ (n/(6e))^r (both cases r ≤ k/2,
  r > k/2 re-derived). Count of f: C(k,r)C(n−k,c)r!C(r−1,c−1) ≤ 2^r n^{r+c}/c! (each f counted
  once with paths ordered by endpoint labels). Expectation ≤ D^r n^{c−r}/c!. Tail and O(1/n)
  bounds for c<r, and the repeated-gap fraction ≤ r(r−1)/(h+1) for c=r: re-derived. OK.
- **Remaining maps** are disjoint single swaps in distinct anchor gaps in both coordinates;
  the first differing position of a lex-earlier T is some t_i < s_i, and B(t_i,s_i) ∩ S = {s_i}:
  a descending swap. OK.
- **§2** joint Poisson(2) limit of close-pair counts by factorial moments (E Z_{a,b} =
  2(n−a)(n−b)/(n(n−1))); disjoint supports of size a+b w.h.p.; product formula on disjoint
  supports. OK.
- **§3** |B(i,j)| ≥ 1+max(a,b), expected count ≤ 2 per (a,b), tail Σ(2m−1)2^{-m} = O(R2^{-R});
  sandwich G_{n,R} ≥ P(canonical) ≥ G_{n,R} − (error): OK. Moments: E Y = exp(−2(Σ2^{-a})²) =
  e^{-2}; E Y² = exp(2Σ((1−2^{-m})²−1)) = exp(−4 + 2/9) = e^{-34/9}; recomputed. OK.
- **§4** density version: P(descending swap at a support of size m) =
  (k/n)(n−k)_{m−1}/(n−1)_{m−1} → α(1−α)^{m−1}; Σ_{a,b} α(1−α)^{a+b−1} = (1−α)/α; the
  without-replacement coupling bound; covariance factor exp(2Σp_α p_β). Re-derived. OK.

## 3. Edge cases and hypotheses

Empty pattern: changes X_n by 1. Sizes outside [n/3, 2n/3]: exponentially small mass.
a or b ≥ n: zero contribution. The convergence of moments uses 0 ≤ X_n/2^n ≤ 1.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| arXiv:2601.13194v1, §1, §4; v2 withdrawal comment | source questions; Féray/Godbole upper bounds; withdrawn lower bound | v1 PDF opened and read; abs page (v2 comment) read |
| Allen et al. arXiv:2011.12179; Godbole–Swickheimer arXiv:2310.14071 | consecutive analogue (credit only) | metadata/abstracts only |
| Poisson(2) limit of adjacent-value pairs (classical) | context; the proof reproves what it needs | not opened |

## 5. Prior work

Queries: arXiv API: au:Godbole AND abs:patterns; abs:"distinct patterns" AND "random
permutation"; au:Feray AND patterns AND random; "number of distinct patterns"; "distinct
subpermutations"; one web search (e^{-2}, Godbole, Féray). OEIS for Σ_π X_n(π) = 28, 178,
1474, 15224, 189524 (with/without empty pattern): no entry. No corrected version of the
source found on arXiv as of 2026-12-10. Classification NO-EARLIER-MATCH.

## 6. Reproducibility

Computation SANITY-ONLY. Bundled `check_03_random_permutation_pattern_law.py`: 0.3 s, PASS
(output in REPLAY.md). Added `checks/pattern_law_mc.cpp` (independent C++): exact Σ X and
Σ X² for n = 3..9 (Var/4^n = 0.00347 → 0.00407, limit 0.00456); E X_n/2^n = 0.2496 at n = 9;
Monte Carlo E X_n/2^n = 0.216, 0.199, 0.185, 0.167 at n = 12, 16, 20, 22 against the
finite-n Poisson prediction exp(−2(n−2)²/(n(n−1))) = 0.220, 0.195, 0.182, 0.177 (n=22 has only
40 samples), Var ≈ 0.0043–0.0049; mean gap between the no-descending-swap fraction and
X_n/2^n = 0.0227, 0.0183, 0.0148, 0.0113 (≈ 0.3/n, as §1 predicts). The exact sums for
n ≤ 6 reproduce the bundled script's 16910. Added `checks/REPLAY.md`.

## 7. Changes made

- 63703a4 [Wave 24.3] Add self-contained statement and source description
- 994ee2c [Wave 24.3] Add prior-work credits and reproducibility labels
- 59e2e9c [Wave 24.3] Add exact-moment / Monte Carlo check and REPLAY.md
- (this commit) [Wave 24.3] Add first-read review report

## 8. Open gaps and coordinator requests

None mathematical. The catalog `scope_summary` attributes the result to
"Borrás-Serrano–Byrne–Godbole–Veimau 2026 §4", which reads as if they proved it; suggest:
"Answers the questions of Borrás-Serrano–Byrne–Godbole–Veimau (arXiv:2601.13194v1, §4;
preprint withdrawn): E X_n ~ e^{-2}2^n, explicit nondegenerate independent-Poisson-product
limit law for X_n/2^n, and Var X_n ~ (e^{-34/9}−e^{-4})4^n for distinct classical patterns."
