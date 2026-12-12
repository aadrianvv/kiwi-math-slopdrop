---
id: Wave 60.8
rank: 164
path: partials/wave-60-8-mo372973-divisor-word-growth/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — improves Bowles (web note and PDF, 19 Oct 2026) lower bounds m log m − 2m log log m + O(m) to m log m − O(m); typical-word bound new
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The sparse-zero random construction correctly forbids all shifts below ≈ m²/4 and gives log M(m), log A(m) ≥ m log m − O(m), and the fair-bit argument gives the typical bound ½ m log m − m log log m − O(m); credits to Bowles's PDF, Farhi and a recent Left to Solve small-value Lean proof were added.
---

## 1. Statement reviewed

With d_n(x) = [x | n], N(w) the least n such that w ∈ {0,1}^m occurs in d_n at some k ≥ 1,
M(m) = max N(w), A(m) = 2^{−m} Σ N(w): (i) liminf (log M(m) − m log m)/m ≥ 1 − 2 log 2;
(ii) liminf (log A(m) − m log m)/m ≥ 1 − 3 log 2; (iii) for uniform random w, with probability
→ 1, log N(w) ≥ ½ m log m − m log log m − O(m). Source MO 372973 (Törmä 2020; fetched via API:
question and two comments, no answers) asks for the growth rates of M and A; the entry is
correctly labelled a partial (exact orders open) and its conventions (k ≥ 1, positions k+i,
0 ≤ i < m) match the source. Definitions were added to the file.

## 2. Correctness

Read in full: both inequalities (1) (prime-power incidence count; pairwise coprimality of the
residual parts because p^{e_p+1} ≥ m has at most one multiple in the window); the dense-word
construction — Markov for ≤ √m zeros; union bound m²ε³ = m^{−1/4} for small prime-power classes;
prime count in (u, y] and uniqueness of the large prime factor below u²; at most two large maximal
prime powers in (m/3, m/2] per candidate (three coprime ones exceed m³/27 > u²); partner
existence; support size ≤ 3, each position in ≤ 5 supports, greedy disjoint subfamily of size
Ω(m/log m); failure exp(−Ω(m^{1/4}/log m)) against O(m²) shifts; final Stirling computation
(recomputed: (m−√m)(2 log m + 2 log(1−η) − 2 log 2) − log (m−1)! = m log m + (1 − 2 log 2 +
2 log(1−η))m − o(m)); A ≥ 2^{−m}M. Typical-word part: residue classes of size ≥ 10 log m
(union bound m^{2−10 log 2} → 0); candidate count Ω(m/log m); deterministic bound
Σ_i log gcd(k+i, L) ≤ log (m−1)! + log L; Hoeffding with weights O(log m) for k ≤ m^4 and
deviation m (exp(−Ω(m/log² m)), union over m^4 shifts); log(u² − m) = 2 log m − 2 log log m −
O(1) with u = m/(20 log m); the k > m^4 case via the first inequality. No issue found.
Confidence "medium" only because the argument is probabilistic bookkeeping without any
independent check (none needed for the proof).

## 3. Edge cases and hypotheses

All statements are asymptotic; η ∈ (0, 1/3) fixed then η → 0 after the liminf (order of limits
correct). The existence of one word with all properties follows from probability 1 − o(1) > 0.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 372973 (Törmä 2020) | source, Prop. 1 upper bound, Prop. 2 lower bound | opened (API) |
| Bowles, web note (19 Oct 2026, updated 27 Oct) and PDF "Lower bounds and position dependence in binary divisibility patterns" | previous lower bounds, upper bound, Lemma 3 | both opened and read in full (Thm 1, Lemma 3, Thm 4) |
| Farhi, C. R. Math. 341 (2005) 469–474, Thm 2.3 | (added) lcm bound, as cited in the question | not opened; citation as given in the MO question |
| Left to Solve mo-372973 (2026-12-05, PR 179392) | (added) Lean proof of M(1..6) | page opened; PR not accessible (github.com unreachable) |

## 5. Prior work

Queries: MO API (answers/comments, newest included); Bowles site index (no later post on the
topic through 2026-12-11); Left to Solve page; OEIS searches "1,3,20,168,660,3960",
"1,3,20,168,504,3960", "1,3,6,20,168,990,3960" (no sequence); arXiv `abs:"divisibility pattern"
OR abs:"divisibility patterns"`, `abs:"divisor" AND abs:"binary word" AND abs:"witness"`; web search
"Törmä divisibility patterns binary words witness m log m 2026". The only prior asymptotic work
is Bowles's note, correctly credited; the entry's bounds remove its −2m log log m term and the
typical-word bound is not in it. `NEW-EXTENSION`.

## 6. Reproducibility

No computation is bundled or needed (computation role NONE, recorded in the file).

## 7. Changes made

- 5215bfe [Wave 60.8] Define the quantities and complete the prior-work credits
- (this commit) [Wave 60.8] Add review report — campaign header line added in 5215bfe

## 8. Open gaps and coordinator requests

No gaps. Shared-file request — `catalog.tsv` credit column: "Credits Bowles (web note and PDF,
19 Oct 2026) for m log m − 2m log log m + O(m), the upper bound and Lemma 3 (Farhi-type lcm
bound); Left to Solve Lean values M(1..6) noted; retained contribution is removing the log-log
loss and proving the typical-word lower bound." Rank 164 looks fine.
