---
id: Wave 32.7
rank: 61
path: results/graphs-and-algorithms/wave-32-7-lason-online-tree-components-constant/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Lasoń (RSA 2021, arXiv:2001.07870) Thm 3.2 gives n/4+o(n) and poses the constant as Q5.2; Benevides–Sulkowska (Discrete Math. 2022) only bounded-degree asymptotics
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The drift/compensator argument with the per-colour Φ(δ√Q) pathwise bound correctly gives E[C(τ)] ≤ n/4+43 for every tree and every full-information stopping rule, answering Lasoń's Question 5.2; edits were a precise statement of the FI model and a prior-work section.
---

## 1. Statement reviewed

For every n, every tree G on n vertices activated in uniformly random order, and every
full-information stopping algorithm A (deciding after each activation from the set of active
vertices), the expected number of components of the active induced subgraph at stopping is
≤ n/4 + 43; the bound holds even in the richer continuous-time model where i.i.d. uniform
arrival times are observed and stopping between arrivals is allowed. Source: Lasoń,
arXiv:2001.07870v2 (RSA 59 (2021) 267–287), §5, Question 5.2 (fetched, text read): "Does there
exist an integer N such that if G is a tree on n vertices, then max_A CC_G(A) ≤ n/4 + N?" — the
max is over FI algorithms (Theorem 3.2 context). The entry answers the question completely
(existence of N), with N = 43; no sharp N is claimed. Header and scope line accurate. I added a
precise statement of the FI model and the reduction from discrete to continuous stopping.

## 2. Correctness

Read in full (no Lean):
- Component formula C(t) = X_r + Σ X_v(1−X_{p(v)}) and the drift: re-derived by grouping, per
  vertex v ≠ r, the jump at v's arrival (+(1−X_{p(v)})) and at p(v)'s arrival (−X_v), giving
  (1−X_{p(v)})(1−2X_v)/(1−t). Correct. Integrability: |summand| ≤ unseen-parent indicator, whose
  expectation times 1/(1−t) is 1, so the compensator identity E C(τ) = E∫_0^τ D holds for all
  stopping times τ ≤ 1.
- Excess over time 1/2 bounded pathwise by ∫_0^{1/2}(−D)_+ + ∫_{1/2}^1 D_+; E C(1/2) = n/2 −
  (n−1)/4 = n/4 + 1/4. Correct.
- Colour splitting: conditioning on the arrival times of one colour class, the children of
  unseen parents of that colour are Q(t) vertices of the other colour with i.i.d. uniform times,
  so the colour sum is Q − 2Bin(Q,t). Correct. Root term contributes 0 before 1/2 and 1/2 after.
- Per-q bound E[(sign-wrong part of S)] ≤ √q e^{−qδ²}: |S| ≤ |S−ES| on the wrong-sign event,
  Var S = 4qt(1−t) ≤ q, Hoeffding P ≤ e^{−2qδ²}, Cauchy–Schwarz. Correct.
- t ≤ 1/2: u = δ√Q is increasing in δ with jumps only upward, so ∫√Q e^{−δ²Q}dδ ≤ Φ(∞) = √π/2;
  factor ≤ 2. Correct.
- 1/2 ≤ t ≤ 3/4: Φ(u) increases along the path except at parent arrivals; loss per jump ≤ 2x
  (checked both cases: x ≥ 1/2 via Φ(∞) < 1; x < 1/2 via length ≤ ux, integrand ≤ e^{−u²/2},
  u e^{−u²/2} ≤ e^{−1/2}); compensator of Σ w/q over unseen parents is 1/(1−t) when q > 0,
  so E Σ jumps ≤ 2 ln 2; factor ≤ 4; total ≤ 4(0.886 + 1.386) < 10. Correct.
- t ≥ 3/4: Chernoff P(Bin(q,t) ≤ q/2) ≤ (4t(1−t))^{q/2} = a^q (relative entropy D(1/2‖t)
  = −½ ln 4t(1−t)); q a0^{q−2} ≤ Σ_{j<q} a0^{j−1} ≤ 1/(a0(1−a0)) = 8.62 < 9 with a0 = √3/2;
  q a^q ≤ 9a² ≤ 36(1−t); q = 1 gives exactly 1−t. Contribution ≤ 36·(1/4) = 9. Correct.
- Total: 2·(1.78 + 9.55 + 9) + 1/2 + 1/4 ≈ 41.4 < 43. Correct.

## 3. Edge cases and hypotheses

q = 0 (no unseen parents) contributes 0 in every regime; n = 1 (single root) gives C ≤ 1 ≤ 1/4 +
43. Stopping at time 0 (no vertex) is covered. The discrete FI model is a special case (stop
only at arrival times, using only the active set). The bipartition handles arbitrary degrees;
no degree hypothesis is used.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Lasoń, RSA 59 (2021) 267–287, arXiv:2001.07870v2, DOI 10.1002/rsa.21000 | source question Q5.2; Thms 3.1, 3.2 | opened (PDF), §§1, 3, 5 read; DOI checked on Crossref |
| Benevides–Sulkowska, Discrete Math. 345 (2022) 112668, arXiv:2004.00938 | related prior work | opened (PDF), model, Thm 1 setting and §5 read; DOI checked on Crossref |
| Hoeffding inequality; Chernoff bound for the binomial lower tail | black-box estimates | standard statements; hypotheses (independent Bernoulli) hold |

## 5. Prior work

Queries: arXiv API `all:"connected components" AND all:"optimal stopping" AND all:tree` (2 hits:
the source and Benevides–Sulkowska); Semantic Scholar citations of arXiv:2001.07870 (3 entries:
2004.00938, 2412.10490 "Hiring strategies", 2609.29488 on last isolated vertex in cycles — the
last abstract read, unrelated); web searches "Lasoń optimal stopping connected components tree
n/4 additive constant question" and "stopping number of connected components tree n/4 full
information additive constant". No answer to Q5.2 found. Lasoń's method (Janson inequality,
splitting high-degree vertices) differs from the drift/Φ argument here. `NO-EARLIER-MATCH`.

## 6. Reproducibility

No computation in the proof and none bundled; added a Reproducibility line saying so.

## 7. Changes made

- 573f750 [Wave 32.7] Add precise statement and prior-work credit
- (this commit) [Wave 32.7] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None. `catalog.tsv` scope/credit column replacement: "Answers Lasoń's Question 5.2 (RSA 2021,
arXiv:2001.07870): FI optimum ≤ n/4+43 for every tree; Lasoń proves n/4+o(n) (Thm 3.2) and
n/4 < blind optimum < n/4+1 (Thm 3.1); sharp constant not claimed." Rank 61 looks reasonable
(a complete answer to a published question with a short new argument).
