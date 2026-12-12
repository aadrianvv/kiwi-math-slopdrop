---
id: Wave 37.2
rank: 194
path: results/enumerative-combinatorics/wave-37-2-lis-multiplicity-upper-exponent/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — Z. He, Zenodo 25026330 (created 2026-12-10 00:47 UTC) proves ≤ 0.8436 by the same insertion-rectangle method, implying the entry's ≤ 1.0674; a weaker strict improvement (saving ≈ 0.06) already follows from Pittel arXiv:2505.05365v2 §2 (Jul 2025)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The bound limsup log E M_n/√n ≤ 4−4log2−0.16 is correct (all constants rechecked), but He's Zenodo note of 10 Dec 2026 proves the stronger 0.8436 by the same method, and Pittel's 2025 maximal-chain estimate already gives a (weaker) strict improvement; credits and statement added.
---

## 1. Statement reviewed

π uniform in S_n, L_n = LIS length, M_n = number of index sets of increasing subsequences of length
L_n. Claim: limsup n^{−1/2} log E M_n ≤ 4 − 4 log 2 − 0.16 ≈ 1.0674. Source MO 510595 (23 Apr 2026,
fetched via StackExchange API; no answers; one comment pointing to OEIS A167999) gives
E M_n ≤ exp((4−4log2+o(1))√n) via Deuschel–Zeitouni and asks for lower bounds, sharper upper
bounds, or limit laws. The entry answers the "sharper upper bound" alternative only, and says so.
Added a Statement paragraph.

## 2. Correctness

Read in full (the whole proof is one estimate). Checked:
- Representation: conditional on k labels being increasing (prob 1/k!), sorted x and y coordinates
  are independent uniform order statistics; q = k+1 spacings each Dirichlet(1,…,1); the q
  insertion rectangles have disjoint interiors; a longest chain leaves them empty; conditional
  void probability (1 − ΣX_iY_i)^{n−k} ✓.
- Gamma Chernoff: P(Γ_q ≥ 1.48q) ≤ exp(−q(0.48 − log 1.48)), 0.48 − log 1.48 = 0.0880 ✓.
- On the complement ΣX_iY_i ≥ ΣE_iF_i/(1.48q)², s = (n−k)/(1.48²q²) ≥ 1/10 for large n since
  1.48²·2.12² = 9.845 < 10 ✓.
- E[1/(1+E/10)] = 10e^{10}E₁(10) ≈ 0.9156 ≤ 0.92 ✓ (bound 1 − x + x² with E E = 1, E E² = 2);
  −log 0.92 = 0.0834 ✓; 0.083·1.999 = 0.1659 > 0.165 ✓; total ≤ 3exp(−0.165√n) ✓.
- First moment C(n,k)/k! ≤ exp(g(k/√n)√n + o(√n)), g(u) = 2u(1 − log u), decreasing for u > 1 ✓.
  Tail k > b√n: ratio (n−k)/(k+1)² ≤ 1/b² < 1, geometric ✓. g(2) − g(2.12) = ∫_2^{2.12} 2 log u du
  ≥ 0.24 log 2 = 0.166 (exact value 0.173) ✓; g(1.999) − g(2) ≈ 0.001386 < 0.0014 ✓; central
  exponent ≤ g(2) − 0.1636 ✓.
- k < a√n: Deuschel–Zeitouni lower tail P(L_n < 1.999√n) ≤ e^{−cn} times M_n ≤ n^{a√n} ✓.
The final constant is max(g(2) − 0.1636, g(2) − 0.173) ≤ g(2) − 0.16 ✓. No error.

## 3. Edge cases and hypotheses

a = 1.999 < 2 is needed for the speed-n lower tail ✓. M_n counts index sets, as in the source ✓.
Uniformity of Stirling over the O(√n) central terms ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 510595 | question, baseline bound | opened (StackExchange API) |
| Deuschel–Zeitouni, arXiv:math/9803035 (CPC 8 (1999) 247–263) | lower tail of L_n at speed n | abstract and metadata; the same theorem is cited for the same purpose by the MO poser and by He |
| Krabbe–Schawe–Hartmann, arXiv:2003.12847 (PRE 101 (2020) 062109) | context (numerics) | metadata and abstract |
| Pittel, arXiv:2505.05365v2 (added) | — (prior weaker improvement) | PDF opened; Thm 1.1 and §2 read |
| He, Zenodo 25026330 (added) | — (stronger parallel bound) | PDF opened and read in full (5 pp.) |
| Left to Solve mo-510595 / PR #210437 (lower bound in Lean) | — (header credit) | Left to Solve page (WebFetch); PR not opened |

## 5. Prior work

arXiv: `abs:"longest increasing subsequences" AND abs:number` (47; nothing on E M_n),
`all:"number of longest increasing subsequences"` (1: Kostka numbers, unrelated). Zenodo:
`"longest increasing subsequences"` (12; He 25026330 relevant; other He notes on LIS unrelated),
`510595` (0), `"longest increasing" multiplicity` (noise).
He 25026330 (created 2026-12-10 00:47:47 UTC, inside the parallel-work window): Proposition 2,
E M_{n,k} ≤ C(n,k)L(t)^{k+1}/(k! Pr(G)) with t = (n−k)/((1+η)²(k+1)²); Theorem 1,
limsup ≤ 4 − 4log2 + 2 log L(1/4) ≈ 0.8436 (we recomputed L(1/4) = 4e⁴E₁(4) ≈ 0.8254, so
C ≈ 0.8436 ✓); also L(1/4) ≤ 7/8. Same representation (insertion rectangles, Dirichlet spacings
via exponentials), sharper bookkeeping (event on the totals factored multiplicatively, Laplace
transform at t → 1/4 instead of the crude t ≥ 1/10 and 1/(1+x) ≤ 1 − x + x²). **He's theorem
implies the entry's theorem outright** (0.8436 < 1.0674). Nothing is only in the entry except its
specific (weaker) constant bookkeeping.
Pittel arXiv:2505.05365v2 (14 Jul 2025; He cites EJC 33(3) P3.49 (2026), not checked): §2 bounds
E[#maximal chains of length ℓ] (all ℓ gaps from 0 empty) by (n)_ℓ ℓ^t/((ℓ!)^t(t−1)!)·O(q(x)^ℓ),
q(x) < 1, via AM–GM; written for t ≥ 2 though the theorem is stated for t > 2. Our numerical
evaluation of Pittel's q(2) at t = 2 gives ≈ 0.970, i.e. a saving ≈ 0.061 on the √n scale: a
strict improvement over 4 − 4 log 2 is a short consequence of Pittel + DZ (pre-December), but the
entry's explicit 0.16 is not. Classification PARALLEL-WORK (He), with the qualitative improvement
already a short consequence of Pittel 2025.

## 6. Reproducibility

No computation; the constants are checked by hand above (and E₁ values with mpmath).
`replay: NONE-NEEDED`.

## 7. Changes made

- 0530880 [Wave 37.2] Credit Pittel's maximal-chain bound and He's stronger Zenodo bound; add statement

## 8. Open gaps and coordinator requests

No gap. Requests:
- Overlap notice: He, Zenodo 10.5281/zenodo.25026330 (created 10 Dec 2026, 00:47 UTC) — stronger
  bound by the same method.
- `catalog.tsv` credit column: "Same method with a stronger constant (limsup <= 4-4log2+2log L(1/4) ~ 0.8436): Z. He, Zenodo 10.5281/zenodo.25026330 (created 10 Dec 2026, 00:47 UTC). A weaker strict improvement follows from B. Pittel, arXiv:2505.05365v2 Sec. 2 (2025) with the Deuschel-Zeitouni lower tail. Lower bound exp(c sqrt n): Lean proof in open-math-agents mo-510595 (PR #210437, 6 Dec 2026), not treated here."
- `catalog.tsv` scope column: "MO510595 upper-bound clause: limsup log E M_n / sqrt n <= 4-4log2-0.16 via insertion-rectangle vacancies (weaker than He's parallel 0.8436). Lower bound and limit law not treated."
- `RANKING.md` blurb: "MO510595: explicit improvement limsup log E M_n / sqrt n <= 4-4log2-0.16 via insertion-rectangle vacancies; a stronger bound by the same method is in a parallel Zenodo note, and a weaker improvement follows from Pittel (2025)."
- Rank 194: the result is dominated by a parallel note and partly anticipated by Pittel; move down.
