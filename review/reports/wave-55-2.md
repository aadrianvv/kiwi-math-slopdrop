---
id: Wave 55.2
rank: 107
path: results/discrete-geometry-and-tilings/wave-55-2-iterated-pyramid-eventual-unimodality/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — iterates Black's one-pyramid path correspondence (thesis 2024, Thm 3.3.1 as quoted by Juhnke–Poullot) and applies binomial smoothing (Baker–Handelman; Handelman 1102.2961) to answer Juhnke–Poullot Problem 3.12
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The factorization z(1+z)^{k−1}Q(z) of monotone and coherent path-length polynomials on iterated pyramids and the (2D+4)² binomial-smoothing bound are correct, answering Problem 3.12 affirmatively for all P and generic c; edits added the source normalization, a precise theorem and credit.
---

## 1. Statement reviewed

For every polytope P and c injective on its vertices, with the source's iteration
Pyr^{k+1}(P) = conv({0} ∪ Pyr^k(P) × {1}) and c_{k+1} = (c_k, 1 − min c_k), the monotone and the
coherent path counts by length on Pyr^k(P) are both unimodal for all k ≥ 1 + (2D+4)², D the
larger degree of the two suffix polynomials of P. Source (fetched, arXiv 2504.20739 v1–v3):
§3 Problem 3.12, "For which P and c, does there exist k such that the number of c_k-monotone (and
coherent) paths on Pyr^k(P) is unimodal? (Conjecturally: for all P and generic c.)" The entry
confirms the conjecture. The "IMRN rnag191" journal citation is correct (Crossref metadata;
OUP text returned 403).

## 2. Correctness

Read in full. Ordinary factorization: apices are a clique below all base vertices, each adjacent
to every base vertex; a monotone path is newest apex → increasing subset of older apices → one
edge into v → monotone suffix v → max, giving z(1+z)^{k−1}Q(z) (bijective). Coherent
factorization: forward direction — after entering the base at a strictly exposed v, the hull to
the right of v is the concave envelope of the points with c ≥ c(v), the same for the full and the
base-only image sets, so the remaining chain is a suffix of a coherent path of P (checked).
Converse — supporting line through v with slope strictly between the two hull slopes at v,
apices placed on/above with decreasing slopes, unselected apices below; realizability because
the k apices are affinely independent of aff(P), and affine vs. linear w differ by a constant
(checked). Smoothing lemma: sign of ΔB(u) (zero extension included), range of u for
j ∈ [m−1, m+D+1] (needs N ≥ 2D+5), |N − 2u| ≤ 2D+3, and the second-difference identity
[B(u+1) − 2B(u) + B(u−1)]/B(u) = ((N−2u)² − N − 2)/((u+1)(N−u+1)) (verified with sympy); strict
decrease of Δa_j across the transition, hence unimodality. Scratch check (not bundled): for 300
random nonnegative Q with D ≤ 6 (coefficients up to 10⁶, internal zeros allowed),
(1+z)^{(2D+4)²}Q(z) was unimodal in every case.

## 3. Edge cases and hypotheses

k ≥ 1 needed (k = 0 is P itself). Q has a constant term (the zero-length suffix at the maximum),
so Q ≠ 0. Genericity of c_k on Pyr^k(P) follows from that of c (apex values 0 < older apices <
base). The coherent count uses distinct suffixes of coherent paths of P, which is what the
construction realizes. The threshold is sufficient, not optimal (Handelman's example shows a
quadratic order is needed in general).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Juhnke–Poullot, arXiv:2504.20739 v1–v3; IMRN 2026 doi 10.1093/imrn/rnag191 | Problem 3.12, normalization | arXiv opened, §3 read; IMRN via Crossref metadata only |
| Black, PhD thesis (UC Davis 2024), Thms 1.4.4, 3.3.1 | one-pyramid correspondence (credit) | eScholarship page and PDF returned 403; thesis existence and topic confirmed by web search; Thm 3.3.1 content as quoted in the source; Thm 1.4.4 not checked |
| Baker–Handelman, Canad. J. Math. 44 (1992) 3–41 | related smoothing (credit) | zbMATH metadata; paper not opened |
| Handelman, arXiv:1102.2961 | related smoothing (credit) | abstract read ((1+x)^m(1+x^k) unimodal iff m ≥ k²−3) |

## 5. Prior work

Queries: as for Wave 55.1 (same source; arXiv API `abs:"monotone paths" AND abs:unimodal`,
`… AND abs:log-concave`, `all:Juhnke AND all:Poullot`, `abs:"monotone path" AND abs:length AND
abs:polytope`), plus web search for Black's thesis and pyramid results; v3 (Aug 2026) still lists
Problem 3.12 as open. No answer found. NEW-EXTENSION: the one-step correspondence is Black's and
eventual binomial smoothing is classical in spirit; new is the iterated factorization with the
coherent realization and the resulting affirmative answer.

## 6. Reproducibility

No computation used or bundled; added a Reproducibility line. Scratch checks above not bundled.

## 7. Changes made

- 6b11ce0 [Wave 55.2] Quote Problem 3.12 with its normalization, state the theorem, add credit and replay sections
- (this commit) [Wave 55.2] Add review report
- Side effect on Wave 55.1: while checking this entry's IMRN citation I found that my Wave 55.1
  edit had wrongly said no journal version existed; corrected in 020abf2.

## 8. Open gaps and coordinator requests

None. `catalog.tsv` scope/credit column replacement: "Credits Black's one-pyramid path
correspondence (thesis 2024, via Juhnke–Poullot) and Baker–Handelman/Handelman binomial
smoothing; answers Juhnke–Poullot Problem 3.12 (arXiv:2504.20739, IMRN 2026) affirmatively:
monotone and coherent path counts on Pyr^k(P) are unimodal for all k ≥ 1 + (2D+4)², every P and
generic c (least k not determined)." Rank 107 looks reasonable, perhaps generous (short argument
once the factorization is written).
