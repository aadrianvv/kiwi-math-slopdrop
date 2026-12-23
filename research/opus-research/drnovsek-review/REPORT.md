# Referee report: drnovsek/PROOF.md (Drnovšek–Kandić, Question 4.4)

*AI-generated referee report on an AI-generated draft. Not a substitute for human peer review.*
Version of PROOF.md reviewed: sha256 `0db04c59…8a8d0c0c`. Reviewed 22–23 December 2026.

## Verdicts

| Part | Verdict |
|---|---|
| Source reading | **correct**: the theorem answers Question 4.4 as posed |
| Proposition 1 (finite blocks) | **correct** |
| Assembly (Section 3) | **correct**; two wording points below, no mathematical gap |
| Priority | **no earlier answer found**, with the limits listed below |

I looked for an error and found none that affects the theorem.

## 1. Source (arXiv:1707.00882v1, read directly)

- Example 4.3 and Question 4.4 are quoted accurately. The question is introduced by "The following question still remains open."
- "Positive" is positivity on the Banach lattice ℓ², that is, entrywise nonnegative matrices. The paper itself writes A = (a_ij), B = (b_ij) this way.
- What the paper proves about C:
  - C is not a commutator of a positive diagonal and a positive operator, in either order.
  - C is not a commutator of positive operators if one is compact and one is quasinilpotent (the same one or not).
  - C is a commutator of positive operators if compactness is dropped (its Theorem 5.3).
- PROOF.md reports all three correctly. The constructed A has positive diagonal entries and is not diagonal; B has diagonal entries 2 at every x_k. So neither exclusion is contradicted.
- The question allows either factor to be compact and asks only about ℓ². The theorem gives A compact, for every nonincreasing positive null sequence. This covers strict and non-strict readings of "decreasing".
- I read the arXiv version only, not the published Studia Math. text.

## 2. Proposition 1, line by line

- **Blocks of [A, B₀].** Recomputed by hand, and by a free-algebra computation (`free.py`: h, Q, y, y⁻¹ noncommuting, P := h(s − h), T = Q + κP). All four blocks agree identically: 0, y, y⁻¹[P, Q], 0. Order of factors is right: c(s−h) − y⁻¹hy·c with c = y⁻¹[h,T] gives y⁻¹(s[h,T] − [h²,T]).
- **h(s − h) = P.** A power series identity with absolute convergence for ‖P‖ < 2304. Here ‖P‖ ≤ 471.2.
- **h_k > 0.** From s·h_k = δ_{k1} + Σ_{i+j=k} h_i h_j. Checked for k ≤ 900 against the ratio formula.
- **(2.2).** The Leibniz rule with [P, Q] = C₁ is correct, and each term is nonnegative.
- **(2.3).** The entry is X_{mm'} v_{2m'}/v_{2m} with m' ≥ m, so the ratio is ≤ 1. Correct, also for equal weights. This is the only use of monotonicity besides "C₁ has nonincreasing weights".
- **ψ(1 + T) ≥ h(P).** 1 + T ≥ P/φ ≥ 0, powers preserve the order, and the coefficients match (h_k φ^k · φ^{−k}). Convergence: φ‖1 + T‖ ≤ 1728 < 2304. Correct.
- **Triangularity.** [h, T] is strictly upper triangular, so the (L,H) block sits at (2m+1, 2m') with m' > m. Correct.
- **Norms, for all p.** Only the triangle inequality, submultiplicativity, monotonicity on nonnegative matrices and block-diagonal norms are used. All hold in every ℓ^p, 1 ≤ p ≤ ∞.
  - ‖A‖ ≤ 3 + h'(576) = 3 + 1/√6912 < 3.0121.
  - ‖B‖ ≤ 96 + 1 + 6.44 + 48 = 151.44.
- **Closing of the constants.** 152·3.1 = 471.2 < 576 and 576·3.1 = 1785.6 < 2304. Correct.
- **Base and odd sizes.** n = 1 is trivial, n = 2 reduces to n = 1, and odd n ≥ 3 reduces to (n+1)/2 < n. Compression to an initial interval is multiplicative for upper triangular matrices. Correct.

## 3. Assembly, line by line

- **Choice of W_k and t_k.** W_k is nonincreasing (W₂ ≤ w₁ = W₁), so t_{k−1} − t_k = 510W_{k−1} ≥ 510W_k, and ΣW_k < ∞ gives t_k → 0.
- **Resolvents.** The gaps are t_k − ‖A_k‖ ≥ 38W_k and t_{k−1} − ‖A_{G_k}‖ ≥ 36W_k. So m_k, n_k, r_k ≥ 0, with ‖m_k‖ ≤ W_k, ‖n_k‖ ≤ 1 + 1/38 and ‖r_k‖ ≤ 1/36.
- **Blocks of AB − BA.** A is block diagonal over {G_k, {y_k}}, so the (X, Y) block is A_X B_XY − B_XY A_Y. I recomputed all nonzero ones: weights inside I_k and at (l_k, x_k), (x_k, y_k), (y_{k−1}, f_k). The I_k part of the y_k column cancels. The blocks (y_{k−1}, y_k) and G_k–G_{k+1} vanish because B vanishes there.
- **(F4).** The diagonal part, the maps y_k → G_k and the maps G_k → y_{k−1} each map disjoint blocks one-to-one to disjoint blocks. The bound sup of block norms holds for every p, including 1 and ∞. ‖B‖ ≤ 4.1 is correct.
- **Compactness.** The truncations have finite rank, and the tail norm is sup over k > K of max(474W_k + t_k, t_k) → 0. This works for p = 1 and p = ∞ too.
- **Edge cases.** For |I_k| = 1: A_k = B_k = 0, f_k = l_k, m_k = (w_{l_k}/2)e. For k = 1 there is no row, and nothing in C needs one. Equal weights are harmless.

**Suggested wording fixes (not gaps).**
1. *Partition.* W_k = w_{y_{k−1}} is controlled by the length of I_{k−1}, not I_k. Write "choose I_{k−1} long enough that W_k ≤ 2^{−k}".
2. *Matrix identity versus operator identity.* The text only says that entries of AB and BA are finite sums. For p < ∞ this suffices by density of finitely supported vectors. For p = ∞ add: the rows of |A|, |B| are uniformly summable, so by Tonelli the composition of the two matrix operators is given by the matrix product. This is not needed for Question 4.4 (p = 2).

## 4. Independent numerics (`check.py`, written from scratch)

Ball arithmetic (python-flint). Coefficients of h come from the quadratic recurrence. Commands: `check.py 1` (about 75 s), `check.py diag`, `check.py 2` (about 3 min).

**Proposition 1.** Every tested case: no entry certified negative, upper triangular, norms within 3.1 and 152.

| Weights | Largest n | ‖A‖ (ℓ¹, ℓ², ℓ^∞) | ‖B‖ (ℓ¹, ℓ², ℓ^∞) | max error in [A,B] − C |
|---|---|---|---|---|
| 1 | 128 | 2.347, 2.334, 2.343 | 109.26, 109.18, 110.24 | 2e-177 |
| 1/√i | 64 | 2.332, 2.332, 2.337 | 109.17, 109.17, 110.21 | 5e-178 |
| log 3/log(i+3), i ≥ 0 | 128 | 2.335, 2.334, 2.339 | 109.19, 109.18, 110.22 | 2e-175 |
| 1/log log type | 64 | 2.336, 2.332, 2.340 | 109.21, 109.17, 110.23 | 2e-177 |
| long constant stretches (1, 1/7, 1/1000) | 128 | 2.334, 2.334, 2.343 | 109.19, 109.18, 110.24 | 2e-127 |
| 3^{−i} | 33 | 2.332, 2.332, 2.334 | 109.17, 109.17, 110.18 | < 1e-300 |
| 1 then 10^{−40} | 64 | 2.332, 2.332, 2.341 | 109.18, 109.17, 110.23 | < 1e-300 |

The norms are nearly constant in n, as the proposition predicts. ℓ² norms are floating point; the ℓ¹ and ℓ^∞ norms and errors are ball upper bounds. Truncation tails of the series were bounded separately (below 1e-169) and are not included in the balls. Entries whose ball contains 0 are not certified ≥ 0 numerically; the proof covers them.

*One run failed at first.* For weights 3^{−i}, n = 33, at 700 bits, my norm assertion was violated at the last level. This was precision loss: y⁻¹ amplifies rounding error by the reciprocal of products of up to 32 weights. At 1400 and 5000 bits the same input gives the values in the table, and the two agree.

**Assembly.** Commutator error below 1e-300 in all three runs, no negative entry, ‖B‖ ≤ 3.

| Weights | Block lengths | ‖A_{G_k}‖ by block |
|---|---|---|
| 100^{−stage}, constant on stages | 5, 16, 1, 9, 1 | 5.2e2, 5.2, 5.2e-2, 5.2e-4, 5.2e-6 |
| 2^{−j} | 4, 6, 8, 10, 1, 1 | 2.6e2, 8.0, 3.1e-2, 3.0e-5, 8.5e-9, 1.1e-9 |
| 1/j! | 3, 7, 1, 12 | 5.2e2, 4.3, 5.9e-9, 1.4e-12 |

The decay of A, which the draft's own script does not show, is visible here. The draft's `verify.py`, run from a copy, reproduces its stated output.

## 5. Priority

No earlier answer to Question 4.4 was found, for these weights or in general.

- **arXiv API.** Listings since 2017 for R. Drnovšek, M. Kandić, K. Šivic, J. Bračič, N. Gao, A. Schep (titles only), and abstract searches on commutators with positive operators, weighted shifts, Banach lattices, nonnegative matrices, quasinilpotent.
- **Works citing the source paper (OpenAlex: 4).** arXiv:2512.22988, 2501.03733, 2311.05329 and 2410.00416, all text-searched. None treats Question 4.4.
- **arXiv:2410.00416, Problem 17.** Poses the general problem as open, and mentions only a technical sufficient condition on ℓ^p. It also appears as Problem 7 of the earlier 2022 version of that list.
- **Works citing that problem list (OpenAlex: 13).** I read the titles. The Zenodo "Notes on some recently posed questions…" (10.5281/zenodo.24381544) treats Problems 13 and 23 only. Five other August 2026 Zenodo deposits by the same author treat Problems 22, 25, 26, 29, 30.
- **Crossref, zbMATH Open, Zenodo keyword searches; general web search; web search restricted to hexagonmath.org and zenodo.org.** Nothing relevant. The Hexagon search page was not used.

**Not reached, or not excluded.**
- Several late-2026 Zenodo deposits by the author mentioned above are under embargo with no stated subject. Their content cannot be checked.
- One of three zbMATH keyword queries returned no usable answer. MathSciNet and Google Scholar were not consulted.
- The published Studia Math. text was not read.
- A solution under different wording could have been missed.

## 6. Not checked

- The side remark about the earlier note in this repository (end of Section 3 of PROOF.md).
- The 700 bit computations are sanity checks, not part of the proof. No proof assistant was used.
