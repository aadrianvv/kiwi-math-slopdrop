# Drnovšek–Kandić Question 4.4: every compact shift with decreasing weights is a commutator of positive operators, one of them compact

*AI-generated research draft. It has not been peer reviewed.*

## 0. Question, verdict, scope

**Source.** R. Drnovšek, M. Kandić, *Positive operators as commutators of positive operators*, Studia Math. 245 (2019), [arXiv:1707.00882](https://arxiv.org/abs/1707.00882).

> **Example 4.3.** Let {w_i}_{i=1}^∞ be a decreasing sequence of positive real numbers converging to 0 slowly enough that the series Σ_{i=1}^∞ w_i is divergent. Then the matrix C = [0 w_1 0 0 ⋯; 0 0 w_2 0 ⋯; 0 0 0 w_3 ⋯; ⋯] defines a weighted shift on the space l² that is a quasinilpotent compact positive operator.
>
> **Question 4.4.** Is it possible to express the operator C from Example 4.3 as a commutator AB − BA of positive operators A and B with at least one of them compact?

The weights are arbitrary (decreasing, null, non-summable). "Positive" means that the matrix entries are nonnegative. Either factor may be the compact one. The paper shows that no diagonal factor works, and that no quasinilpotent factor works when one factor is compact. It also notes that C is a commutator of positive operators if compactness is dropped (its Theorem 5.3).

**Verdict: SOLVED, answer yes, for every such weight sequence.**

> **Theorem.** Let w_1 ≥ w_2 ≥ ⋯ > 0 with w_i → 0, and let C be the matrix with C_{i,i+1} = w_i and all other entries 0. There are entrywise nonnegative upper triangular matrices A, B, independent of p, such that for every 1 ≤ p ≤ ∞ they define bounded operators on ℓ^p, A is compact on ℓ^p, and C = AB − BA.

Neither summability nor non-summability of Σ w_i is used.

**Not claimed.**
- Null weights that are not nonincreasing are not treated. Monotonicity is used in (2.3).
- The construction makes A compact and leaves B non-compact. Nothing is said about making both compact.
- Problem 17 of [arXiv:2410.00416](https://arxiv.org/abs/2410.00416) asks the same for every positive quasinilpotent compact operator on every Banach lattice. The theorem gives a positive answer for the shifts above only. The general problem stays open here.

**Idea.** Grouping coordinates in pairs turns the problem for weights w into the same problem at half the size, for the weights w_{2m}w_{2m+1}. The norm cost F then satisfies F_new ≤ const·√F_old, so it stays bounded at all sizes (Section 2). Finite blocks are then joined through two extra coordinates per seam, in such a way that A is a direct sum of blocks with norms tending to 0 (Section 3).

## 1. Conventions

‖·‖ is the operator norm on ℓ^p (finite or infinite sections), for any fixed p ∈ [1, ∞]. All constants are independent of p. Four elementary facts are used.

- (F1) If 0 ≤ X ≤ Y entrywise, then ‖X‖ ≤ ‖Y‖. For X ≥ 0, a submatrix of X has norm at most ‖X‖.
- (F2) If X ≥ 0 and t > ‖X‖, then (t − X)^{-1} = Σ_k X^k/t^{k+1} ≥ 0, with norm at most 1/(t − ‖X‖).
- (F3) For upper triangular matrices, compression to an initial interval of indices is multiplicative.
- (F4) A block diagonal operator has norm sup of the block norms. The same bound holds for an operator that maps a family of disjoint coordinate blocks to a family of disjoint coordinate blocks, one to one.

For a finite list v = (v_0, …, v_{n−2}), C_v denotes the n×n matrix with superdiagonal v and other entries 0. For n = 1, C_v = 0.

**The series h.** Fix φ = 576 and s = 96 = 4√φ. Put

h(t) = (s − √(s² − 4t))/2 = Σ_{k≥1} h_k t^k.

Here h_k > 0 (Catalan numbers divided by powers of s), and the series converges for |t| ≤ s²/4 = 2304. It satisfies h(t)(s − h(t)) = t and h'(t) = (s² − 4t)^{-1/2}. We use the values

h(576) = 48 − 24√3 < 6.44, h(2304) = 48, h'(576) = 1/√6912 < 0.0121.

## 2. Finite blocks with bounded norms

**Proposition 1.** For every n ≥ 1 and all weights 1 ≥ v_0 ≥ v_1 ≥ ⋯ ≥ v_{n−2} > 0 there are nonnegative upper triangular n×n matrices A, B with AB − BA = C_v, ‖A‖ ≤ 3.1 and ‖B‖ ≤ 152.

*Proof.* Induction on n. For n = 1 take A = B = 0. If n ≥ 3 is odd, append one more weight equal to v_{n−2}, solve for size n+1 (which reduces below to size (n+1)/2 < n), and compress to the first n coordinates, using (F1) and (F3). So let the size be 2n with n ≥ 1, with weights v_0, …, v_{2n−2}, and assume the proposition for size n.

**Input from size n.** The products v_{2m}v_{2m+1} (0 ≤ m ≤ n−2) are positive, nonincreasing and at most 1. Let C_1 be the n×n matrix with (C_1)_{m,m+1} = v_{2m}v_{2m+1}. By induction there are A_1, B_1 with [A_1, B_1] = C_1. Put P = 152·A_1 and Q = B_1/152. Then P, Q ≥ 0 are upper triangular and

[P, Q] = C_1, ‖P‖ ≤ 152·3.1 = 471.2 < φ, ‖Q‖ ≤ 1. (2.1)

**Definitions.** Let y = diag(v_0, v_2, …, v_{2n−2}) and

h = h(P) = Σ_k h_k P^k ≥ 0, T = Q + P/φ ≥ 0.

The series converges because ‖P‖ ≤ φ < 2304. Since h commutes with P, [h, T] = [h, Q]. Order the 2n coordinates as H_0, L_0, H_1, L_1, …, H_{n−1}, L_{n−1}, so that H_m is index 2m and L_m is index 2m+1. In the block decomposition (H, L) set

A = [ 1 + T, 0 ; y^{-1}[h, T], y^{-1}Ty ], B_0 = [ s − h, y ; 0, y^{-1}hy ],

B = B_0 + ψ(A), ψ(t) = h(φt) = Σ_k h_k φ^k t^k.

**Commutator identity.** ψ(A) commutes with A, so [A, B] = [A, B_0]. The four blocks of [A, B_0] are:

- (H,H): [1 + T, s − h] − y·y^{-1}[h, T] = [h, T] − [h, T] = 0.
- (H,L): (1 + T)y − y·y^{-1}Ty = y.
- (L,H): y^{-1}[h, T](s − h) − y^{-1}h[h, T] = y^{-1}(s[h, T] − [h², T]) = y^{-1}[h(s − h), T] = y^{-1}[P, T] = y^{-1}[P, Q] = y^{-1}C_1.
- (L,L): y^{-1}[h, T]y + [y^{-1}Ty, y^{-1}hy] = y^{-1}([h, T] + [T, h])y = 0.

The (H,L) block is the entry v_{2m} at (H_m, L_m) = (2m, 2m+1). The (L,H) block is the entry v_{2m}^{-1}v_{2m}v_{2m+1} = v_{2m+1} at (L_m, H_{m+1}) = (2m+1, 2m+2). Hence [A, B] = C_v.

**Nonnegativity of A.** From [P, Q] = C_1,

[h, T] = [h(P), Q] = Σ_k h_k Σ_{i+j=k−1} P^i C_1 P^j ≥ 0. (2.2)

So all blocks of A are nonnegative.

**Nonnegativity of B.** A is block lower triangular, so ψ(A) has (H,H) block ψ(1 + T) and (H,L) block 0. Since 1 + T ≥ P/φ ≥ 0 entrywise,

ψ(1 + T) = Σ_k h_k φ^k (1 + T)^k ≥ Σ_k h_k P^k = h.

So the (H,H) block of B is at least s·1 ≥ 0. The (H,L) block of B is y ≥ 0, the (L,H) block is that of ψ(A) ≥ 0, and the (L,L) block is a sum of nonnegative matrices.

**Triangularity.** P, Q, T and h are upper triangular, and so are the (H,H) and (L,L) blocks in the interleaved order. [h, T] is strictly upper triangular, being a commutator of upper triangular matrices. So the (L,H) block has entries only at (2m+1, 2m') with m' > m. The (H,L) block of B_0 is diagonal, at (2m, 2m+1). Hence A, B_0, ψ(A) and B are upper triangular.

**Norm of A.** For upper triangular X ≥ 0 the entries of y^{-1}Xy are X_{mm'}·v_{2m'}/v_{2m} with m' ≥ m, and v is nonincreasing, so

0 ≤ y^{-1}Xy ≤ X. (2.3)

Hence ‖1 + T‖ ≤ 1 + 1 + 1 = 3 and ‖y^{-1}Ty‖ ≤ 2. Write C_1 = yG with G ≥ 0, G_{m,m+1} = v_{2m+1}, ‖G‖ ≤ 1. Then (2.2) and (2.3) applied to P^i give

y^{-1}[h, T] = Σ_k h_k Σ_{i+j=k−1} (y^{-1}P^i y) G P^j ≤ Σ_k h_k Σ_{i+j=k−1} P^i G P^j,

whose norm is at most Σ_k k h_k φ^{k−1} = h'(φ) < 0.0121. Therefore ‖A‖ ≤ 3 + 0.0121 < 3.1.

**Norm of B.** φ‖A‖ ≤ 1785.6 < 2304, so ψ(A) converges and ‖ψ(A)‖ ≤ h(φ‖A‖) ≤ h(2304) = 48. Dropping the term −h ≤ 0 and using (2.3) for y^{-1}hy ≤ h, entrywise

0 ≤ B ≤ [ s, y ; 0, h ] + ψ(A).

So ‖B‖ ≤ 96 + 1 + 6.44 + 48 = 151.44 < 152. ∎

**Corollary 2.** Let 0 < v_{n−2} ≤ ⋯ ≤ v_0 ≤ W. There are nonnegative upper triangular n×n matrices A, B with AB − BA = C_v, ‖A‖ ≤ 472W and ‖B‖ ≤ 1. *(Apply Proposition 1 to v/W, multiply A by 152W and divide B by 152. 152·3.1 = 471.2.)*

## 3. Joining the blocks; proof of the Theorem

**Partition.** Split ℕ into consecutive pieces I_1, x_1, y_1, I_2, x_2, y_2, …, where each I_k is a finite interval of length at least 1 and x_k, y_k are single indices. For an index j, w_j is the weight at (j, j+1). Put W_1 = w_1 and W_k = w_{y_{k−1}} for k ≥ 2. By monotonicity every weight w_j with j ∈ I_k ∪ {x_k, y_k} is at most W_k, and so is w_{y_{k−1}}. As w_j → 0, the I_k can be chosen long enough, one after the other, that W_k ≤ 2^{−k} for k ≥ 2. Then Σ W_k < ∞. Put

t_k = 510·Σ_{j≥k} W_j, so t_k → 0, t_k ≥ 510W_k, t_{k−1} − t_k = 510W_{k−1} ≥ 510W_k.

**Blocks.** Let (A_k, B_k) be given by Corollary 2 for the weights inside I_k (those w_j with j, j+1 ∈ I_k), with W = W_k. So ‖A_k‖ ≤ 472W_k and ‖B_k‖ ≤ 1. Let f_k and l_k be the first and last elements of I_k. Let G_k = I_k ∪ {x_k}, and define

m_k = w_{l_k}(2 − B_k)^{-1}e_{l_k} ≥ 0 (a column on I_k), α_k = t_k + W_k,

A_{G_k} = [ A_k, m_k ; 0, α_k ], B_{G_k} = [ B_k, 0 ; 0, 2 ].

By (F2), ‖m_k‖ ≤ w_{l_k}/(2 − 1) ≤ W_k. Define the column n_k on G_k by

n_k(x_k) = w_{x_k}/W_k ≤ 1, n_k|_{I_k} = n_k(x_k)·(t_k − A_k)^{-1}m_k.

Since t_k − ‖A_k‖ ≥ 38W_k > 0, n_k ≥ 0 and ‖n_k|_{I_k}‖ ≤ W_k/(38W_k) < 0.1. For k ≥ 2 define the row on G_k

r_k = w_{y_{k−1}}·e_{f_k}^T (t_{k−1} − A_{G_k})^{-1}.

Here ‖A_{G_k}‖ ≤ 472W_k + W_k + α_k = 474W_k + t_k, and t_{k−1} ≥ t_k + 510W_k. So t_{k−1} − ‖A_{G_k}‖ ≥ 36W_k > 0. By (F2), r_k ≥ 0, and as a functional ‖r_k‖ ≤ w_{y_{k−1}}/(36W_k) < 1.

**The operators.** All entries not listed are 0.

- A is block diagonal, with diagonal blocks A_{G_k} on G_k and the scalar t_k at y_k.
- B has the diagonal blocks B_{G_k} on G_k, the value 0 at (y_k, y_k), the columns n_k at positions G_k × {y_k}, and the rows r_k at positions {y_{k−1}} × G_k (k ≥ 2).

Both are nonnegative and upper triangular.

**Boundedness and compactness.** The blocks of A have norms at most 474W_k + t_k and t_k, which tend to 0. So A is a norm limit of finite rank operators, hence compact, on every ℓ^p with 1 ≤ p ≤ ∞. By (F4), the three parts of B have norms at most 2, sup‖n_k‖ ≤ 1.1 and sup‖r_k‖ ≤ 1. So ‖B‖ ≤ 4.1.

**Commutator.** A and B are upper triangular, so every entry of AB and BA is a finite sum. Because A is block diagonal for the partition into the sets G_k and {y_k}, the (X, Y) block of [A, B] is A_X B_{XY} − B_{XY}A_Y. It vanishes whenever B_{XY} = 0. The remaining blocks are as follows.

1. (G_k, G_k): [A_{G_k}, B_{G_k}]. On I_k × I_k it is [A_k, B_k], the shift with the weights inside I_k. The column at x_k restricted to I_k is 2m_k − B_k m_k = w_{l_k}e_{l_k}, the weight at (l_k, x_k). The row at x_k is 0.
2. (G_k, y_k): (A_{G_k} − t_k)n_k. Its x_k entry is (α_k − t_k)n_k(x_k) = W_k·w_{x_k}/W_k = w_{x_k}. Its I_k part is (A_k − t_k)n_k|_{I_k} + n_k(x_k)m_k = 0. This is the weight at (x_k, y_k).
3. (y_{k−1}, G_k): r_k(t_{k−1} − A_{G_k}) = w_{y_{k−1}}e_{f_k}^T, the weight at (y_{k−1}, f_k).
4. (y_k, y_k): 0.

These are exactly the entries of C, so AB − BA = C. ∎

**Remark (why earlier obstructions do not apply).** The diagonal of A repeatedly rises and falls while tending to 0, and neither factor is diagonal or quasinilpotent. This agrees with the two negative statements in Example 4.3. The earlier note in this repository (`research/major-open-problems-2026-12-16/analysis/drnovsek-kandic-positive-compact-commutator-donoghue-shifts.md`) reached only ℓ² weights because its B is block diagonal with 2×2 blocks. Here B has entries at all distances. That note's claim that both factors must be upper triangular (also argued in the source paper) is consistent with the construction but is not used in the proof.

## 4. Steps most worth a referee's attention

1. The (L,H) block of the identity in Section 2. It needs h(s − h) = P, [P, T] = [P, Q], and the order of the noncommuting factors.
2. B ≥ 0. The negative part −h of B_0 is absorbed by ψ(A), which costs nothing in the commutator. This needs 1 + T ≥ P/φ entrywise and ψ having the same coefficients as h.
3. The induction constants close: 152·3.1 = 471.2 ≤ φ = 576, and φ·3.1 = 1785.6 ≤ s²/4 = 2304.
4. In Section 3, the strict inequalities t_{k−1} > ‖A_{G_k}‖ and t_k > ‖A_k‖, and the absence of cross terms between G_k and G_{k+1}. There are none because A has no entries linking y_k to any other index.

## 5. Checks made

`verify.py` (needs python-flint; run `python verify.py`, about 2 seconds):

- Part 1: the block identity of Section 2 in exact rational arithmetic for random h, y, κ (κ in place of 1/φ), at half-sizes n = 1, 2, 3, 5, 7, four seeds each. It includes the invariance under adding a multiple of A³ to B.
- Part 2: the full recursion in 400-bit ball arithmetic for w = 1, 1/√i, 1/log(i+2), at sizes 2, 5, 16, 33, 64. The commutator error is below 10^{-116}, there is no negative entry, and the ℓ^1 and ℓ^∞ norms satisfy ‖A‖ ≤ 2.35 and ‖B‖ ≤ 110.3. These are essentially constant from size 33 to 64.
- Part 3: the assembly of Section 3 with 4 blocks (80 coordinates) for 1/log(i+2) and 3 blocks (47 coordinates) for 1/√i. The commutator error is below 10^{-115}, there is no negative entry, and ‖B‖ ≤ 2.9. These truncations are too short for the smallness of A to be visible: its norm there is about 10³. They test the identity and the signs only.

Expected final lines: `part 1: exact block identity OK`, `part 2: recursion OK`, `part 3: assembly OK`. These are sanity checks. The proof does not depend on them.

## 6. Literature search (22 December 2026)

- No earlier answer to Question 4.4 was found.
- Searched: general web search; arXiv ("positive commutators" in math.FA); OpenAlex, including the 4 listed works citing the source paper; Crossref; zbMATH Open; Zenodo; and a web search restricted to hexagonmath.org and zenodo.org. The Hexagon `/search` page was not used.
- Citing papers checked by text search for shifts and for this question, not read in full: *Positive commutators of positive square-zero operators* ([arXiv:2512.22988](https://arxiv.org/abs/2512.22988)), *Positive self-commutators of positive operators* ([arXiv:2501.03733](https://arxiv.org/abs/2501.03733)), *Commutators greater than a perturbation of the identity* ([arXiv:2311.05329](https://arxiv.org/abs/2311.05329)). None treats the question.
- The problem list [arXiv:2410.00416](https://arxiv.org/abs/2410.00416) still poses the general version as Problem 17.
- These were keyword searches, so an unindexed or differently worded solution could have been missed.

---

## Remarks added after the review

An independent AI referee looked for an error and found **no mathematical gap** ([report](../drnovsek-review/REPORT.md)):
the source is read correctly and the theorem answers Question 4.4 as posed; Proposition 1 is correct; the assembly of
Section 3 is correct, with two wording fixes. The coordinating session had also verified every line by hand. This is
not human peer review.

1. **Wording fix (Section 3, partition).** W_k = w_{y_{k−1}} is controlled by the length of I_{k−1}, not of I_k. Read:
   "choose I_{k−1} long enough that W_k ≤ 2^{−k}".
2. **Wording fix (p = ∞).** Finitely supported vectors are not dense in ℓ^∞, so one sentence is needed to say that the
   matrix product is the operator composition there: the rows of A and B are uniformly absolutely summable, so by
   Tonelli's theorem (AB)x = A(Bx) entrywise for every bounded x. This does not affect p = 2, the case of the question.
3. **Source.** arXiv:1707.00882v1 was read directly. "Positive" means entrywise nonnegative matrices on ℓ². The paper
   excludes a diagonal factor, and a quasinilpotent factor when one factor is compact; its Theorem 5.3 gives C as a
   commutator of positive operators without compactness. The construction contradicts none of this.
4. **Referee's numerics (own code, ball arithmetic).** Proposition 1 for seven weight types (constant, 1/√i, 1/log,
   1/log log, long constant stretches, 3^{−i}, a drop to 10^{−40}), sizes up to 128: ‖A‖ ≤ 2.35 and ‖B‖ ≤ 110.3 in
   ℓ¹, ℓ², ℓ^∞; commutator error at most 2·10⁻¹²⁷; no entry certified negative. One run at 700 bits failed a norm
   assertion through precision loss and passed at 1400 and 5000 bits. Assembly with 4 to 6 blocks: error below
   10⁻³⁰⁰, ‖B‖ ≤ 3, and with weights 100^{−stage} the block norms of A are 5.2·10², 5.2, 5.2·10⁻², 5.2·10⁻⁴,
   5.2·10⁻⁶, so the decay is visible.
5. **Priority.** No earlier answer found (arXiv, OpenAlex, Crossref, zbMATH Open, Zenodo, web). None of the four works
   citing the source treats the question; arXiv:2410.00416 still poses the general version as open. Not excluded:
   several late-2026 Zenodo deposits under embargo by an author who has worked on that problem list. Not consulted:
   MathSciNet, Google Scholar, the published Studia Math. text.
