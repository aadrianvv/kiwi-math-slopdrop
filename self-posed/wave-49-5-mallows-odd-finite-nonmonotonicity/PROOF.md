> **ID:** `Wave 49.5` · **Category:** Self-Posed Follow-Up
> **Field:** Permutations, words and enumeration · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/463675)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-49-5.md)

---

# Finite-size reversal in the Mallows fixed-point curve

**49.05, exact finite-size follow-up to [MathOverflow 463675](https://mathoverflow.net/questions/463675/relationship-between-fixed-points-and-inversions-in-permutations).** The original uniform inversion-layer assertion was already refuted on the thread. He, Müller and Verstraaten’s published infinite-size limits already imply a counterexample to the revised Mallows monotonicity conjecture for sufficiently large odd orders. The contribution here is exact, entirely finite, and every odd size $`n\ge3`$, with signed derivative information and the next coefficient.

Let $`\pi`$ be Mallows on $`S_n`$, with mass proportional to $`q^{\mathrm{inv}(\pi)}`$, and $`F_n(q)=\mathbb E_q\mathrm{fix}(\pi)`$. For $`n\ge2`$,

```math
F_n(1)=1,\qquad F'_n(1)=-(n+1)/6 .
```

As $`q\to\infty`$, the expansions for fixed $`n`$ are

```math
F_n(q)=
\begin{cases}
2q^{-1}-2q^{-2}+O_n(q^{-3}), &n\text{ even},\\
1-2q^{-1}+4q^{-2}+O(q^{-3}), &n=3,\\
1-2q^{-1}+2q^{-2}+O_n(q^{-3}), &n\ge5\text{ odd}.
\end{cases}
```

Every odd $`n\ge3`$ therefore has an interval near $`1`$ on which the fixed-point expectation decreases and a tail on which it increases as the expected inversion number increases. It attains an interior minimum on $`1<q<\infty`$. Already $`n=3`$, $`q=3`$ and $`q=4`$, give $`F_3(3)=9/13<5/7=F_3(4)`$. We do not assert global monotonicity for even sizes.

## At $`q=1`$

Differentiation with respect to $`\log q`$ gives covariance with inversion number. For the expected inversion count conditional on a prescribed fixed point $`i`$, inversions not involving $`i`$ contribute $`(n-1)(n-2)/4`$. Mixed inversions are exactly the arrows $`s\mapsto\pi(s)`$ with $`i`$ strictly between $`s`$ and $`\pi(s)`$. There are $`2(i-1)(n-i)`$ possible arrows of this kind, each of conditional probability $`1/(n-1)`$. Each $`i`$ occurs with probability $`1/n`$ unconditionally, and summing this count over $`i`$ uses $`\sum_i(i-1)(n-i)=\binom n3`$. Consequently

```math
\mathbb{E}_1[\mathrm{fix}\cdot\mathrm{inv}]
= (n-1)(n-2)/4+(n-2)/3.
```

Subtract $`\mathbb E_1\mathrm{inv}=n(n-1)/4`$, since $`\mathbb E_1\mathrm{fix}=1`$.

## At the reversal endpoint

Write $`x=q^{-1}`$, $`w_0(i)=n+1-i`$, and put $`\sigma=w_0\circ\pi`$, so that the weight of $`\sigma`$ is proportional to $`x^{\mathrm{inv}(\sigma)}`$. A fixed point of $`\pi`$ is an index $`i`$ with $`\sigma(i)=w_0(i)`$. Inversions zero, one and two correspond respectively to the identity, one adjacent transposition, and either two disjoint adjacent transpositions or one of the two cycles on a consecutive triple. The description follows by sorting with adjacent swaps: minimum swap count equals inversions; a pair of different adjacent swaps commutes if disjoint and makes a 3-cycle if overlapping.

For even $`n\ge4`$, no fixed point comes from zero inversions. At one inversion the center adjacent transposition gives two, and others give none. With two inversions only the two center indices are close enough to their reversed images (the next pair would move three places). There are $`n-4`$ disjoint partners for the center transposition, each giving two, and four cycles on triples containing that transposition, each giving one. The total weighted fixed-point coefficient is $`2n-4`$ for $`x^2`$. The normalizer has constant term 1 and linear term $`n-1`$, giving quadratic coefficient $`2n-4-2(n-1)=-2`$. At $`n=2`$, the formula follows from $`2x/(1+x)`$.

For odd $`n\ge5`$, the central index $`c`$ is fixed at inversion count zero. Two of the $`n-1`$ transpositions kill this contribution. Among permutations of inversion count two, $`2(n-4)`$ disjoint swap pairs and six 3-cycles move the central index. The off-center contributions at this inversion count come only from the indices $`c-1,c+1`$, each needing displacement two. The two opposite cycles on the centered triple give one each; no other permutations contribute. Thus if $`Z_n(x)=\sum_\sigma x^{\mathrm{inv}(\sigma)}`$ and the numerator of $`F_n`$ is $`A_n(x)`$, then $`A_n-Z_n=-2x+(-2n+4)x^2+O_n(x^3)`$; division gives the quadratic coefficient $`2`$. At $`n=3`$, direct enumeration gives $`(1+2x^2+3x^3)/(1+2x+2x^2+x^3)`$.

Finally, the finite rational functions have analytic Taylor series in $`x`$ near zero, so the odd-order derivative is genuinely positive for all sufficiently large $`q`$, not just an endpoint inequality. The derivative of $`\mathbb E_q\mathrm{inv}`$ with respect to $`\log q`$ equals its variance, strictly positive for $`n\ge2`$, transferring the monotonicity violation to the original choice of horizontal variable. The negative derivative at 1 and the limit 1 at infinity ensure an interior minimum for odd orders.

## Published overlap

[J. He, T. Müller and T. W. Verstraaten, *Cycles in Mallows random permutations*, Random Structures Algorithms 63 (2023) 1054–1099, Theorem 1.6](https://doi.org/10.1002/rsa.21169) ([arXiv:2201.11610](https://arxiv.org/abs/2201.11610)) gives the different infinite-size behavior across parity and first-order large-$`q`$ terms, with $`n\to\infty`$ before $`q\to\infty`$. In particular the odd-order limit rises from $`1/2`$ near $`q=1`$ to $`1`$ as $`q\to\infty`$, implying violation at some pair of finite parameters for all sufficiently large odd sizes. We do not present that existential conclusion as novel. The finite-all-odd assertion, next coefficients, and derivative use no infinite-size limit. The question's separate uniform inverse-mean conjecture (Peter Taylor's formula) was answered by [Pinsky's 2025 preprint](https://arxiv.org/abs/2505.02058) and is not included in this count.

## Prior work and what is new

Known: the question and the revised (Mallows) monotonicity conjecture are on MathOverflow 463675 (2024); the infinite-size odd/even limits $`c_o,c_e`$ with $`c_o\to1/2`$ as $`q\downarrow1`$, $`c_o\to1`$ and $`c_o=1-2/q+o(1/q)`$ as $`q\to\infty`$ are Theorem 1.6 of He–Müller–Verstraaten, which already imply a violation for all large odd $`n`$. The value $`F'_n(1)=-(n+1)/6`$ is the covariance of fixed points and inversions under the uniform measure; it can also be read off Pinsky's exact formula for the expected inversion number given $`k`$ fixed points (arXiv:2505.02058). What this note adds: an elementary finite proof that the conjecture fails for every odd $`n\ge3`$ (a single size such as $`n=3`$ already refutes it as stated), the second-order large-$`q`$ coefficients for every fixed $`n`$, and the existence of an interior minimum. No earlier finite-size statement was found in the review's searches. The review recomputed $`F_n`$ exactly for $`2\le n\le8`$ (all claimed values, derivatives and expansions agree; for odd $`n=3,5,7`$ the derivative has exactly one zero in $`q>1`$, for even $`n\le8`$ none).
