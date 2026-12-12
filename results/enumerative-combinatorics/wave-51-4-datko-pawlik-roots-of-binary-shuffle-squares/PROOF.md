> **ID:** `Wave 51.4` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [Datko–Pawlik (2025), Symmetry 17(2):305 (DOI:10.3390/sym17020305)](https://doi.org/10.3390/sym17020305)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Problem source corrected to Datko–Pawlik (Symmetry 2025, DOI:10.3390/sym17020305); He–Post (arXiv:2512.12077) is credited as density ingredient. Retained scope: unique-root decay and rich-root claims.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-51-4.md)

---

# Almost every binary shuffle square has many roots

**Theorem.** In [Datko–Pawlik, *Roots of Binary Shuffle Squares* (2025), Conjecture 1](https://doi.org/10.3390/sym17020305), the proportion of shuffle squares of length 2n with precisely one root is $`o(n^{-1/15})`$, in particular it tends to zero as conjectured. In fact for each fixed $`0<\delta<1/16`$, a uniformly random binary shuffle square of length 2n has at least $`2^{\lfloor n^\delta\rfloor}`$ distinct roots with probability $`1-o(1)`$.

A root is the common word in a partition of the positions into two increasing identical subwords. Different partitions replaying the same common word are **not** counted as different roots.

*Source statement.* Datko–Pawlik (§3) call a shuffle square *explicit* if it has only one
root, write $`h(n)`$ for the number of binary explicit shuffle squares of length $`2n`$ and
$`i(n)`$ for $`h(n)`$ divided by the number of binary shuffle squares of length $`2n`$, and
state Conjecture 1: $`\lim_{n\to\infty}i(n)=0`$. The theorem gives $`i(n)=o(n^{-1/15})`$.
A *tangram* (their §1) is a word in which every letter occurs an even number of times.

## Ingredients

A binary word of even length is a tangram if and only if its number of ones is even. By [He–Post, arXiv:2512.12077, Theorem 1.2](https://arxiv.org/html/2512.12077v1), a uniformly random binary word of length 2j is a tangram but not a shuffle square with probability $`o(j^{-1/15})`$. Here we have subtracted their square probability from exactly 1/2, the tangram probability.

We use two observations from Datko–Pawlik. First, their eight-bit word $`T=00110011`$ has at least two distinct roots: 0011 from the contiguous halves, and 0101 from the odd and even positions. Second, concatenation multiplies lower bounds on the number of roots: given a fixed split into shuffle-square factors, take a root of each factor and concatenate them. The root lengths are fixed, so the resulting common words are distinct across distinct choices.

## A central witness proves the conjecture with a rate

Work first with independent fair bits. Place $`M=\Theta(n)`$ disjoint ten-bit windows inside the central third of the word, all beginning after an even number of bits. In each window reserve the first two bits as a guard and the last eight as a possible copy of $`T`$. Call a window eligible if the prefix through its guard is a tangram and its final eight bits are $`T`$. Given all bits before the window, the guard makes the prefix-one parity fair; independently the final eight bits are $`T`$ with probability $`2^{-8}`$. Thus the eligibility indicators are independent Bernoulli with parameter $`p=2^{-9}`$: at each step their conditional law given even the full preceding bit history is constant. By Chebyshev, the probability of fewer than $`pM/2`$ eligible windows is $`O(M^{-1})`$.

For every window let its two flanks be the prefix through the guard and the suffix after the final eight bits. They have deterministic even lengths $`\Theta(n)`$. Call a window unusable if either flank is a tangram but not a shuffle square. Each window is unusable with probability $`o(n^{-1/15})`$ by He–Post, uniformly because the half-lengths are bounded below by a constant times n. Therefore, by linearity and Markov, the probability of at least $`pM/2`$ unusable windows is $`o(n^{-1/15})`$; no independence of the flanks across windows is needed.

On the simultaneous good events, there is an eligible usable window. If the whole word is a tangram, then its first flank is a tangram by eligibility and the second flank is one by subtracting the first flank and $`T`$ from the whole parity. Both flanks are shuffle squares by usability. Their roots concatenate with either of the two roots of $`T`$, giving different whole roots. Thus the probability of a tangram having fewer than two roots is $`o(n^{-1/15})`$ under unrestricted fair bits. Conditioning on being a shuffle square costs a factor approaching two. This proves the claimed proportion. It also establishes a uniform bound of the same order for the probability that a fair even-length word is a tangram but has fewer than two roots, including the zero-root case.

## Stretched-exponentially many roots

Fix $`\delta`$ in the theorem and put $`m=\lfloor n^\delta\rfloor`$. For each $`1\le i<m`$, take a window of $`L=\lceil 4\log_2 n\rceil`$ consecutive even cut positions starting at $`2\lfloor in/m\rfloor`$. These windows are disjoint for large n. At successive even positions the prefix-one parity is a two-state chain with independent fair increments, so its values at the different positive even positions are independent fair bits. The probability that some window has no even-one prefix is at most $`m2^{-L}`$.

The endpoints 0 and 2n together with any selected cuts from these windows divide the word into m even-length factors, each of half-length $`\Theta(n/m)`$, uniformly over all choices. For each adjacent pair of cut windows, including the fixed endpoints, there are at most $`L^2`$ candidate factors. By the first part, the probability that at least one of these deterministic factors is a tangram with fewer than two roots is

```math
O(mL^2)\,o((n/m)^{-1/15})=o(1),
```

since $`\delta-(1-\delta)/15<0`$. We do not apply a probability estimate to a substring with adaptively chosen endpoints; the union bound was over deterministic factors before choosing cuts.

On the two good events, if the whole word is a tangram we may choose an even-one prefix in every window. Each difference between these prefixes, including the final endpoint, is a tangram; all factors have at least two roots jointly. Concatenation gives at least $`2^m`$ distinct roots. Conditioning on being a shuffle square again costs only a bounded factor.

## Prior work and what is new

The eight-bit witness and multiplication of root counts are explicitly in Datko–Pawlik, Proposition 3 and surrounding text; their argument constructs exceptional words with many roots. He–Post prove the density of at least one root, not uniqueness or multiplicity: their use of “explicit” refers to finding a partition, not to the Datko–Pawlik single-root definition. The witness inserted between typical long tangram flanks and the simultaneous adaptive-cut estimate give the missing result. Targeted searches by DOI, title, conjecture, “explicit shuffle squares” and “unique root” found no earlier proof in the checked literature and public proof repositories; the result is a short transfer using the deep prior density theorem, not an independent proof of that density theorem. OEIS A384728's question about *maximizing* the number of roots is different and not answered here.

What this writeup adds: the proof of Conjecture 1 with the rate $`o(n^{-1/15})`$ and the
typical lower bound $`2^{\lfloor n^\delta\rfloor}`$, $`\delta<1/16`$, deduced from He–Post's
Theorem 1.2 (He, Post, *Asymptotically half of binary words are shuffle squares*,
arXiv:2512.12077, 2025: $`|S_2(n)|=(\tfrac12-o(n^{-1/15}))2^{2n}`$) and Datko–Pawlik's
witness $`00110011`$ (Table 5) and product bound $`R_W\ge\prod R_{W_i}`$ (proof of their
Proposition 3). Nothing is computed; no replay is needed.
