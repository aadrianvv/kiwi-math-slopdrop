# The sharp order of the minimum expected LCS of two IID permutations

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r200.md)

Proposed proof. This is an internal mathematical review, not peer review or formal verification.

## Statement

Write a permutation of $[n]$ as a word and let $L(\sigma,\tau)$ be the length of a longest common subsequence. Set
$$
 F(n)=\inf_{\mu}\mathbb E_{\sigma,\tau\ \mathrm{IID}\,\sim\mu}L(\sigma,\tau),
$$
where $\mu$ ranges over all probability laws on $S_n$. In particular the draws are independent, not conditioned to be different.

**Theorem.** For all integers $n\ge1$,
$$
 n^{1/3}\le F(n)\le Cn^{1/3}
$$
with an absolute constant $C$. The upper bound comes from an explicitly sampled law $\mu_n$ satisfying
$$
 \max_{\sigma\in\operatorname{supp}\mu_n}
 \mathbb E_{\tau\sim\mu_n} L(\sigma,\tau)\le Cn^{1/3}.
 \tag{1}
$$
The maximum in (1) is only over the support, not over arbitrary input permutations. No optimal constant is claimed.

## Prior work and what is new

[Bukh and Zhou, Conjecture 9](https://arxiv.org/pdf/1307.0088v3#page=4), first posed in [2013](https://arxiv.org/pdf/1307.0088v1#page=4), proposed $F(n)\ge\sqrt n$. The upper bound here disproves that conjecture. **The lower bound is due to [Houdré and Xu, Proposition 8 (2018)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i2p50/pdf/#page=8).** Their [Theorem 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i2p50/pdf/#page=4) had already disproved the stronger suggestion that the uniform law always minimizes the expectation. [Kammoun, Corollary 3 (2020)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p10/pdf/#page=3) gives a square-root lower bound under conjugation invariance, which is not imposed here.

The finite-field coordinates and the estimate for distinct indices come from [Bukh and Zhou, §7, proof of Theorem 6](https://arxiv.org/pdf/1307.0088v3#page=13). Sampling uniformly from their $p$ fixed orders on $p^3$ letters would give a contribution of $p^2$ from equal indices alone. The new step is to randomize both the primary order and a single innermost order reused in every block. This reduces the equal-index contribution to $O(p)$ while preserving their distinct-index bound.

## 1. Sampling the orders

Take an odd prime $p$ and use the alphabet $\mathbb F_p^3$. For $i\in\mathbb F_p$ put
$$
 A_i=i^2x+iy+z,\qquad B_i=2ix+y.
$$
The map $(x,y,z)\mapsto(A_i,B_i,x)$ is a bijection: recover $y$ from $B_i,x$ and then $z$ from $A_i,x,y$.

For each draw choose independently a uniform index $i\in\mathbb F_p$, a uniform order $\pi$ of the $p$ primary values and a uniform order $\xi$ of the $p$ possible values of $x$. Order the letters lexicographically by
$$
 \left(\operatorname{rank}_{\pi}(A_i),\ [B_i],\
           \operatorname{rank}_{\xi}(x)\right),
$$
where $[u]$ denotes the representative of $u$ in $\{0,\ldots,p-1\}$. The same $\xi$ is used in every block of fixed $(A_i,B_i)$ in this draw. All three choices are sampled afresh for the second draw, even if the indices coincide.

## 2. Distinct indices

Fix any two outcomes with indices $i\ne j$. Along a common subsequence both primary ranks are nondecreasing. Their sum increases whenever the pair changes, so at most $2p-1$ pairs of primary values occur. This applies even to different, arbitrarily chosen primary orders in the two draws.

Within one such pair, $A_i=a,A_j=b$,
$$
 (i+j)x+y=\frac{a-b}{i-j},
 \qquad B_i+B_j=\frac{2(a-b)}{i-j}\quad\text{in }\mathbb F_p.
$$
There are at most two integer values of $[B_i]+[B_j]$, since the sum is between $0$ and $2p-2$ and has fixed residue. Each value occurs on at most one letter of the subsequence in this cell: both $[B_i]$ and $[B_j]$ are nondecreasing there, and $B_i$ determines the letter given $A_i,A_j$. Indeed,
$$
 x=\frac{B_i-(a-b)/(i-j)}{i-j},
$$
after which $y,z$ are determined. Thus the length is at most $2(2p-1)<4p$, regardless of either innermost order.

## 3. Equal indices

When the index is the same, the coordinate grids $(A_i,B_i,x)$ agree. For the two pairs of sampled orders $(\pi,\xi)$ and $(\pi',\xi')$ we have the exact identity
$$
 L(\sigma,\tau)=p\,L(\pi,\pi')\,L(\xi,\xi').
 \tag{2}
$$
Indeed the distinct primary values used, in order, form a common subsequence of $\pi,\pi'$. Each used primary block consists of $p$ secondary blocks in the same order in both draws. Each secondary block contributes at most $L(\xi,\xi')$. Conversely choose an optimal primary subsequence and, for every primary value in it, use all $p$ secondary blocks with the same optimal subsequence of $x$-values.

For any fixed order $\eta$ and a uniform order $\eta'$ on $p$ elements, each specified $r$-subset agrees in relative order with probability $1/r!$. Hence for $1\le r\le p$,
$$
 \Pr\{L(\eta,\eta')\ge r\}\le\binom p r/r!\le(e^2p/r^2)^r.
$$
For $r\ge6\sqrt p$ this is at most $4^{-r}$. Summing the tails, using one for the smaller values of $r$, bounds the mean by $7\sqrt p$.

Condition on the entire first draw. With probability $1/p$ the second index agrees with the first. Given this event, $\pi',\xi'$ are still independent uniform orders, so (2) gives conditional mean at most $49p^2$. Including distinct indices, the expectation given the first draw is at most
$$
 (1-1/p)\,4p+(1/p)\,49p^2\le53p.
$$

## 4. Arbitrary sizes

For $n\ge2$ apply Bertrand's postulate to $m=\lceil n^{1/3}\rceil\ge2$, obtaining an odd prime $m<p<2m$. Restrict each order to the same fixed $n$-letter subset of $\mathbb F_p^3$ and relabel by the same bijection with $[n]$. This preserves the IID property. Restricting cannot increase the LCS, and conditioning on the first restricted permutation only averages the preceding bound over its possible first draws. This proves (1) since $p<4n^{1/3}$. Averaging proves the upper bound on $F(n)$. For $n=1$ use the unique permutation.

## 5. The known lower bound

For completeness, the argument of Houdré and Xu uses the three-permutation inequality in their Lemma 7, credited there to Beame and Huynh-Ngoc. Given any three permutations, attach to each letter the triple of lengths of the longest common subsequences ending at it for the three pairs. Two different letters occur in the same relative order in at least two of the three permutations. In that pair, appending the later letter to a subsequence ending at the earlier strictly increases the corresponding length. The triples are distinct, giving
$$
 n\le L_{12}L_{13}L_{23},
$$
where $L_{ij}$ is the LCS length for pair $i,j$. By AM–GM the average of the three lengths is at least $n^{1/3}$. For three IID permutations each pair has the required two-draw law. Taking expectations gives the lower bound. $\square$

## Reproducibility

The argument is analytic and combinatorial. It requires no computation or finite search.
