> **ID:** `Wave 55.2` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2025
> **Target / Source:** [arXiv:2504.20739](https://arxiv.org/abs/2504.20739)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Black’s factorization/total formula (Juhnke–Poullot v3); retained scope is eventual ordinary and coherent unimodality.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-55-2.md)

---

# 55.02 · Eventual unimodality for iterated pyramids

**Exact source:** Juhnke and Poullot, [Problem 3.12](https://arxiv.org/html/2504.20739v2#S3.SS2), published as [IMRN rnag191](https://doi.org/10.1093/imrn/rnag191). Both the ordinary and coherent questions have an affirmative answer for every polytope and generic direction in the source's normalization. In fact both sequences are unimodal simultaneously for all sufficiently large iteration counts. This does not claim that all initial sequences are unimodal or give the least valid iteration.

**Source question** (Juhnke–Poullot, *Unimodality of the number of paths per length on polytopes*, arXiv:2504.20739 v1–v3, §3, Problem 3.12; IMRN 2026). With $`\mathrm{Pyr}(P)=\mathrm{conv}(\{0\}\cup P\times\{1\})`$, $`\mathrm{Pyr}^0(P)=P`$, $`\mathrm{Pyr}^{k+1}(P)=\mathrm{Pyr}(\mathrm{Pyr}^k(P))`$, $`c_0=c`$ and $`c_{k+1}=(c_k,\,1-\min_{x\in\mathrm{Pyr}^k(P)}\langle x,c_k\rangle)`$: "For which $`P`$ and $`c`$, does there exist $`k`$ such that the number of $`c_k`$-monotone (and coherent) paths on $`\mathrm{Pyr}^k(P)`$ is unimodal? (Conjecturally: for all $`P`$ and generic $`c`$.)" Here paths are counted by length (number of edges), monotone paths run from the $`c_k`$-minimal to the $`c_k`$-maximal vertex, and a monotone path is *coherent* (Billera–Sturmfels) if it is the upper boundary of the image of the polytope under $`x\mapsto(c(x),w(x))`$ for some linear $`w`$.

**Theorem.** For every polytope $`P`$ and every $`c`$ taking distinct values on the vertices of $`P`$, there is $`D`$ (the larger degree of the suffix polynomials $`Q`$ below, at most the number of vertices of $`P`$ minus one) such that for every $`k\ge1+(2D+4)^2`$ both the sequence of numbers of $`c_k`$-monotone paths and that of coherent $`c_k`$-monotone paths on $`\mathrm{Pyr}^k(P)`$, by length, are unimodal. This confirms the source's conjectured answer.

## Factorization for ordinary and coherent paths

Write $`P`$ for the original polytope and $`c`$ for the given functional with distinct values on its vertices. The source embeds a pyramid as the convex hull of the origin and $`P\times\{1\}`$, and adds $`1-\min_P c`$ as the new objective coefficient. Thus the new apex is strictly below the entire previous polytope. Under iteration, the original base vertices keep their order and the $`k`$ apices lie before them, from newest to oldest. The base vertices have objective values shifted by a common amount. All the apices are adjacent to one another and to every base vertex. The original maximum is still the unique maximum.

Let $`Q(z)`$ count suffixes ending at that maximum in $`P`$ by their number of edges. For the ordinary version allow all directed paths starting at any vertex (including the length-zero suffix); for the coherent version take the distinct suffixes of coherent paths on $`P`$. Then for $`k\ge1`$ the corresponding pyramid's length polynomial is

```math
z(1+z)^{k-1}Q(z).
```

For ordinary paths this follows by selecting an arbitrary subset of the $`k-1`$ apices other than the newest, traversing them in objective order, and taking one edge into the selected base suffix. This encoding and its inverse are unique.

For the coherent assertion, use the upper shadow characterization: the strictly exposed upper hull of the vertex images $`(c(v),w(v))`$ traces a coherent path for an auxiliary functional $`w`$. For any coherent pyramid path take a generic exposing $`w`$; after it enters the base, its remaining chain is a suffix of the upper hull of the base images. Indeed each supporting line for the remaining edges still supports the restricted set of points, and the entrance vertex is also strictly exposed after restricting to the base.

Conversely, fix a generic base auxiliary functional realizing the desired coherent suffix, whose first vertex is $`v`$. In the plane choose a line through the image of $`v`$ with slope strictly between the right and left upper hull slopes there. At an endpoint the missing boundary is unbounded, so such a line is still available. All other base vertex images are strictly below this supporting line. Put the rightmost selected apex on this line at its prescribed objective value; the chosen apices include the newest. Put the earlier selected apices at heights such that the intervening edges have strictly decreasing slopes from left to right, each larger than the slope of that line. Put each unselected apex strictly below the resulting chain. The constructed upper hull then consists of exactly the chosen apices and the requested suffix. These ordinates are realizable by an auxiliary affine functional: the original $`P`$ is a face of codimension $`k`$ in the iterated pyramid, and the $`k`$ apices successively raise the affine dimension by one. An affine and a linear auxiliary functional differ only by a global constant on the images, which does not alter the upper hull. The common shift of the base objective values translates its shadow horizontally without changing its upper hull. This proves the claimed factorization for the coherent count.

## Binomial smoothing

For any fixed nonzero polynomial $`Q(z)=\sum_{i=0}^D q_i z^i`$ with $`q_i\ge0`$, the coefficients $`a_j`$ of $`(1+z)^NQ(z)`$ are unimodal once $`N\ge (2D+4)^2`$. Put $`B(u)=\binom Nu`$ with zero extension, and $`m=(N-1)/2`$. The forward difference $`a_{j+1}-a_j`$ is the sum of the forward differences of $`B(j-i)`$ with weights $`q_i`$. It is nonnegative for $`j\le m`$ and nonpositive for $`j\ge m+D`$, by the binomial ratio and zero extension. For integer $`j\in[m-1,m+D+1]`$ and $`0\le i\le D`$, $`u=j-i`$ lies strictly inside $`[0,N]`$, and $`|N-2u|\le 2D+3`$. Direct subtraction gives

```math
\frac{B(u+1)-2B(u)+B(u-1)}{B(u)}
=\frac{(N-2u)^2-N-2}{(u+1)(N-u+1)}<0 .
```

Thus the forward differences strictly decrease across the entire possible transition interval. They cannot change sign from negative to positive, proving unimodality. Set $`N=k-1`$; choosing $`D`$ to be the larger suffix degree gives the simultaneous bound $`k\ge1+(2D+4)^2`$.

## Prior work and what is new

- Juhnke–Poullot pose the question (above). Black's thesis (*Monotone paths on polytopes: combinatorics and optimization*, UC Davis 2024), as quoted by the source (Example 3.10 / before Problem 3.12, citing his Theorem 3.3.1), expresses monotone and coherent path counts on $`\mathrm{Pyr}(P)`$ through partial paths of $`P`$; the one-step factorization $`z\,Q(z)`$ is his, and the iterated form $`z(1+z)^{k-1}Q(z)`$ with the explicit coherent realization is written out here.
- Eventual unimodality of $`(1+z)^NQ(z)`$ for nonnegative $`Q`$ is in the circle of results of Baker–Handelman (Canad. J. Math. 44 (1992) 3–41) and Handelman (arXiv:1102.2961, which shows $`(1+x)^m(1+x^k)`$ is unimodal iff $`m\ge k^2-3`$, so a quadratic threshold in the degree is necessary in general); the self-contained bound $`N\ge(2D+4)^2`$ is proved above.
- **What is new here:** the affirmative answer to Problem 3.12 for all $`P`$ and generic $`c`$, simultaneously for monotone and coherent paths, with an explicit iteration threshold.

## Reproducibility

The proof uses no computation and none is bundled.

## Attribution and scope

Black's [thesis, Theorems 1.4.4 and 3.3.1](https://escholarship.org/uc/item/5jf2371b) gives the one-pyramid correspondence with partial coherent paths, credited here. The factorization makes its effect on lengths explicit through all iterations. The binomial smoothing phenomenon is also a prior topic: compare [Baker–Handelman](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B2FEE6EE34CB916486CD0A29B2F22376/S0008414X00010348a.pdf/div-class-title-positive-polynomials-and-time-dependent-integer-valued-random-variables-div.pdf) and [Handelman's sparse two-term bound](https://arxiv.org/abs/1102.2961). No prior explicit answer to the named polytope problem was found in the initial exact-scope screen. Its novelty is the application and exact answer, not the general idea of smoothing by a binomial.
