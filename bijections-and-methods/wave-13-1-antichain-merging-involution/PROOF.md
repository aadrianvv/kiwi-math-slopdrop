> **ID:** `Wave 13.1` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Posets, set systems and topology · **Source Year:** 2012
> **Target / Source:** [Mühle, author open problem list, A215582](https://arxiv.org/abs/1206.3922)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Antichain count/theorem is prior (arXiv:1206.3922); retained contribution is the requested bijective/involution method.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED (theorem unchanged; credit and statement made precise) — [report](../../review/reports/wave-13-1.md)

---

# An involutive proof of the two-antichain proper-merging formula

**Published method request.** On [his open-problems page](https://hmuehle.github.io/en/main_en.html) Henri Mühle asks for a bijective proof for A215582 in place of the generating-function argument in [§4, Theorem 4.1 of his 2012 preprint (2014 publication)](https://arxiv.org/abs/1206.3922). His page is undated. The numerical count and the connected-component interpretation are prior. The new proof candidate pairs the signed objects for exactly the published sum and identifies the uncanceled objects bijectively with the mergings. This is a sign-reversing involution, not a purported bijection to a signed set treated as unsigned. A direct positive model is also given below.

**Statement (verification campaign).** Mühle ([arXiv:1206.3922](https://arxiv.org/abs/1206.3922), Discrete Math. 327 (2014) 118–129, §2.2) calls a pair $`(R,S)`$ with $`R\subseteq P\times Q`$, $`S\subseteq Q\times P`$ a merging of posets $`P,Q`$ if the relation they generate together with the two orders is a quasi-order restricting to the given orders, and proper if $`R\cap S^{-1}=\emptyset`$; for posets these are exactly the partial orders on $`P\sqcup Q`$ inducing the given orders. Theorem 4.1 there states that the number of proper mergings of an $`m`$-antichain and an $`n`$-antichain is

```math
A^{\bullet}_{m,n}=\sum_{i+j+k=m}{m\choose i,j,k}(-1)^k\left(2^i+2^j-1\right)^n ,
```

proved with a bivariate exponential generating function $`G(x,y)=\exp(2B_c(x,y)-x-y)`$ (component flipping; the generating function is credited there to C. Krattenthaler). Mühle's open-problems page asks for a bijective proof of the case $`m=n`$ (OEIS A215582); the paper's introduction says no bijection to a known object was found. This file gives, for all $`m,n\ge0`$, a sign-reversing involution on a signed set whose signed count is the right-hand side and whose fixed points are in explicit bijection with the proper mergings. This is a combinatorial proof of the alternating sum in the usual involution sense; it does not identify the mergings with a previously studied family of objects, which is one possible reading of "bijective" on the source page.

Let A and B be disjoint labeled antichains of sizes m,n. A proper merging is a poset on their union inducing their original orders. A strict chain of length three is impossible because its first and last vertices would be in the same part; hence every nonisolated vertex has exclusively incoming or exclusively outgoing arcs. Conversely, any collection of directed cross-edges with this property extends uniquely to a proper merging by adding the reflexive pairs.

## The exact signed formula

Partition A into ordered classes P, N and Z. For each b in B choose the empty set, a nonempty subset of P, or a nonempty subset of N. Interpret the second choice as arcs from that subset to b, and the third as arcs from b to that subset. Give the object sign (-1)^|Z|. For |P|=i, |N|=j, |Z|=k this is the summand

```math
{m\choose i,j,k}(-1)^k(2^i+2^j-1)^n.
```

Put a fixed linear order on A. If any unused vertex of P or any vertex of Z exists, take the least such vertex and switch it between P and Z. All chosen subsets remain valid. The eligible set does not change and the sign flips. The survivors have Z empty with every member of P used. Given a proper merging, put all vertices of A with an outgoing arc into P and put the rest (including isolates) into N. Each b then supplies its unique subset, the empty option being counted just once. This is the inverse on survivors, giving the published sum for every m,n.

## Unsigned objects

Choose a subset P of A. For each b choose either a nonempty subset of P (direct arcs into b), or an arbitrary subset of A\P (direct arcs out of b). Require that the first kind of choices cover P. This is a positive, explicitly invertible encoding; it is also the fixed point model of the involution. Equivalently, partition each side into sources, sinks and isolates; the two rectangular incidence matrices linking opposite roles must have no zero row or column. The sign cancellation removes the coverage condition without introducing a generating function.

## Companion scoped result: first correction in the equal-size case

[OEIS A215582](https://oeis.org/A215582) records the leading limit a(n)/2^{n²} → 2. Let M_n be the number of mergings using edges in both directions. The exact one-orientation contribution is 2·2^{n²}−1. For a chosen direction with exactly one edge, choose its endpoints in n² ways and any nonempty graph on the opposite-oriented remaining (n−1)×(n−1) pairs. The two orientations give
$`2n^2(2^{(n-1)^2}-1)`$ with $`n^2(n-1)^2`$ double counts (both directions singleton).

For the remaining mixed mergings, the two nonempty directional supports are vertex-disjoint. Pick a sign whose support has no more than n vertices. Since each direction uses at least two edges, that support has size $`k\ge3`$. A support with $`i`$ row and $`k-i`$ column vertices allows at most

```math
2^{\,i(k-i)+(n-i)(n-k+i)}
\le 2^{n^2-nk+k^2/2}
```

arc sets. For k=3 the bound is $`O(n^3 2^{n^2-3n})`$ after summing over supports. For $`4\le k\le n/4`$, the loss $`nk-k^2/2`$ is at least $`7nk/8`$; summing using $`\binom{2n}{k}\le(2n)^k`$ is a geometric bound $`O(n^4 2^{n^2-7n/2})`$. For $`n/4<k\le n`$, the loss is at least $`n^2/8`$, and all supports together contribute at most $`2^{2n}2^{n^2-n^2/8}`$ per sign. Thus

```math
a(n)=2\cdot2^{n^2}-1+
2 n^2\,2^{(n-1)^2}+O(n^3 2^{n^2-3n}).
```

This companion refinement is a self-posed asymptotic, not a second published solve. No matching first-correction formula identified in the initial check; priority unverified. (Verification campaign: both displayed expansions were compared with the exact values of the formula for $`n\le40`$; the normalised remainders stay bounded, e.g. the remainder over $`n^3 2^{n^2-3n}`$ tends to $`8`$.)

### All fixed exponential orders

For fixed $`R\ge2`$, let $`g_{ab}`$ count labeled bipartite graphs
on fixed parts of sizes $`a,b`$ with no isolated vertices. The same
support argument gives

```math
a(n)=2\cdot2^{n^2}-1+
2\!\!\sum_{\substack{a,b\ge1\\a+b\le R}}\!
{n\choose a}{n\choose b}g_{ab}\,2^{(n-a)(n-b)}
+O_R(n^{R+1}2^{n^2-(R+1)n}).
```

Indeed, the sum marks a direction of support size at most $`R`$.
For a marked direction with nonempty support the opposite direction
is an arbitrary graph on the remaining labels. For each fixed $`R`$,
false contributions when the opposite direction is empty and double
counts when both supports have size at most $`R`$ are polynomial
in $`n`$, since both directional graphs then use only boundedly many
vertices. This is absorbed by the error. Remaining mixed mergings
admit a smaller support of size $`k`$ between $`R+1`$ and $`n`$.
The $`k=R+1`$ bound is exactly the displayed error order. For
$`R+2\le k\le n/(R+2)`$, $`nk-k^2/2`$ is at least
$`nk(1-1/(2(R+2)))`$, so the geometric sum with $`(2n)^k`$
is $`O_R(n^{R+2}2^{n^2-(R+3/2)n})`$. Larger $`k`$ loses at
least $`n^2/(2(R+2))`$, against at most $`2^{2n}`$ supports.
In particular $`g_{11}=1`$ and $`g_{12}=g_{21}=1`$; the next
explicit contribution after the singleton term is
$`4n\binom n2\,2^{(n-1)(n-2)}`$.

## Prior work and what is new (verification campaign)

The enumeration (Theorem 4.1), the description of a proper merging of two antichains through the connected components of its Hasse diagram, and the generating-function proof are in H. Mühle, *Counting proper mergings of chains and antichains*, [arXiv:1206.3922](https://arxiv.org/abs/1206.3922) (2012), Discrete Math. 327 (2014) 118–129; the generating function is credited there to C. Krattenthaler. The limit $`a(n)/2^{n^2}\to2`$ is V. Kotesovec's (OEIS [A215582](https://oeis.org/A215582), 2012). What this writeup adds: a sign-reversing involution (inclusion–exclusion on unused "source" vertices) proving the alternating sum combinatorially for all $`m,n`$, with the positive sources/sinks/isolates model as fixed points, and a self-posed asymptotic expansion of $`a(n)`$ to every fixed exponential order. A December 2026 search (arXiv, citing works of 1206.3922, OEIS, MathOverflow/MSE, Zenodo) found no earlier combinatorial proof of the formula and no earlier expansion beyond Kotesovec's limit; this is a negative search result.

**Reproducibility.** The proof needs no computation and none is bundled. In the verification campaign a scratch script enumerated all signed objects for $`m,n\le3`$, checked that the map is a sign-reversing involution whose fixed points map injectively onto the proper mergings, and compared the count with brute-force enumeration of mergings and with the formula (all agree; the values for $`m=n`$ are $`1,3,35,1275`$).
