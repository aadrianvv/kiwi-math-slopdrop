> **ID:** `Wave 45.6` · **Category:** Self-Posed Follow-Up
> **Field:** Algebra and coding · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/483515)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-biordered-restricted-products.py`](checks/check-biordered-restricted-products.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Exact inverse theorem for restricted increasing ordered products and small exceptions.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Inverse theorem for restricted products in biordered groups

A finite set $`A=\{a_1<\cdots<a_n\}`$ in a biordered group has at least $`k(n-k)+1`$ different products of $`k`$ distinct elements, for $`1\le k\le n`$. This is true even if one only takes products in increasing order. In the increasing-order version, equality for $`n\ge6`$ and $`2\le k\le n-2`$ holds **exactly** for a geometric progression $`\{a,ag,\ldots,ag^{n-1}\}`$ with $`g>1`$ and $`ag=ga`$. The complete small-$`n`$ exceptions are below. For products taken in every order, equality forces pairwise commutativity for every $`2\le k\le n`$.

[MO483515 (2024)](https://mathoverflow.net/questions/483515/) asks about the restricted-sum lower bound in ordered groups and references. The lower-bound chain and the abelian integer inverse are classical (compare [Nathanson, Inverse Theorems for Subset Sums](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1995-83.pdf)). The candidate contribution is the nonabelian **inverse**, especially the increasing-order condition, the two noncommuting five-point exceptions, and the sharp threshold at six. Count as one exact follow-up. Biorder means invariance under multiplication on both sides; no assertion here about one-sided orders.

## Rank saturation

Order the increasing $`k`$-tuples of distinct indices coordinatewise. Its rank is $`r=\sum_{i=1}^{k}(j_i-i)`$, from $`0`$ to $`k(n-k)`$. Increasing one index by a unit while preserving strict increase strictly increases the product, since a biorder is invariant under both the fixed prefix and the fixed suffix. Every tuple occurs on a saturated chain from $`(1,\ldots,k)`$ to $`(n-k+1,\ldots,n)`$: one can grow from the minimum by setting coordinates from right to left, and similarly grow to the maximum. All saturated chains have $`k(n-k)+1`$ products, proving the bound. If equality holds, every such chain takes all product values in increasing order, so the value of a tuple depends only on its rank. Conversely, if products depend only on rank then there are exactly this many values.

For the all-orders version, apply the chain argument with any fixed permutation of the $`k`$ tuple positions. The image of each maximal chain is still strictly increasing and fills the entire product set if equality holds. In particular any two reorderings of each subset have the same product. Taking a tuple containing any two prescribed elements and comparing reorderings swapping those two in adjacent positions gives their commutativity by cancellation. Conversely once $`A`$ is pairwise commuting the two versions coincide.

## Rigidity for increasing products

Write $`g_i=a_i^{-1}a_{i+1}`$ and $`h_i=a_{i+1}a_i^{-1}`$, $`1\le i<n`$. For $`i+2\le j`$, compare rank-equal products with the pair $`(i+1,j)`$ versus $`(i,j+1)`$, and a common filler of $`k-2`$ other indices. If $`M`$ is the increasing product of the filler indices strictly between the two displayed factors, cancellation gives

```math
g_i=M h_j M^{-1}. \qquad (1)
```

Whenever $`j-i\le n-k`$, one can take all the filler outside $`[i,j+1]`$: there are $`n-(j-i+2)\ge k-2`$ such indices. Then $`M=1`$.

If $`k\le n-3`$, apply this at spacings 2 and 3. It gives $`g_i=h_{i+2}=h_{i+3}`$ for $`i\le n-4`$, and $`g_{n-3}=h_{n-1}`$. Thus $`h_3,\ldots,h_{n-1}`$ and $`g_1,\ldots,g_{n-3}`$ are all the same $`g>1`$. For $`n\ge6`$ the two ranges overlap at index 3, so $`a_3g=ga_3`$. Propagating the right-step relation backwards and left-step relation forwards shows every $`a_i`$ commutes with $`g`$ and equals $`a_1g^{i-1}`$.

If $`k=n-2`$, the common filler consists of every index outside $`\{i,i+1,j,j+1\}`$. Equation (1) at spacing 2 gives $`g_i=h_{i+2}`$. At spacing 3 it gives

```math
g_i=a_{i+2}h_{i+3}a_{i+2}^{-1}
=a_{i+2}g_{i+1}a_{i+2}^{-1}=h_{i+1}.
```

It follows that $`g_1,\ldots,g_{n-4}`$ and $`h_2,\ldots,h_{n-2}`$ all equal a common $`g>1`$. At $`n\ge6`$ the ranges overlap at index 2, forcing $`a_2g=ga_2`$. The known steps already make $`a_1,\ldots,a_{n-1}`$ a commuting progression. Finally compare $`i=n-5,j=n-1`$ in (1). Its middle filler $`M=a_{n-3}a_{n-2}`$ commutes with $`g`$, giving $`h_{n-1}=g`$. This includes $`a_n`$. Conversely, a commuting geometric progression has products $`a_1^k g^{\sum(j_i-1)}`$; they are indexed by rank and attain the bound.

## Small sets and boundary values

At $`k=1,n-1,n`$, increasing products attain the bound for all $`A`$, as the tuple poset is one chain. For all-orders products at $`k=n-1,n`$ with $`k\ge2`$, attainment is equivalent to pairwise commutativity. At $`k=1`$ there is no restriction.

The remaining cases for $`n\le5`$ are exactly these increasing-product equality systems:

| $`n,k`$ | Equality condition |
|---|---|
| $`4,2`$ | $`g_1=h_3`$ |
| $`5,2`$ | $`g_1=g_2=h_3=h_4`$ |
| $`5,3`$ | $`g_1=h_2=h_3`$ and $`g_2=h_4`$ |

Indeed the only ranks with more than one tuple in these three interval lattices have two tuples each; applying (1) to these pairs gives exactly the displayed equations. Choose a noncommuting $`a,g`$ with $`g>1`$ in the lexicographically biordered integral Heisenberg group. The five-point equality set for $`k=2`$ can be written $`(a,ag,ag^2,gag^2,g^2ag^2)`$; for $`k=3`$ it can be written $`(ag^{-1},a,ga,g^2a,(a^{-1}ga)g^2a)`$. Both lists are strictly increasing by bi-invariance. For $`n=4`$, one may choose $`a_2=a_1g`$, choose any $`a_3>a_2`$, then take $`a_4=ga_3`$. These illustrate why imposing commutativity at small orders on the increasing-products version is false. If all reorderings are permitted, impose pairwise commutativity on the table; for $`n=5`$ this restores the usual geometric progression, and for $`n=4,k=2`$ the two outer gaps agree.

## Prior comparison

The literature search checked mathematical scope and question ID in papers and indexed public proof repositories. Nathanson treats restricted *sums* of integers, including the classical equality structure. The ordered-group papers on small doubling (e.g. [Freiman, Herzog, Longobardi and Maj, Small doubling in ordered groups](https://doi.org/10.1017/S1446788714000019)) concern unrestricted products, and the older [Ordered sums of group elements](https://www.sciencedirect.com/science/article/pii/0097316578900511) concerns zero-sum-free subsequences of varying lengths. These do not identify the fixed-cardinality equality threshold for products in increasing order. No matching theorem for that scope was located; this is a draft, not a priority certification.
