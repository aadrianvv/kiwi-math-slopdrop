# The sharp transition from three-cubes to four-cubes

Let $`\mathcal A\subseteq 2^{[n]}`$ be nonempty, $`s=|\mathcal A|-1`$, and $`c(\mathcal A)`$ the number of full chains in it. Put $`z=(32/3)^{1/17}`$. Then

```math
      c(\mathcal A)\ \le\ 6^{n/3}z^{s-7n/3}.                         \qquad\text{(1)}
```

Equality holds precisely for towers of three- and four-cubes. Thus if $`n=3a+4b`$ and $`s=7a+15b`$ for nonnegative integers $`a,b`$, the maximum is $`6^a24^b`$. This proves the four-cube case of [Johnson–Leader–Russell, Conjecture 5](https://arxiv.org/abs/1309.4643) and the mixed three/four case of their Conjecture 6. The same maximum holds for linear extensions of a poset with at most $`1+s`$ antichains, by taking its ideal family and attaining the bound with ordinal sums of antichains. See [sources and scope](PRIOR.md) on the negative answer to the unrestricted conjectures.

The [two/three proof](PROOF.md) uses ordinary Euclidean norms at every rank. For (1) we change the metric according to the shape of the rank after compression. Even the six-cycle between two ranks of size three has norm two, slightly exceeding its allowance $`6^{1/3}z^{2/3}`$.

## Shifted ranks

Use [Johnson–Leader–Russell, Lemma 7](https://arxiv.org/pdf/1309.4643#page=4) to make the family left-compressed without decreasing the number of full chains or changing any rank sizes. Indeed an $`ij`$-shift for $`i<j`$ replaces $`j`$ by $`i`$ when possible unless the resulting set is already present. Pair permutations differing by the swap of $`i,j`$. Outside the interval of ranks separating their positions, the two chains coincide. Inside that interval, any supported choice of one permutation ensures support for the one putting $`i`$ first after the shift, and if both were supported both remain so. Repeated changes terminate by decreasing the sum of all elements. We may assume a full chain exists. Discard sets on no full chain, which only decreases the right hand side. This preserves left compression, since swapping a larger element appearing earlier with a smaller one appearing later in a supporting permutation yields another supported permutation.

Encode a set $`\{a_1<\cdots<a_i\}`$ by the partition

```math
         \lambda=(a_i-i,a_{i-1}-(i-1),\ldots,a_1-1)
```

with trailing zeros removed. Left compression means the rank is an order ideal of partitions under diagram containment. A rank of size $`p`$ has both width and height at most $`p-1`$, where width and height are the largest first part and largest number of parts among its partitions. Indeed a row or column of length $`l`$ forces its $`l+1`$ initial segments.

For a rank $`U`$ define a diagonal matrix $`D(U)`$, initially the identity. Use the following entries if width exceeds height. If height exceeds width apply the same rules with width and height exchanged and invert the entries.

* For $`p=3`$, use $`1.028`$ on the empty partition and $`0.98`$ on the other two.
* For $`p\ge4`$ with width $`p-1`$, use the scalar $`1.05`$ for $`p=4`$, $`1.08`$ for $`p=5`$ and $`1.10`$ for $`p\ge6`$.
* For $`p\ge6`$ with width $`p-2`$, use $`1.02`$.

These decimals are exact. Reversing the ground-set order and taking complements transposes the diagrams (the boundary word of each set is reversed with zeros and ones exchanged). In particular the scaling matrices are inverted up to reordering.

## Norm estimates

Write $`M(U,V)`$ for the inclusion matrix between consecutive ranks of sizes $`p,q`$. Use the operator norm of

```math
                D(U) M(U,V) D(V)^{-1}
```

and allot the transition the factor $`w(p,q)=6^{1/3}z^{(p+q)/2-7/3}`$. The diagonal matrices telescope and the product of allowances is (1). We use two estimates.

1. For $`p,q\ge2`$ the norm is strictly below $`w(p,q)`$.
2. Starting at a singleton rank, for two successive transitions of sizes $`1,p,q`$ with $`p,q\ge2`$, the product matrix has norm at most $`w(1,p)w(p,q)`$. Equality requires $`(p,q)=(4,6)`$. This applies also at the other end by reversed complementation and matrix transposition.

For the first estimate, when $`u=p+q\ge20`$ the unscaled squared norm is at most $`u-1`$ by the common-neighbor argument of the two/three proof. Thus the scaled squared norm is at most $`1.1^4(u-1)`$, strictly less than $`6^{2/3}z^{u-14/3}`$ at 20 and thereafter by comparing growth ratios.

For the second, the unscaled product has entries at most two and at most $`\binom p2`$ of them can be two, by taking unions. Thus it suffices to check

```math
          1.1^2\min(4q,q+3\binom p2)<6^{4/3}z^{1+2p+q-28/3}.
```

This works for $`p\ge5`$ or $`q\ge8`$. For $`p\ge5`$ use $`4q`$ at $`p=5`$ and maximize $`q/z^q`$ at seven. For $`p=2,3,4`$ check $`q=8`$ and note that either numerator divided by $`z^q`$ decreases from there. Here $`1.149<z<1.150`$.

## Finite certificate

The [checker](four.py) completes these estimates in exact rational arithmetic. Run it with Python 3.10 or later with assertions enabled. Here is the full enumeration rule.

* Generate all partition ideals through size 17 starting with the empty diagram alone. Append any diagram obtained by adding one box to a member, provided all its immediate predecessors belong to the ideal. This is exhaustive by removing a maximal diagram.
* For the first estimate take all ordered pairs of such ideals with $`p,q\ge2`$ and $`p+q\le19`$. For the second take $`2\le p\le4`$, $`2\le q\le7`$. In the second case the first ideal must consist of the rows of lengths zero to $`p-1`$, because every set one step after a singleton must contain its initial segment. The first transition is an all-ones row.
* Compute incidence by decoding at ranks 20 and 21. Padding the lower rank by one simply increases every element in both sets by one and adjoins 1 to both. Conversely removing such padding preserves inclusion. All partitions have length at most 16 so this computes every possible incidence, also for pairs originally at higher ranks. Ignore pairs with any zero row or column because every set lies on a chain.
* For $`h`$ steps with sum $`u`$ of adjacent size sums, the squared allowance raised to power 51 equals $`6^{34h}(32/3)^{3u-14h}`$. Round the squared allowance down to a multiple $`b`$ of $`10^{-8}`$ by integer comparisons. For a scaled internal matrix $`M`$ check positive definiteness of $`bI-MM^\top`$ or $`bI-M^\top M`$ by positive Schur pivots. For an end pair sum the squares of the scaled product row and compare directly with $`b`$.

The respective numbers of checked pairs are 18,794 and 47. Exactly one end pair meets the rounded bound, at $`(4,6)`$ with squared allowance 24.

## Conclusion

Split at singleton ranks. For segments of length at least four, group the first two and last two steps separately. Use the first estimate on each intervening step. By submultiplicativity equality requires length four and rank sizes $`1,4,6,4,1`$, forcing the whole interval. Length one and two have counts at most one and two, respectively, strictly below $`6^{1/3}z^{-4/3}`$ and $`6^{2/3}z^{-5/3}`$ (length two has cost three). For length three the interior sizes are two or three. If both are three the interval is full. Otherwise the count is at most four when the sizes differ, strictly below $`6/z`$, and at most three when both are two, strictly below $`6/z^2`$.

Thus equality requires the full intervals asserted. This transfers back through compression since singleton ranks and all intermediate rank sizes were unchanged in an equality case, no set could be discarded, and the original family too must have every set on a full chain by strict monotonicity of the bound in $`s`$. Conversely multiplying the full interval counts gives equality. This proves (1).
