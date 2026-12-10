# Two series pairs can be used simultaneously in the marked rank-seven formula

4 December 2026. Working proof in binary rank seven. This pays types 2, 3 and 5 of the [two-triangle marked classification](speyer-rank-seven-two-triangles-common-mark-localization-2026-12-04.md), and part of type 4. It does not settle the remaining cube and linear-lift terms.

Let the only two triangles of $`P`$ share $`p`$, and put $`Q=P/p`$, $`N=Q^*`$. Write $`D_i=\{a_i,b_i\}`$, $`i=1,2`$, for the two contracted parallel pairs of $`Q`$, hence the two series pairs of $`N`$. Choose generic scores on the core $`G=E(N)-(D_1+D_2)`$; choose fixed, lower scores for $`a_1,a_2`$; then give both $`b_1,b_2`$ scores sufficiently far below all these finite scores. The $`a_i`$ are the higher-score elements of their own pairs.

## Core span and the two independent low bounds

In $`Q`$ the rank on $`D_1+D_2`$ is two. By dual rank,

```math
r_N(G)=r(N)-2,\qquad
r_N(G+a_i+b_i)=r_N(G+a_i)=r(N)-1.
```

Thus in $`K_i=N/a_i`$, the core $`G`$ spans $`b_i`$. When a flag avoids $`D_i`$, the source $`b_i`$ is below the positive-boosted core and remains a loop in the maximizing initial matroid of $`K_i`$, irrespective of shifts on the other series pair. The point $`a_i`$ is forced as the higher-score member of an unseparated series pair. In the first-attached receiver adding $`D_i`$ at one interval, $`a_i`$ again is forced. Copying any source intersection by keeping old parameters works provided that the boost of the receiving interval, added to the low score of $`b_i`$, still leaves it below the core. It then stays a loop in $`K_i`$ and local support and lattice multiplicity are unchanged, exactly as in the [low-series copying proof](speyer-low-series-class-receiver-geometry-2026-12-04.md).

For types 2–4 both pairs are unboosted exterior; both $`a_i`$ are forced, and both $`b_i`$ are loops after forcing them. Thus source parameters are read on the core and bounded independently of either very low score. A fixed pair, say $`D_1`$, can receive all the eligible terms of these types. Types 2 and 3 have a positive unit in their first-attached receiver as already proved. Type 4 has an independent lower flag. If the seven-point shore $`C`$ spans $`p`$ in its **original** lift, the remaining old terminal (the other pair and $`C`$) has signed top $`-\omega(C^*)`$; the new parallel connection of the other triangle and $`C+p`$ has zero rank-four top. The ordinary pair enlargement of a singleton contributes one. This receiver therefore earns $`\omega(C^*)`$, exactly the loss. If $`C`$ does not span $`p`$, this receiver need not gain.

## Type 5: the first attachment cannot require the other very low point's parameter

For type 5 the old exterior contains exactly one complete pair $`D_i`$ and has an independent terminal $`F`$; one or both elements of the other pair $`D_j`$ are in $`F`$. Use $`D_i`$ as receiver. Write the lower flag as singleton prefixes of $`F`$. In the source the independent-terminal graph formula at zero exterior boost says each singleton effective score is the largest score of an exterior point usable in its fundamental exchange, and its boost is that finite score minus its own base score. In dual coordinates the usable exterior points come from the fundamental representation in the minimum-score basis of the exterior in $`Q`$. If both $`a_j,b_j`$ are in $`F`$, these usable sets are identical because their primal columns are parallel. Thus they have equal effective score at a source intersection, and the lower-base-score $`b_j`$ has strictly larger boost, hence precedes $`a_j`$ in the singleton flag.

The first attachment of $`D_i`$ cannot occur at a singleton $`b_j`$. If $`a_j`$ is in $`F`$ then $`b_j`$ must precede it as just shown, so $`a_j`$ has not yet been removed from the primal exterior at the step adding $`b_j`$. If $`a_j`$ lies in the exterior then it has also not been removed. In either case deleting the primal column of $`b_j`$ does not change the ranks of the remaining sets with or without $`D_i`$, since its parallel mate is still there. By the dual rank relation, this step cannot change the gain of $`D_i`$ from two to one. This proves the claimed exclusion.

At the actual first-attachment interval the singleton belongs to the core or is $`a_j`$. Its base score is fixed and its effective score is bounded above by the largest fixed exterior score (lowering either $`b`$-score does not raise that maximum). Therefore its positive boost is bounded independently of both very low scores. This is precisely the bound required for the copy using $`D_i`$, even if the other pair's very low element has a much larger boost at its own earlier interval. All copies can consequently be effected simultaneously by common sufficiently low choices for both $`b_i`$.

The type 5 first-attached pair enlarges one singleton into a rank-two triangle, giving ordinary top one. The old remaining upper terminal is the two connected shores on three and six points, with signed top $`-1`$; the new parallel connection of their lifted 4-circuit and Fano-dual has vanishing rank-four top. Thus the receiver earns one.

## Distinctness and what remains

Type 5 receivers have exactly one nonsingleton lower interval, the three-point interval containing the promoted pair. Thus one cannot also receive from a sender using the other, disjoint pair. Removing the promoted pair reconstructs the source. Types 2 and 3 have exterior sizes five and eight in their receivers; types 4 and 5 have size nine, but the type 4 receiver still has a full parallel pair in its exterior, and the type 5 receiver does not. This makes all the stated payments simultaneous and nonoverlapping.

In type 4 with a **linear** original lift ($`p`$ not in its span), the seven-point shore is triangle-free because the only two original triangles go through $`p`$; hence it is the Fano-dual affine punctured cube. These type 4 losses and the type 1 full-cube losses are the remaining cases. If a double quotient direction modulo the two-pair span exists, making its two points highest kills **all** type 4 exteriors. It suffices now that the chosen doubled pair belong to no type 1 exterior; type 5 no longer restricts the highest pair. For example, if $`p`$ is in no full affine cube, some doubled direction alone suffices, even if $`p`$ belongs to 4-circuits and losses of several other types occur. All highest-score choices used in this corollary can be made among the fixed core scores.
