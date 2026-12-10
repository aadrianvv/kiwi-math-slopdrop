# First-attachment series-pair promotion also preserves one unit of slack

4 December 2026. Working lemma in arbitrary rank. It applies to dependent terminal flags whose lower rank deficits are almost tight, not just exactly tight.

Let $`X`$ be an ordinary interval of rank $`r`$ on $`2r`$ points, and suppose $`\omega(X^+)>0`$ for its rank-preserving free extension. Let $`Y`$ be obtained by appending an independent pair $`D=\{a,b\}`$ over the preceding prefix, which has rank gain one over $`X`$, with each member independently contributing rank one over $`X`$. These are the first-attachment conditions of the balanced-pair insertion lemma (old/new interval order other than this addition is irrelevant). Then

```math
\omega(Y^+)=\omega(X^+).
```

Thus a marked transport whose ordinary lower nullity exceeds the rank excess by one can use the same low-series geometric copy, when that extra unit is at the promoted interval.

Since $`X^+`$ has excess one and positive top, every subset of $`X`$ has nonnegative deficit $`2r_X(S)-|S|`$, and there is exactly one minimal nonempty saturated subset $`A\subseteq X`$, allowing $`A=X`$. Here is a justification of the uniqueness. The saturated atoms within $`X`$ are disjoint by supermodularity. If there are multiple, any potential additional smallest saturated set containing the free element would have to be a complement of one old point (it necessarily spans), so it would contain another atom of $`X`$ and not be minimal. Thus all minimal atoms of $`X^+`$ are disjoint, and the balanced-one-excess top formula gives zero, contrary to assumption. If $`A`$ is unique, the minimal saturated sets in $`X^+`$ are $`A`$ and the complements of each point of $`A`$ (the same spanning argument, using that $`X`$ has no coloop by deficit). By [Fink–Shaw–Speyer, Section 12.2](https://arxiv.org/html/2411.19521v2#S12.SS2), their top is $`|A|/2=r_X(A)`$.

The old saturated set $`A`$ persists in $`Y`$. Any subset including one but not both of $`D`$ has strictly positive deficit. Both points alone are independent and also strictly uncrowded. Any saturated set that includes both $`D`$ and a nonempty $`S\subseteq X`$ must have rank gain exactly one over $`S`$, and $`S`$ itself must be saturated in $`X`$, since the size rises by two. Therefore it contains $`A`$ and is not a new minimal atom. There are no overfull subsets of $`Y`$, by the same rank increment check. Thus its unique smallest atom is still $`A`$, and the free-extension formula yields the asserted equality.

Possible next application: three triangles all sharing a mark $`p`$ on no 4-circuit. The simplified $`Q=P/p`$ is triangle-free, has three parallel pairs with independent primal directions (a relation among their directions would create more triangles), and an additional old-positive type with three rank-one components appears. Exterior $`(q,s)=(3,6)`$ has lower nullity three, lower rank excess two, so precisely one free-extension interval has the extra-unit size addressed here. Promoting one pair pays this old hub at the first attached interval, provided the other losses are controlled. In this three-triangle setting there is a new rank-four eight-point upper type, and some old seven-point Fano-dual shores can use only two of the pairs; those payment/avoidance questions remain open.
