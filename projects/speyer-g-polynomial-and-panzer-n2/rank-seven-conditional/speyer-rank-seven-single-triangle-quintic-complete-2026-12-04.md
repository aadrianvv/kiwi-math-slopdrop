# The quintic for binary rank seven with a unique triangle

4 December 2026. Working proof with no ground-set bound. This closes the **unique-triangle** case of the quintic, not unrestricted binary rank seven and not the full Speyer conjecture.

**Theorem.** Let $`P`$ be 3-connected, binary and rank seven, with exactly one triangle. There is a point $`p`$ of that triangle for which

```math
g_5(P)\ \ge\ g_5(P-p)+g_5(P/p).
```

Using the existing triangle-free rank-seven and rank-six quintic proof drafts for the two minors, $`g_5(P)\ge0`$. The marked inequality is proved here without any recursive sign assumption about those minors.

## Quotient lines and choice of mark

Represent $`P`$ in $`V=\mathbf F_2^7`$. Write $`T`$ for the triangle and $`U`$ for its two-dimensional span. Each point outside $`T`$ projects to a nonzero vector, and distinct outside points project to distinct vectors in $`V/U`$ (equal projections would give a second triangle with one point of $`T`$). If three projected points are a line, their three actual lifts $`a,b,c`$ have sum $`q\in T`$, since a zero sum would be a second triangle. Call $`q`$ the defect of that projected line.

An affine cube through $`p\in T`$ gives projected lines of defect $`p`$, since its other vertices are $`p+\ell(v)`$ over the nonzero vectors of a three-dimensional projected space, with $`\ell`$ linear. A parallel-hub bad exterior at $`p`$ also gives such a line: the other three points of its 4-circuit through $`p`$ project to a line and sum to $`p`$. These are the only two kinds of negative marked summands by the [single-triangle loss classification](speyer-rank-seven-single-triangle-quintic-marked-reduction-2026-12-04.md).

If at most one defect occurs anywhere, select $`p\in T`$ not occurring as a defect. Neither kind of bad exterior exists. Otherwise at least two defects occur. The [three-cube obstruction](speyer-rank-seven-single-triangle-three-cube-obstruction-2026-12-04.md) gives a mark $`p\in T`$ in no full affine cube. At this mark only parallel hubs can cause losses. Choose any projected line of defect $`q\ne p`$, with actual lifts $`a,b,c`$, and make them the highest, second-highest and third-highest scores, in that order, in the deletion geometry $`N=P^*-p`$.

## The three highest points eliminate every hub

Put $`Q=P/p`$. In the deletion geometry, a hub exterior $`S_0`$ is the union of three rank-additive components of $`Q|S_0`$: the parallel pair $`D=T-p`$, a triangle $`B`$, and a six-point rank-three $`K_4`$, $`C`$. In particular $`\mathrm{span}_Q(B+C)`$ is disjoint from the nonzero direction of $`\mathrm{span}_Q(D)=U/\langle p\rangle`$.

The terminal $`F=E(N)-S_0`$ is independent. By the [aggregate singleton-threshold formula](speyer-independent-terminal-aggregate-receiver-geometry-2026-12-04.md) at zero shore boost, a point $`e\in F`$ can be positively boosted only if some exchange into the fixed exterior basis involves a score higher than its own. By duality, the exterior points that participate in such exchanges are in the *minimum-score* basis $`I`$ of $`Q|S_0`$ (the complement of the dual maximum-score exterior basis). This threshold statement works for three components as well: at zero boost it uses only the single fixed exterior basis and the fundamental circuits, not two-component receiver geometry.

1. If $`a\notin S_0`$, the highest score is in $`F`$, so no sender is live. If $`a\in S_0`$ and $`b\notin S_0`$, the coloop-free $`Q|S_0`$ has a basis avoiding $`a`$; the greedy minimum basis omits the highest point $`a`$. Hence $`b`$ has no possible higher exchange and again no sender is live.
2. Suppose $`a,b\in S_0`$. Neither is in $`D`$ because they are outside $`T`$. They cannot both be in $`B`$: the third point of that projected triangle would have the same image in $`V/U`$ as $`c`$, hence would equal $`c`$, by injectivity. But $`a+b+c=q\ne p`$, so they do not form a triangle in $`Q`$. If $`a,b`$ lie in different components they can both be removed without rank loss (each component is cyclic). If both are in $`C`$, they can likewise both be removed because a $`K_4`$ has no cocircuit of size at most two. Thus $`Q|S_0-\{a,b\}`$ spans $`Q|S_0`$, and its minimum-score greedy basis $`I`$ omits both highest points.
3. The point $`c`$ is outside $`S_0`$. Otherwise $`a,b,c`$ would all lie in $`B+C`$, yet their sum in $`Q`$ is the nonzero direction of $`D`$, contrary to rank additivity. Consequently $`c\in F`$, and by step 2 all points of $`I`$ have score below $`c`$. It has no positive boost, so the sender is not live.

Every hub loss vanishes, and all other contributions are nonnegative by the loss classification. This proves the marked inequality. No choice or reuse of receiver is needed. Small $`n`$ (at most twelve) is covered by the same rank bound and connected top-monotonicity observations in the loss classification.

## What this does and does not generalize

The three-highest argument works for any independent-terminal loss with a common rank-one primal shore after quotienting by the mark, provided the other shores are coloop-free, a designated exchange pair outside that shore is not a two-point cocircuit, and its three-point line sums to the common-shore direction. The unique triangle supplies both the disjoint projection and a way to choose the defect. Matroids with multiple triangles need not have either property, so this is not a proof for them.

The companion search built a 24-point 3-connected one-triangle witness with hub losses available at *all three* marks (13, 9 and 5 hub exteriors). This rules out simply finding a mark with no bad restriction. The three-highest proof eliminates them without requiring their absence.

## Simple matroids with fewer connectivity assumptions

Together with the triangle-free theorem, this covers $`g_5`$ for every simple rank-seven binary matroid with at most one triangle, using the existing lower-rank drafts. If $`P`$ is disconnected and has a coloop the polynomial is zero; otherwise a simple component has rank at least two, so all component ranks are at most five and the direct-sum product applies. For a connected but not 3-connected $`P`$, a nontrivial 2-sum has factors of ranks at least two (the rank of each side of a genuine 2-separation in the simple matroid), summing to eight. If both ranks are at most five, use the lower-rank all-coefficient drafts and the 2-sum product divided by $`t`$. If the ranks are two and six, a rank-two binary factor has polynomial a multiple of $`t`$ alone, by simplification to the binary triangle and parallel invariance for a connected rank-two factor. Thus only $`g_5`$ of the rank-six factor is needed, not its quartic.
