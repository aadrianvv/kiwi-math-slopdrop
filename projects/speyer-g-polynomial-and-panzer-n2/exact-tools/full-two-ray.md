# Exact two-ray geometry: integrate the first shift by slicing the base polytope

4 December 2026. Exact result in arbitrary rank. It yields an explicit formula for the geometric multiplicity in a two-flat flag once the first shift ranges over the full line. It does **not** make the signed subtotal for each first flat nonnegative, and does not prove antepenultimate positivity.

Let $`M`$ have ground set $`E=F\sqcup G`$, and write $`K=M/F`$, $`D=M|G`$, $`a=r_M(F)`$, $`b=r(M)-r_M(G)`$, and $`\lambda=a-b`$. For each integer $`k\in[b,a]`$, let $`P_k`$ be the slice of the base polytope of $`M`$ at $`x(F)=k`$, and let $`h_{P_k}`$ be its max-support function. Its vertices are the indicator vectors of bases with exactly $`k`$ elements of $`F`$, since every edge of a matroid base polytope changes $`x(F)`$ by at most one. For a matroid $`N`$ let $`h_N`$ denote the max-support function of its base polytope.

Project the two-Chern fan $`c_2(\mathcal S_M^*)`$ along $`\mathbf 1_F`$, on the quotient of score space where one may shift $`F`$ and $`G`$ separately by constants. Its codimension-one support function, up to a linear term, is

```math
\sum_{k=b}^a h_{P_k} - h_{M|F} - h_{M|G}.
```

For $`\lambda=0`$ this is zero. For $`\lambda>0`$, the two endpoint slices factor over $`F,G`$; hence this is equivalently the support function

```math
h_{M/G} + h_{M/F} + \sum_{b<k<a} h_{P_k}.
```

In particular it is convex. The mixed slices are essential: their support functions are generally not determined by the two separate within-block label orders.

## Explicit weight for a two-flat flag

For proper flats $`F<H`$, put $`S=H-F`$. Let $`B_K`$ be the greedy basis of $`K`$ at the displacement scores $`z`$ restricted to $`G`$, and $`B_k`$ the maximizing basis of $`M`$ with exactly $`k`$ elements of $`F`$ at the original scores. For $`\lambda>0`$, the two-flat intersection multiplicity with the first shift unrestricted and the second shift positive is

```math
r_K(S) - |B_K \cap S| \quad + \quad \sum_{b<k<a} [ \min(r_D(S), r_K(S)+a-k) - |B_k \cap S| ].
```

The unrestricted first line gives exactly the ordinary first-coordinate-positive multiplicity if all initial scores on $`F`$ are sufficiently lowered by a common constant. The term from $`M/G`$ does not vary under the second shift on $`G`$. For an intermediate slice, its terminal slope is the maximum $`|B\cap S|`$ over all feasible $`B`$ meeting $`F`$ in $`k`$ points. This maximum equals the displayed Higgs rank. Indeed any such $`|B\cap S|`$ is bounded by the two displayed ranks. Conversely choose an independent $`J\subseteq S`$ of size $`j=\min(r_D(S),r_K(S)+a-k)`$ with $`r_K(J)=\min(j,r_K(S))`$, by extending an independent subset in $`K|S`$ inside $`D|S`$. In $`M/J`$ the maximum possible count on $`F`$ is $`r_M(J\cup F)-j\ge k`$, and its minimum is $`r(M)-r_M(G)=b`$, since $`J\subseteq G`$. Matroid basis exchange realizes every intermediate integer. Thus $`J`$ extends to a basis with the required count.

The original and endpoint support scores may be chosen generically, so a divisor multiplicity along the half-line in direction $`\mathbf 1_S`$ is exactly final slope minus initial slope. Projection does not lose a lattice factor: at a transverse two-tie event, either one equality lies within $`G`$ so its shift coefficients are $`(0,\pm1)`$, or both cross $`F,G`$ and their coefficient rows are $`(1,0)`$, $`(1,1)`$ after normalization. In either case the transverse determinant has absolute value one. Translation of $`z_F`$ changes neither constrained maximizing bases nor the projection; all finitely many relevant first-shift parameters can be made positive.

## Proof of the projected support by walls

We use the corrected [Fink–Shaw–Speyer, Theorem 3.6](https://arxiv.org/html/2411.19521v2#S3.SS4): at a generic codimension-two equality face the Chern fan has unit weight exactly when the rank of the noncoloop part of the maximizing matroid is two. Thus the relevant two-dimensional maximizing faces are the square of two independent rank-one exchanges and the rank-two triangle with uniform block $`U_{2,3}`$; the triangle $`U_{1,3}`$ has weight zero. Here “pure” means an exchange within $`F`$ or within $`G`$, and “mixed” means one across them.

**Nonpure projected walls.** Away from all internal score ties in either block, a codimension-one projected wall can only arise when two mixed exchanges become simultaneous as the first shift is varied. Generically their equality blocks are disjoint pairs, with four distinct labels. When both are genuine exchanges the maximizing face is a square. Both mixed directions increase $`x(F)`$ by one when followed towards $`F`$, so the square has exactly one nontrivial integer-level slice, its middle segment between the two bases that use one of the two exchanges. The segment direction is primitive in the quotient lattice (the two exchanges have disjoint support), so $`\sum_k h_{P_k}`$ has unit weight at that wall. Conversely a generic multiple optimum in a slice arises at some first shift (supporting the concave upper envelope in the count); a nonpure residual wall can only give the just-described square, since an equality confined to a block would be a pure residual wall. The two restriction supports have no such walls. Thus the weights agree.

**Pure projected walls in $`G`$.** At a generic wall where exactly $`u, v \in G`$ tie, hold every other residual score generic and increase the relative shift on $`F`$. At the tied score the set of preceding elements of $`G`$ is fixed, and the preceding subset of $`F`$ increases monotonically. The pure exchange is active exactly when $`u,v`$ are parallel nonloops in the contraction by these preceding elements. Hence its activity forms an interval in the relative shift: dependence cannot be lost under further contraction, and once the parallel pair is killed it cannot revive. At this generic pure wall there are no simultaneous *disjoint* mixed events, so each feasible integer layer $`k`$ is attained between consecutive mixed events. Consequently a slice contributes one to the pure wall precisely for each layer on which the pure exchange is active. There is only one possible segment in such a slice, in the primitive direction $`e_u-e_v`$, since the score vector has no other residual rational equality.

If there are $`m>0`$ active layers, the $`m-1`$ successive transitions within the interval are the independent squares with one mixed and one pure direction, each contributing one. If the interval has a finite entry, just before the entry $`u,v`$ were independent in the prefix contraction, and the entering element of $`F`$ makes them parallel nonloops. Thus the equality block at entry is $`U_{2,3}`$, contributing one. A finite exit instead changes the parallel pair into loops in the prefix contraction, giving $`U_{1,3}`$ and weight zero. If the interval begins at the far negative relative shift, the pure exchange is already present in $`M|G`$, and there is no entry triangle. This gives exactly $`m`$ minus the $`M|G`$ wall weight, including when there are no active layers. For a pure wall in $`F`$ interchange the block roles (so the relative shift reverses), giving the subtraction of $`h_{M|F}`$.

The list of generic walls is exhaustive: among two independent braid equalities, projecting along the first-shift line either leaves a pure tie or ties two mixed thresholds; equalities of three scores give the pure-wall cases. Equating the wall measures proves equality of the support functions modulo a linear function.

## Relevance and a failed simplification

The first term in the explicit flag weight yields precisely the ordinary penultimate-ray formula of $`M/F`$ when the remaining signed terms are summed; the new bound says exactly how far the first-flat subtotal departs from that case. The intermediate slice weights are rank deficits of the appropriate Higgs lift, but with basis $`B_k\cap G`$ determined by the **joint** optimization in $`F`$ and $`G`$. It is false that one can use the greedy basis of the Higgs lift at the restricted $`G`$ scores instead: a six-element rank-four example has weight one while that replacement gives zero. This failure explains why a quotient description using only separate block orders cannot control the two-ray geometry.

The direct checker `shore-checks/verify_speyer_full_first_line_higgs.py` (not bundled in this repository) compared the formula to exact rational two-score equality enumeration for 3,297 flags, with 126 instances of connectivity three. The prior fixed-first negative example is consistent with the formula; see the companion follow-up for its breakdown.
