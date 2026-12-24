# Residual rank-two gate and asymptotic bound in the number of directions

This note is separate from the [exact compression result](kalai-parallel-compression.md). Nothing here settles the rank-two problem in general.

## 1. The simple Gale case

Call a $d$-polytope quasi-simplicial if every proper face of dimension at most $d-2$ is a simplex. For a centrally symmetric quasi-simplicial polytope $P$ with $d\ge1$,
\[
                s(P)\ge3^d-2^{d+\lfloor(d-1)/2\rfloor}.             \tag{1}
\]
This is a direct consequence of standard generalized $h$-vector results. Use the fan through the faces of $P$, as in [A'Campo-Neuen, Theorem in the introduction and pp. 3–4](https://arxiv.org/pdf/math/0301303). Its generalized $h$ is palindromic, and $\Delta(t)=h_P(t)-(1+t)^d$ is coefficientwise nonnegative. The recursion is
\[
                 h_P(t)=\sum_{F\subsetneq P}(t-1)^{d-1-\dim F}g_F(t)
\]
including the empty face. For simplices and the empty face $g_F=1$. For a facet $F$ the $g$-polynomial has nonnegative coefficients (here $F$ is a simplicial polytope) and degree at most $m=\lfloor(d-1)/2\rfloor$. Thus
\[
 h_P(2)-s(P)=\sum_{F\text{ facet}}(g_F(2)-1)\le2^m h_P(1).
\]
Palindromicity and nonnegativity imply $\Delta(2)\ge2^{d/2}\Delta(1)$ by pairing terms. Subtracting the error and using $2^{d/2}\ge2^m$ proves (1).

For a box section $\ker A\cap\prod[-u_i,u_i]$ with $A$ of rank two and nonzero pairwise nonparallel columns, the polar is quasi-simplicial. Indeed a face label with free set $T$ has dimension $|T|-\operatorname{rank}A_T$ when its relative interior meets the section. For a positive-dimensional proper face $T$ has at least three elements, hence the rank is two and the active coordinate count equals its codimension. Every facet containing the face is among those active inequalities and there must be at least that many, so the dual face is a simplex. This argument allows redundant original inequalities: the active count at a positive-dimensional face already rules them out among the active ones. Rank one with all columns nonzero has the same conclusion, as does an unrestricted box. Points need no estimate.

## 2. Averaging over compression types

Let $Q$ be any rank-two central section of an $n$-cube, $d=n-2$, and $k$ the number of distinct projective directions of its nonzero defining columns. Then
\[
           \frac{s(Q)}{3^d}\ \ge\ 1-\frac98\left(\frac23+\frac{2\sqrt2}9\right)^k .
\]
Here the ratio tends to at least one as $k$ increases; no such conclusion from this formula is asserted when only $d$ grows and $k$ stays bounded.

Discard zero columns as independent segment products, and use the [parallel compression proof](kalai-parallel-compression.md) with the coordinate cycles on each cube block, oriented to make all coefficients positive. For a block of size $b\ge1$, the three lower endpoints in its triple are $2w(C_i)-W$ for the three color classes, where $W$ is the sum of the weights. A zero triple is impossible; a split triple requires one color empty and the other two to have the same weight. The uniform triple can be sampled by uniform independent colors modulo cyclic rotation. For $b\ge4$ the probability of a missing color is at most $3(2/3)^b<2/3$. For $b=3$ the chance of exactly two colors is $18/27$, for $b=2$ it is $6/9$, and for $b=1$ a split is impossible. Consequently the ordinary-set indicator in each block has probability at least $1/3$, independently across blocks.

Conditionally on the triples the compression lower bound uses the ratio for an ordinary box section of dimension $d'=|O|-\operatorname{rank}A_O\ge |O|-2$ with no parallel columns. By (1) and the preceding polar observation this is at least $1-\rho^{d'}\ge1-\rho^{-2}\rho^{|O|}$, $\rho=2\sqrt2/3$, also valid for $d'=0$. Average and use independence to obtain the displayed result.

## 3. Two exact diagnostic facts, no claimed closure

For the simple Gale rank-two case with all coordinate inequalities essential, deleting an antipodal vertex pair from the polar amounts on the primal side to removing that coordinate slab. The larger primal body is a rank-one central box section after eliminating the freed variable by projecting the equations perpendicular to its nonzero column. In the polar, every proper face avoiding the deleted pair survives, by the old exposing functional. The exact old-face contribution to the sum of proper face counts over all deletions is accordingly $\sum_{F\text{ proper, nonempty}} (n-|V(F)|)$, since a proper face contains at most one member of each antipodal pair. A new face can arise if projecting a signed box label along the dropped column makes it feasible when it was not feasible before, or if an old larger face sheds a deleted vertex and leaves a new label. There is no bound yet on the latter total that would prove average monotonicity.

For any matrix $A=(a_j)$ of rank $r$, suppose a signed support $S$ has a strict failure witness $w$: writing $b_S=\sum_{j\in S}\epsilon_j a_j$ one has $w\cdot b_S>\sum_{j\notin S}|w\cdot a_j|$. For a disjoint family of such supports, use the respective $w$ as rows and $b_S$ as columns: their pairing matrix is strictly diagonally dominant, hence invertible. The family therefore has size at most $r$. This observation neither includes all boundary ties nor suffices as a biased matching estimate at support density $2/3$.
