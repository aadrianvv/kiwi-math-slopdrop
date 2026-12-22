# Antipodal illumination by a recursive diamond-pair test

Let $K\subseteq[-1,1]^n$ be an unconditional convex body containing every coordinate unit vector. Assume
$$
 [-1/2,1/2]^n\subseteq K.
 \tag{1}
$$
Call $ij$ a diamond edge if $i\ne j$ and $|x_i|+|x_j|\le1$ throughout $K$. Its two-coordinate projection is then exactly a diamond. Write $G$ for the graph of these edges.

**Theorem.** Suppose every $c\ge0$ with $h_K(c)\le1$ and $\sum c_i=2$ has a diamond edge in its support. Then $K$ admits an illuminating family of at most $2^{n-1}$ pairs of opposite directions.

Here $h_K$ is the support function. By (1) the sum two is maximal. The hypothesis equivalently says that for each nonempty independent set $I$ in $G$, the coordinate projection onto $I$ contains a cube $[-\lambda,\lambda]^I$ for some $\lambda>1/2$: use the maximum of $\sum c_i$ on nonnegative polar vectors supported in $I$. We prove the numerical illumination and X-ray bounds, not a general strictness assertion.

In particular the theorem applies to **every** finite simple graph $H$, by taking the unconditional fractional stable-set body
$$
 K_H=\{x: |x_i|\le1,\quad |x_i|+|x_j|\le1\quad(ij\in E(H))\}.
 \tag{2}
$$
Indeed $G=H$ and every independent set admits the entire coordinate cube. No bipartiteness, perfectness, or integrality of the fractional stable-set polytope is required.

## 1. Choosing the scales

Choose $1>\delta_1>\cdots>\delta_n>0$ inductively with the following finite exclusions. At step $r$, put
$$
 T_{r-1}=\{0,1\}\cup\{\delta_s/2,\ 1-\delta_s/2:1\le s<r\}.
$$
For each coordinate $i$ and any prescription $|z_j|=a_j\in T_{r-1}$ on any subset of the other coordinates, take the maximum of $|z_i|$ over $z\in K$ subject to that prescription, omitting empty slices. Require that neither $\delta_r/2$ nor $1-\delta_r/2$ is among these finitely many maxima. This is possible by compactness and finiteness. Set $\gamma_r=\delta_r/2$.

## 2. Response strings

We use response vectors $y$, so the illuminating motion is $x-ty$ for some positive $t$. To every full sign string assign a response of these signs. Start with all positions unprocessed at depth $r=1$. While the induced graph on unprocessed positions has an edge, take an ordered such edge $ij$ by a fixed rule independent of the signs.

* For equal signs on $i,j$, set $|y_i|=1-\delta_r$, remove $i$ only and continue at depth $r+1$.
* For different signs, set $|y_i|=1+\gamma_r$, $|y_j|=1-\delta_r$, remove both and continue at depth $r+1$.

At termination use magnitudes one on every remaining position. The unprocessed set is independent; every processed coordinate has magnitude different from one. There is only one magnitude $1-\delta_r$ at each used depth. Negation of the input negates the response.

**Claim.** For every $x\in K$ one can choose its string so that
$$
 |2x_i-y_i|\le1\qquad (i\in[n]).
 \tag{3}
$$
We record also that a chosen sign can disagree with a nonzero coordinate only when its absolute value is at most $\delta_r/2$ at the depth where its magnitude is assigned. Both statements follow by induction on the remaining positions. Unprocessed terminal coordinates simply match $x$ whenever nonzero. A magnitude $1-\delta_r$ works for matching signs up to absolute value $1-\delta_r/2$ and for either sign up to $\delta_r/2$. A magnitude $1+\gamma_r$ works for matching signs from $\gamma_r/2$ to one.

At the current edge $ij$ there are three cases.

1. If $|x_i|\le\delta_r/2$, recurse after removing $i$ only, and give $i$ the resulting sign of $j$.
2. Otherwise, if $|x_j|\le\delta_r/2$, use the different-sign branch matching $i$ and assigning the opposite sign to $j$, then recurse after removing both.
3. If both are larger than $\delta_r/2$, they are both below $1-\delta_r/2$ by the diamond inequality. If their signs are different, match both and remove both. If equal, recurse after removing $i$ only. The recursive sign at $j$ must match $x_j$ by the extra induction statement and decreasing scales, so one can match $i$ as well.

Every step therefore respects the actual rule for the resulting full string. This proves the claim.

## 3. Excluding common supporting normals

Set $w=x-y/2$. By (3) and (1), $w\in K$. To see that the response illuminates $x$, it suffices to show that $(x+w)/2$ is interior. Otherwise a supporting functional at this midpoint, normalized to have support value one, is simultaneously tight on $x$ and $w$. Call it $v$, and write $c_i=|v_i|$. By unconditionality $h_K(c)=1$. Then
$$
 1=v\cdot w\le\frac12\sum c_i\le1,
$$
so $\sum c_i=2$ and on its support $I$ we have $|w_i|=1/2$ with the sign of $v_i$. We also have $\sum c_i |x_i|=1$ and $v_i x_i\ge0$ by unconditionality.

Consequently, on $I$:

* Every coordinate with magnitude one in $y$ satisfies $|x_i|\in\{0,1\}$.
* No magnitude $1+\gamma_r$ is possible. Indeed $w_i$ and $x_i$ have compatible signs and $|w_i|=1/2$, so $|y_i|=2|x_i-w_i|\le1$.
* Every magnitude $1-\delta_r$ forces $|x_i|=\delta_r/2$ or $1-\delta_r/2$.

By hypothesis $I$ contains an edge, so it cannot be entirely unprocessed. Among its processed coordinates choose the one of largest depth $r$, say $i$. There is only one such low coordinate at depth $r$. Every $|x_j|$ on $I\setminus\{i\}$ belongs to $T_{r-1}$. On the slice of $K$ fixing these absolute values, $|x_i|$ is maximal: the point $x$ attains it and the inequality $\sum c_j|z_j|\le1$ for $z\in K$, with $c_i>0$, forbids a larger value. This contradicts the choice of $\delta_r$.

Thus in fact each $x\in K$ has $x-y/4\in\operatorname{int}K$ for some response. The construction uses at most $2^{n-1}$ opposite pairs, as claimed. $\square$

## Scope and comparisons

For odd $n\ge7$ take $H=C_n$. No independent set has size $n-2$, one cannot assume all pairs span cubes, and the all-halves point is an extreme point of (2) by the odd cycle of equalities. Thus these are not signed matroid independence bodies in the given coordinates. They are also not in general 1-symmetric (permutation-invariant). For a nonpolytopal example intersect (2) with the Euclidean ball of radius $R$ where $\sqrt{n}/2<R<\sqrt{\lfloor n/2\rfloor}$. This preserves (1) and the graph: each independent set still contains in its projection a cube of radius strictly above $1/2$, and each nonedge is still not a diamond. Scaling a maximum-independent-set indicator to radius $R$ yields a point strictly inside (2) on the sphere and hence a spherical boundary patch.

[Sun and Vritsiou, Theorems 1, 2, 5 and Proposition 3](https://arxiv.org/pdf/2407.11331#page=3) treat low dimensions, large coordinate cubes and the no-zero-extreme-point case. [Davis's cubical projection proof](https://itsdavis.com/solved-conjectures/results/illumination-smooth-planar-products/cubical-projections/) has a codimension-one projection hypothesis. In contrast with the one-cube and signed matroid results, here there is neither a required coordinate $(n-2)$-cube nor a matroid hypothesis, but the half cube and the support test are both required. In particular a pure half-cube assumption is not proved sufficient: for $n=4$ the body $[-1,1]^4\cap 2 B_1^4$ has no diamond edge and admits a nonnegative polar vector of mass two. This last body is itself covered by permutation symmetry; it is only an obstruction to the test.
