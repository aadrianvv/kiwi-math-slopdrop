# Equality for the polar volume of a shadow system, without a primal-volume hypothesis

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r277.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

[Meyer and Reisner, *Shadow systems and volume of polar convex bodies*, Proposition 7 and the problem following it, p. 9](https://arxiv.org/pdf/math/0606305#page=9) characterize simultaneous affinity of the volume and the reciprocal Santaló-polar volume of a nondegenerate shadow system. They ask whether the assumption on the volume can be weakened. It can be omitted. The [stability companion](STABILITY.md) quantifies the conclusion uniformly along the shadow system.

Work in $\mathbb R^n=\mathbb R^{n-1}\times\mathbb R$ and let
$$
K_t=\overline{\operatorname{conv}}\{(X_j,y_j+t v_j):j\in J\},\qquad 0\le t\le1,
$$
be a bounded shadow system with nonempty interiors. Write $s(K)$ for the Santaló point and
$$
F(K)=\frac{1}{|(K-s(K))^\circ|}.
$$

**Theorem.** If for a single $0<\theta<1$ one has
$$
F(K_\theta)=(1-\theta)F(K_0)+\theta F(K_1),
$$
then there are constants $\alpha,\beta$ and a vector $b\in\mathbb R^{n-1}$ such that for every $0\le t\le1$,
$$
K_t=\big\{\big(X,(1+\alpha t)y+t(b\cdot X+\beta)\big):(X,y)\in K_0\big\},
\qquad 1+\alpha t>0.
\tag{1}
$$
Conversely (1) gives equality. In particular $|K_t|$ is automatically affine. The assertion concerns the bodies, not the speeds of redundant generating points. It is an equality theorem for this movement, not a classification of extrema of the Mahler product.

For $n=1$, $F$ is interval length divided by 4, and equality forces both the upper endpoint and the negative lower endpoint, each convex in $t$, to be affine. Assume henceforth $n\ge2$.

## 1. The horizontal charts

Let $D$ be the common horizontal projection. For $p=(c,r)\in\operatorname{int}K$ and $\sigma=\pm1$ write
$$
H_{K,p}^\sigma(z)=h_{K-p}(z,\sigma),\qquad z\in\mathbb R^{n-1}.
$$
These are positive, comparable to $1+|z|$, with
$H_{K,p}^\sigma(z)=h_{D-c}(z)+O(1)$.
Using rays $\rho(z,\sigma)$ gives the two half-volumes of the polar:
$$
V^\sigma(K,p)=\frac1n\int_{\mathbb R^{n-1}}(H_{K,p}^\sigma)^{-n}\,dz,
\qquad
V(K,p)=V^+(K,p)+V^-(K,p)=|(K-p)^\circ|.
\tag{2}
$$
Recall that $V(K,p)$ has unique minimum at $s(K)$ and the polar there has centroid zero. Indeed $V=n^{-1}\int_{S^{n-1}}(h_K(u)-p\cdot u)^{-n}\,du$ is strictly convex, tends to infinity at the boundary, and its gradient equals $(n+1)\int_{(K-p)^\circ}y\,dy$.

Fix an interior time $\theta$ and put $p_\theta=s(K_\theta)=(c,r_\theta)$. There exist interior endpoint centers $p_i=(c,r_i)$, $i=0,1$, satisfying
$$
(1-\theta)r_0+\theta r_1=r_\theta,\qquad
\frac{V^+(K_0,p_0)}{V^-(K_0,p_0)}
=\frac{V^+(K_1,p_1)}{V^-(K_1,p_1)} .
\tag{3}
$$
To see this, on the vertical fiber over $c$ the ratio is continuous and strictly increasing from zero to infinity. In (2), raising $r$ subtracts the increment from the upper chart and adds it to the lower one. At the top endpoint there is a supporting normal with last coordinate 1, since $c\in\operatorname{int}D$; the upper chart reaches zero there, so its limiting negative power is nonintegrable by local Lipschitz continuity. The lower chart stays positive with uniform linear growth at infinity. Reverse signs at the bottom. Now prescribe a common ratio and vary it from zero to infinity. The weighted average of the corresponding endpoint heights sweeps the interval between the weighted averages of the two lower and two upper fiber endpoints. This interval contains $r_\theta$ in its interior: the upper fiber endpoint is convex in time and the lower one concave, since points in the fiber arise from convex combinations with fixed horizontal coordinate, independent of time. Equivalently take the compact convex hull of the closure of the bounded set of generating triples $(X_j,y_j,v_j)$ and then its section at $X=c$.

## 2. Equality in the needed Borell–Brascamp–Lieb inequality

We give the chart argument explicitly, including the tail issue. Put $d=n-1$. Suppose $U_0,U_1,U$ are continuous positive functions comparable to $1+|z|$ on $\mathbb R^d$, and
$$
\int U_0^{-n}=\int U_1^{-n}=m,\qquad
U((1-\lambda)z+\lambda w)
\le (1-\lambda)U_0(z)+\lambda U_1(w)
\tag{4}
$$
for $0<\lambda<1$. Then $\int U^{-n}\ge m$. If also $U_0-U_1$ is bounded, equality implies there is a vector $a$ with
$$
U_1(z+a)=U_0(z),\qquad U(z+\lambda a)=U_0(z).
\tag{5}
$$

To prove this choose any orthonormal coordinates and take increasing triangular transport $T$ from the density $f=U_0^{-n}/m$ to $g=U_1^{-n}/m$. Explicitly match first-coordinate distribution functions, then the second-coordinate conditional distribution functions given corresponding first coordinates, and continue. All marginals on initial coordinate blocks are continuous and strictly positive by the growth assumption and dominated convergence. Thus for each fixed prefix the next map is an increasing $C^1$ bijection of the line, with positive diagonal derivative $t_i$. The product of these derivatives telescopes to
$$
\prod_{i=1}^d t_i=f(z)/g(Tz)=(U_1(Tz)/U_0(z))^n .
$$
For $S=(1-\lambda)I+\lambda T$, successive one-variable substitutions (last coordinate first) give the factor $\prod_i(1-\lambda+\lambda t_i)$. No off-diagonal smoothness is required. Append $t_n=1$. Convexity of $x\mapsto\log(1-\lambda+\lambda e^x)$ yields
$$
\prod_{i=1}^d(1-\lambda+\lambda t_i)
\ge \big(1-\lambda+\lambda U_1(Tz)/U_0(z)\big)^n
$$
with equality only when all $t_i=1$. Applying (4) at $w=Tz$ proves
$\int U^{-n}\ge\int U_0^{-n}$ by pointwise comparison after substitution.

In case of equality the first-coordinate map has derivative 1 almost everywhere and hence is a translation. The first direction was arbitrary, so every one-dimensional marginal of $g$ is a translate of the corresponding marginal of $f$. Although separate first moments may be infinite,
$$
\int |z|\,|g(z)-f(z)|\,dz<\infty
$$
by $U_0-U_1=O(1)$ and $|g-f|=O((1+|z|)^{-n-1})$. Thus in unit direction $e$ the translation equals $e\cdot a$, where $a=\int z(g-f)\,dz$: test against the scalar identity clipped to $[-R,R]$ and let $R\to\infty$. On the translated marginal the difference of the two clipped functions is bounded by the translation length. Uniqueness by one-dimensional projections gives $g(z+a)=f(z)$ everywhere. The other relation in (5) follows from (4) and equality of the integrals.

## 3. Balancing, equality, and the two shears

For (3) define
$$
c_i=1/V(K_i,p_i),\quad C=(1-\theta)c_0+\theta c_1,\quad
\lambda=\theta c_1/C .
$$
For each sign separately apply §2 with
$$
U_i(z)=H_{K_i,p_i}^\sigma(c_i z)/c_i,\qquad
U(z)=H_{K_\theta,p_\theta}^\sigma(C z)/C.
$$
The endpoint integrals are $n c_i V^\sigma(K_i,p_i)$ and agree by (3). The rescaled charts differ by $O(1)$ because their common leading term is $h_{D-c}$. Inequality (4) follows by taking the supremum of the affine expressions for the moving generators, using (3). Summation over the two signs gives $C V(K_\theta,p_\theta)\ge1$. Consequently
$$
F(K_\theta)\le C\le(1-\theta)F(K_0)+\theta F(K_1).
\tag{6}
$$
This holds on all subintervals, recovering the [Meyer–Reisner convexity theorem](https://arxiv.org/pdf/math/0606305v2#page=3).

In case of equality the two chosen centers are the Santaló points, and (5) holds separately with translations $a_+,a_-$. Define
$$
L_i=\{(X-c,(y-r_i)/c_i):(X,y)\in K_i\},\quad P_i=L_i^\circ
$$
and similarly $L_\theta,P_\theta$ using $C$ in place of $c_i$. The charts in §2 are their support functions (of $L_i,L_\theta$) at last coordinate $\sigma$. Thus (5) maps the half of $P_0$ with $\operatorname{sign} w=\sigma$ onto that of $P_1$ by
$$
(u,w)\mapsto (u+|w|a_\sigma,w),
$$
and onto that of $P_\theta$ by the analogous map with $\lambda a_\sigma$. These maps preserve volume. The polars $P_0,P_1$ have zero centroid by affine covariance of Santaló points. Vertical centering of $P_0$ gives
$\int_{P_0\cap\{w>0\}} |w|=\int_{P_0\cap\{w<0\}} |w|>0$.
Subtracting the horizontal moments of $P_0$ and $P_1$ therefore gives $a_-=-a_+$. Write $a=a_+$. There is just one linear shear on the whole polar, and by inverse transpose
$$
L_\theta=\{(Z,v-\lambda a\cdot Z):(Z,v)\in L_0\}.
$$
Undoing normalization, the endpoint map from $K_0$ to $K_1$ is
$$
(X,y)\longmapsto
\big(X,\ r_1+(c_1/c_0)(y-r_0)-c_1 a\cdot(X-c)\big).
\tag{7}
$$
At time $\theta$ the map is the linear interpolation of this affine map and the identity, because $C\lambda=\theta c_1$.

Finally equality at one interior time forces equality at every time by convexity in (6). The data of the endpoint map (7) are the same in each application: the endpoint Santaló points and volumes are unique, and the chart translation is unique since the chart grows to infinity at infinity. This proves (1). Its converse follows by affine covariance and the determinant $1+\alpha t$.
