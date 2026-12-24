# Equality for the homothetic-section comparison

The comparison from [sylvester-profile-comparator.md](sylvester-profile-comparator.md) and [sylvester-rectangular-shaking.md](sylvester-rectangular-shaking.md) has equality **only for tetrahedra**, including for nonsmooth planar sections. We use a quantitative cone lemma to avoid inferring strictness for a limiting convex body merely from strictness for polygonal approximations.

## 1. Cone lemma

For a planar convex body B let $C(B)$ be the cone with apex the origin and base $\{(x,y,1):(x,y)\in B\}$, and let $J(B)$ be the expected squared area of a random triangle in B divided by $|B|^2$. If T is any triangle, there is an absolute $c>0$ with
\[
          m(C(T))-m(C(B))\ge c\,[J(T)-J(B)].                  \tag{1}
\]
All quantities are affinely invariant in B. The planar second moment on the right is strictly maximized by triangles (Blaschke and Giannopoulos; see [Ambrus–Böröczky, Theorem 3 and (10)](https://arxiv.org/pdf/1005.5024#page=5)). Thus this proves strict cone comparison unless B is a triangle.

Normalize $|B|=1$. Take four independent uniform rows $(x_i,y_i)$ of B, regarding $1,x,y$ as columns in $\mathbb R^4$. Let $p=*(1\wedge x\wedge y)$ denote the signed three-row cofactors, up to a common sign. Then $p\perp 1$, $|p_i|\le2$, $\|p\|\le4$, and $E\|p\|^2=16J(B)$. A point uniform in the cone has the form $(s x_i,s y_i,s)$ with independent density $3s^2$ on $[0,1]$. Factor s out of each row in the tetrahedral determinant. This tilts each density by s and leaves the column $1/s$; since $|C(B)|=1/3$,
\[
 m(C(B))=\tfrac12(3/4)^4 E\mathcal N(p),
 \qquad \mathcal N(p)=E|p\cdot Z|,
\]
where the $Z_i$ are iid with density $4z^{-5}$ on $[1,\infty)$. Restricted to $p\perp1$, this norm is the sum of a positive multiple of the Euclidean norm and a convex function. Indeed split off a small positive constant times Lebesgue measure on the ball of radius $1/2$ about $(2,2,2,2)$ from the joint law of Z and use rotational invariance around that center. On vectors $P,Q$ of norms at most 4 the Euclidean norm satisfies, for $0\le\theta\le1$,
\[
 \theta\|P\|+(1-\theta)\|Q\|-\|\theta P+(1-\theta)Q\|
 \ \ge\ \tfrac1{128}\theta(1-\theta)\|P\wedge Q\|^2 .
\]
Indeed the difference of squares is $2\theta(1-\theta)(\|P\|\|Q\|-P\cdot Q)$, and the sum of the two norms being compared is at most 8. Use $\|P\wedge Q\|^2=(\|P\|\|Q\|-P\cdot Q)(\|P\|\|Q\|+P\cdot Q)$ and continuity.

Consider any planar horizontal interval translation whose two endpoint bodies are convex, and suppose B is an intermediate body at weights $\theta,1-\theta$. The displacement between endpoints is $\nu(y)$, independent of x, so the four coupled samples have endpoint cofactor vectors $P,Q$ with weighted mean p and difference $d=*(1\wedge\nu\wedge y)$ up to sign. The samples at both endpoints are uniform and the areas are unchanged. The Jensen gap for the cone functional is at least a constant times $\theta(1-\theta) E\|p\wedge d\|^2$, whereas the corresponding exact gap for J is $\theta(1-\theta) E\|d\|^2/16$. We claim the uniform estimate
\[
                          E\|p\wedge d\|^2\ge c_0 E\|d\|^2.              \tag{2}
\]

Rescale y to have range $[0,1]$, compensating on x to preserve area. The horizontal width $g(y)$ is concave, has integral one and is at most two. Let $w=\nu(y)-a-bx-cy$ be the least-squares residual for one sample, and write $\tau=E w^2$. The conditional uniform interval gives $\tau\ge b^2 \int g(y)^3dy/12\ge b^2/12$. Consequently $E\|d\|^2\le C\tau$, since $d=*(1\wedge w\wedge y)+b p$ and both $1,y$ have norm at most two. On the other hand
\[
 \|p\wedge d\|^2=\|1\wedge y\|^2\,\det(1,x,y,w)^2.
\]
To see this project $x,\nu$ orthogonally to the complement of the span of $1,y$, which has dimension two a.s.; taking the star is an isometry on the resulting two-dimensional coefficient space up to the factor $\|1\wedge y\|$.

Put $Z_0=\det(1,x,y,w)$. Determinant expansion for independent rows and the residual orthogonality give
\[
 E Z_0^2=24\det\operatorname{Cov}(x,y)\,\tau\ge24(8\pi)^{-2}\tau .
\]
Indeed after whitening the planar sample has constant density $\sqrt{\det\operatorname{Cov}(x,y)}$ and at least half the mass in the disk of radius 2 by its second moment. Also $Z_0^2\le16\sum_i w_i^2$ by expansion in the last column. Conditional on any single row, the event that the four y-values have range at most $\varepsilon$ has probability at most $(4\varepsilon)^3$ by the density bound. Thus its contribution to $E Z_0^2$ is at most $64(4\varepsilon)^3\tau$, less than half the universal lower estimate for sufficiently small absolute $\varepsilon$. Off that event $\|1\wedge y\|^2=\sum_{i<j}(y_i-y_j)^2\ge\varepsilon^2$. This proves (2).

The function $m(C(B))-c J(B)$ for sufficiently small positive universal c therefore has the endpoint-convexity inequality for each planar ear movement. On polygons repeat the usual motions parallel to the chord of the two neighbors of the moving vertex, each time choosing a nondecreasing endpoint with fewer vertices, until reaching a triangle. Thus (1) holds first for polygons, then by continuity for all convex bodies B.

## 2. Equality after the profile comparison

Suppose the original body is given by planar sections $f(t)B$ with $0\in B$, after any affine-dependent translations are removed. The shaking proof and the strict comparator show equality can occur only if the superlevel length of f is affine down to zero at its maximum. The lower superlevel endpoint is convex and the upper one concave in the level. Their difference affine forces each affine. Normalize the supporting interval to $[0,1]$ and the maximum to 1. Thus f is a tent with a single peak $\theta\in[0,1]$, including the two one-sided cases.

For $u\in B$ write $\rho(u)=\inf\{s\ge0:u\in sB\}$ and $l(u)=1-\rho(u)$. The body is now given over B by the translated intervals
\[
        \theta\,\rho(u)\le t\le \theta\,\rho(u)+l(u).
\]
The two endpoint bodies ($\theta=0$ or 1) are reflected cones over B. The sample determinant varies affinely in $\theta$, so the cone lemma forces B to be a triangle at equality. For an interior peak, if $\rho$ is not affine on $\operatorname{int}B$, choose four interior points $u_i$ at which the columns $1,u^{(1)},u^{(2)},\rho(u)$ are independent. This persists on a product of open sets by continuity of a finite convex function on the interior. Each $l(u_i)>0$ there. Choosing the initial heights $t_i=l(u_i)/2$ makes the two endpoint determinants nonzero and opposite in sign, since modulo constants their final columns are $-\rho/2$ and $\rho/2$. This strict Jensen event has positive probability in a neighborhood. Hence an interior peak at equality requires $\rho$ affine on the interior.

For a triangle that last possibility requires 0 to be a vertex: in a halfspace presentation the gauge on the triangle is the maximum of the facet linear forms normalized to support one for the sides not containing 0 (and zero). Each such form is separately active near an interior point of its side. Thus an affine gauge leaves only one such side. With 0 a vertex the two other vertices at the peak together with the two axial tips give a tetrahedron. A one-sided peak already gives a cone over a triangle. Conversely every tetrahedron has the reference value by affine invariance. No statement about nonhomothetic sections is used.
