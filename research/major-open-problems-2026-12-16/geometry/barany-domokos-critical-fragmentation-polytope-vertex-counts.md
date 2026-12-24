# Bárány–Domokos critical fragmentation polytopes: exactly which vertex counts occur?

Research proof, 19 December 2026.

Bárány and Domokos, [Same average in every direction, 2023 preprint, §8.2](https://arxiv.org/pdf/2310.18960#page=12), [published 2024, pp. 135–136](https://ssmr.ro/bulletin/pdf/67-2/articol_1.pdf#page=11), Definition 8.2, call a polytope critical when one cut preserves the expected mean vertex count of its two daughters. They exhibit three-dimensional parallelepipeds and suggest that those may be the only critical polytopes. We use exactly their one-step law: select the normal uniformly from the sphere, then the offset uniformly from the original polytope's width interval for that normal. We do not claim a result about the multi-generation vertex count.

**Theorem.** In dimension $d\ge3$, a critical $d$-polytope with $V$ vertices exists if and only if $V\ge2d+1$. For $d=2$, precisely $V=4$ occurs, and every quadrilateral is critical. Even the stronger requirement that the expected daughter mean be preserved for **every** direction (before averaging the directions) does not characterize parallelepipeds: the product of any quadrilateral with any $(d-2)$-dimensional box has this property in every $d\ge3$. When the quadrilateral is not a parallelogram, the product is not centrally symmetric.

## 1. The cut identity and the lower threshold

Write $w_P(z)=\max_P z\cdot x-\min_P z\cdot x$ and let $A(P,z)$ be the mean number of vertices of the section over uniform offsets in this interval. If the cutting plane misses all old vertices, its intersection vertices occur exactly at the edges it crosses. The daughters between them retain the $V$ old vertices and contain two copies of each section vertex. Thus, as in Bárány–Domokos equations (2) and (8)–(11) of the published version,
\[
 A(P,z)=\frac{\sum_{e\in E(P)}|\langle z,e\rangle|}{w_P(z)},\qquad
 \overline V_1=\frac V2+\int_{S^{d-1}} A(P,z)\,d\sigma(z),                       \tag{1}
\]
where $e$ denotes either choice of displacement vector of the edge, and $\sigma$ is normalized spherical measure. In particular $A(P,z)$ is continuous and even off zero and homogeneous of degree zero. Criticality is exactly $\int A(P,z)\,d\sigma(z)=V/2$.

Since all non-endpoint sections have dimension $d-1$, each has at least $d$ vertices. For $d\ge3$ the average is actually strictly larger than $d$: expose an edge by a linear functional with no other vertices at its maximum. The two endpoints remain strictly above all other vertices in an open neighborhood of that direction. A nonempty open offset interval between these two high vertices and all lower vertices intersects exactly the edges that leave the two high vertices toward the low side. There are at least $2d-2$ such edges, since each endpoint has degree at least $d$ and their common edge does not cross. Their intersection points are distinct vertices of the section. Thus on a set of direction-offset choices of positive probability the section has at least $2d-2>d$ vertices. This gives $V>2d$ whenever the body is critical. In the plane every section of positive length has just two vertices, proving the planar assertion as well.

## 2. Attainment of all remaining counts

Fix $d\ge3$ and an integer $V\ge2d+1$. Put $m=V-d+2$. Let $B$ be an $m$-gon with vertices on the unit circle in the first two coordinates, including $(-1,0)$ and $(1,0)$, and all other vertices having first coordinate in $(-\delta,\delta)$ near the top of the circle. Make $P$ an iterated $(d-2)$-fold pyramid over $B$ by adding in succession the standard basis vectors in coordinates $3,\ldots,d$. Equivalently take their convex hull with $B$. Each step is a pyramid since the next apex lies outside the affine span of its base, and adds exactly one vertex adjacent to every old vertex while keeping all old edges. In particular $V(P)=V$.

For the first coordinate direction $z_-=e_1$ the width is $2$. The base polygon's total projected edge length is twice that width (the projection is monotone on each of its two boundary paths). Each new apex lies at projected coordinate zero and adds $\sum_{x\in\operatorname{vert}B}|x_1|$ to the edge total; edges between the extra apices project to zero. Consequently
\[
 A(P,z_-)=2+\frac{d-2}{2}\sum_{x\in\operatorname{vert} B}|x_1|
 \ \le\ d+\frac{(d-2)(m-2)}2\,\delta < V/2
\]
for sufficiently small positive $\delta$. For $z_+=e_d$, the final apex lies at height $1$ and every vertex of the immediately previous base at height $0$, so $A(P,z_+)=V-1>V/2$.

For any invertible $L$, (1) gives $A(LP,z)=A(P,L^{T}z)$. A dilation $L_{\nu,T}$ by factor $T$ in a unit direction $\nu$ and identity on $\nu^\perp$ satisfies $L_{\nu,T}z/|L_{\nu,T}z|\to\operatorname{sgn}(\nu\cdot z)\nu$ for almost every $z$ as $T\to\infty$. Boundedness and evenness of $A$ give $\int A(L_{\nu,T}P,z)d\sigma(z)\to A(P,\nu)$. We can therefore choose finite dilations in the two directions with integrals on different sides of $V/2$. Join them by going continuously back through the identity in the positive dilation parameter. The integral is continuous under this path by (1) and compactness of the sphere. The intermediate value theorem gives a critical affine image of $P$, without changing the vertex count.

## 3. Stronger counterexamples with each direction critical

Let $P=B\times I_1\times\cdots\times I_{d-2}$ where $B$ is any convex quadrilateral and each $I_i$ is a nontrivial interval. Write the width as the sum of widths contributed by the planar and interval factors. The projected edge contribution of the base is twice its width in its projected direction, and is replicated $2^{d-2}$ times; hence the base contributes $2^{d-1}$ times its width. Each interval's edge is replicated $4\cdot2^{d-3}=2^{d-1}$ times, contributing the same multiple of its own width. By (1), $A(P,z)=2^{d-1}$ in every direction, and $P$ has $2^d$ vertices. In dimension three this gives quadrilateral prisms with eight vertices and $A\equiv4$. Any nonparallelogram $B$ makes $P$ noncentrally symmetric, since a linear projection of a centrally symmetric body would be centrally symmetric.