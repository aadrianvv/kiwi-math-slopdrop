# The exact fast surface-area order in dimension three

This note uses the [full logarithm lower bound](FULL-LOG.md). In the specifically highlighted $d=3,j=2$ case of [Bárány 1989, printed p.675, after (3.11)](https://www.renyi.hu/~barany/cikkek/34.pdf#page=5), the **fast** order, up to multiplicative constants, is
$$
                              n^{-2/3}\log n .
$$
Here the bodies are fixed, or may vary between prescribed concentric balls as specified below. The upper construction is a ball with spikes indexed by an Apollonian packing on its sphere of normals.

## 1. Statement

There is a single convex body $B\subset K\subset 2B$ in $\mathbb R^3$ such that, in the notation of [FULL-LOG, §1](FULL-LOG.md), simultaneously
$$
                         D_2(K,n)\asymp_{p,b} n^{-2/3}\log n .
$$
This includes all fixed positive moment orders for the relative deficit of the hull of $n$ iid points or of a Poisson sample of mean size $n$ with law $b$-comparable to the uniform law, and the relative floating-body deficit at mass $1/n$. The deterministic constants are absolute. In particular the infimum over $B\subset K\subset2B$ has the same order; the lower estimate holds uniformly in every fixed sandwich with constants allowed to depend on it. Here $V_2$ is proportional to surface area for full-dimensional bodies. No exact leading constant or unrestricted-eccentricity lower bound is asserted.

The lower bound is [FULL-LOG, (1)](FULL-LOG.md). We prove the matching upper bound.

## 2. A packing of the sphere

There exist open spherical disks $D_i$ with pairwise disjoint interiors, centers $u_i$ and angular radii $\rho_i<\pi/3$, covering the sphere up to a null set and satisfying
$$
                         \sum_i\rho_i^{4/3}<\infty .
 \tag{1}
$$
Start with the four disks centered at the vertices of a regular unit tetrahedron, of radius $\arccos(1/\sqrt3)$. These are mutually tangent since the pairwise scalar products are $-1/3$. They leave four curvilinear triangular gaps. In each gap stereographically project from the center of the fourth disk (the one not bounding that gap). This carries the three bounding circles to externally tangent planar circles and the gap to their bounded interstice. Fill it with its Apollonian packing, then pull back. The projection and inverse are bi-Lipschitz on the closed gap and its image, and circles go to circles. Each new disk has area at most the total remaining area $4\pi(2/\sqrt3-1)<\pi$, so it too has radius less than $\pi/3$.

[Boyd, *The residual set dimension of the Apollonian packing* (1973)](https://www.cambridge.org/core/journals/mathematika/article/abs/residual-set-dimension-of-the-apollonian-packing/F063930AABB4D3C7CA2DD47CACA7E5BA) proves equality between the Hausdorff dimension of the residual set in a curvilinear triangle and the convergence exponent of its packing, with upper bound $1.314534<4/3$. The convergence exponent is defined directly in terms of the positive disk radii in [Boyd (1972), §1 and footnote 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/9372578F26AB76432B08CB35D1B8B04B/S0008439500061373a.pdf/div-class-title-disk-packings-which-have-non-extreme-exponents-div.pdf#page=1). Thus the residual set is area-null and the sum of the $4/3$ powers of the planar disk radii is finite, giving (1). No numerical extrapolation is used.

Set
$$
                   v_i=u_i/\cos\rho_i,\qquad
                   K=\operatorname{conv}(B\cup\{v_i:i\ge1\}).
$$
The union inside the hull is compact since $\rho_i\to0$ and $B$ is closed; hence $B\subset K\subset 2B$. Exactly on $D_i$ one has $v_i\cdot u>1$. At a boundary direction $u\in\partial D_i$, both $v_i$ and $u$ are support points of $K$, and $|v_i-u|=\tan\rho_i\lesssim\rho_i$.

## 3. Projected edges

Take a Haar plane $E$ through zero and put $\pi=\pi_E$. Almost surely its great circle meets the residual set in arclength zero by rotation invariance and Fubini, avoids the countably many tangency points of disk pairs, and is not tangent to any disk. For every disk it crosses, each of the two boundary intersections $u$ gives a support edge $[\pi v_i,u]$ of $\pi K$, of length $0<A\le C\rho_i$. Indeed the generators maximizing in this direction are just $v_i,u$. For directions in the open disks the projected support faces are singletons among the countably many $\pi v_i$. For residual directions outside the disk boundaries, the only support point is the unit normal itself. These observations cover the projected boundary up to arclength zero by the listed edges. Consequently their radial triangles from zero cover $\pi K$ up to area zero, with disjoint interiors.

The probability of crossing disk $D_i$ is $\sin\rho_i\le\rho_i$: a uniform unit normal to the plane must have absolute scalar product with $u_i$ less than $\sin\rho_i$. Thus
$$
             \int\sum_{\text{edges}} A^{1/3}\,dE
                            \lesssim\sum_i \rho_i^{4/3}<\infty .
 \tag{2}
$$

## 4. One triangle and its apex

Lift the edge to $z=(1-\lambda)v_i+\lambda u$, $0<\lambda<1$, and write $y=(1-r)z$, $0<r<1$. For $r\le1/2$ we claim
$$
       |(K-y)\cap(y-K)|_3
              \gtrsim A\min(\lambda,1-\lambda)\lambda^{1/2} r^{3/2}.
 \tag{3}
$$
Indeed $\lambda$ may vary in both directions by $\min(\lambda,1-\lambda)/4$. At every perturbed point $z'$ the translate $z'+(\lambda/2)(B-u)$ remains in $K$, since the coefficient of $u$ is at least $\lambda/2$. For $r\le\lambda/2$ add to $z'$ a displacement $-ru/4+\xi$ with $\xi$ perpendicular to $u,v_i-u$ and $|\xi|\le\sqrt{\lambda r}/4$. This lies in the permitted displacement ball by squaring the norm. Use these points in $(1-r)K$ and use $r B\subset rK$ to restore the normal shift and supply a centered normal interval of half-length $r/2$. The three orthogonal directions have lengths bounded below by constants times $\min(\lambda,1-\lambda)|v_i-u|$, $\sqrt{\lambda r}$ and $r$, respectively. If $r>\lambda/2$, use the $r$-ball in the two perpendicular directions directly since $r\gtrsim\sqrt{\lambda r}$. As $|v_i-u|\ge A$, this proves (3). For $r\ge1/2$ a translated half-unit ball centered at $y$ lies in $K$.

As in [FAST, §5](FAST.md), for symmetric volume $M$ at $y$ the projected miss probability is at most $C\exp(-c_b n M)$. In detail, normalize the symmetric set by its central John ellipsoid, and require hits in small balls about a fixed interior simplex strictly enclosing its center. Each preimage has sampling mass at least $c_b M$, so the full miss probability has this bound by a union bound, and a projected miss implies a full miss. For the floating model, every cap containing $y$ has volume at least $M/2$, so the projected miss indicator obeys the same exponential bound with adjusted constants.

Use Minkowski's integral inequality for $p\ge1$ and the first moment for $0<p<1$. The pointwise $L^p$ cost for $p\ge1$ has the same exponential form with changed constants. In the projected triangle the area Jacobian of $(\lambda,r)\mapsto(1-r)\pi z$ is $(1-r)A$, since the support distance along $u$ equals one. For $\lambda<1/n$ use the trivial bound, costing at most $A/n$. For $\lambda\ge1/n$ and $r\le1/2$, integration of (3) in $r$ and then $\lambda$ costs at most
$$
 C_{b,p}\,n^{-2/3} A^{1/3}
       \int_{1/n}^1 \min(\lambda,1-\lambda)^{-2/3}\lambda^{-1/3}\,d\lambda
       \lesssim_{b,p} n^{-2/3} A^{1/3}\log n .
$$
The logarithm comes from the spike end $\lambda=0$. The $A/n$ term is absorbed since $A$ is bounded; the region $r\ge1/2$ costs exponentially little on the whole projection. Summing and averaging by (2) and Cauchy–Kubota gives the asserted upper bound. $\square$
