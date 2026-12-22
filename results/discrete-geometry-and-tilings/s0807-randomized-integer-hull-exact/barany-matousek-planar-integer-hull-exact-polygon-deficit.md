# Exact mean missed area for the randomized integer hull of a planar polygon

Let \(P\) be any fixed convex polygon with interior and let \(\Lambda=\rho(\mathbb Z^2+T)\), where the planar rotation \(\rho\) is Haar and \(T\) is independent uniform modulo \(\mathbb Z^2\). Put \(I_\Lambda(\lambda P)=\operatorname{conv}(\lambda P\cap\Lambda)\). Then
\[
  \mathbb E\,|\lambda P\setminus I_\Lambda(\lambda P)|
       \sim \frac{f_0(P)}{4\zeta(2)}(\log\lambda)^2
       \qquad(\lambda\longrightarrow\infty).
  \tag{1}
\]
Equivalently the coefficient of \((\log|\lambda P|)^2\) is \(f_0(P)/(16\zeta(2))\). The leading constant per vertex does not depend on its angle. This concerns fixed polygonal shape, planar geometric expectation, and random rotations **and** translations. It makes no claim for higher-dimensional polytopes, fixed orientations or fluctuations.

[Bárány–Matoušek, *Discrete Comput. Geom.* 33 (2005), 3–25](https://link.springer.com/content/pdf/10.1007/s00454-003-0836-1.pdf), Theorems 1.2–1.3, proved an order-comparison integral, explicitly exhibiting the square at order \(\log^2\) of the area. Their §4 already estimates thin planar triangle avoidance by primitive lattice directions and the corresponding Möbius sum; those are precedents for the mechanism below. Formula (1) determines the leading constant by an exact mixed-sign layer hull and a local probability limit, rather than evaluating the comparison integral as an equality. A targeted search for the exact polygon or square coefficient did not find an earlier equivalent. This is a sharp refinement of their planar theorem, not a purported resolution of a higher-dimensional clause.

## 1. Geometry and the uniform bound

At a vertex \(v_\lambda\) of \(\lambda P\), let \(e_1,e_2\) be unit rays of its tangent cone, \(J=|\det(e_1,e_2)|>0\). A query is \(v_\lambda+x e_1+y e_2\). In the affine coordinates
\[
 z\longmapsto v_\lambda+x z_1e_1+y z_2e_2
\]
it is \(q=(1,1)\). The polygon is contained in the nonnegative quadrant \(C\), and the new lattice has covolume \(1/s\), with \(s=Jxy\). Its dual vectors indexed by primitive \(m\in\mathbb Z^2\) are
\[
  u_m=(x\,e_1\cdot\rho m,\ y\,e_2\cdot\rho m).
\]
Its points on the lines perpendicular to one such vector occur on precisely the levels \(u_m\cdot z\in b_m+\mathbb Z\), where \(b_m\equiv m\cdot T-(\rho m)\cdot v_\lambda\pmod1\). Given \(\rho\), \(b_m\) is uniform on \([0,1)\). On each level line the lattice spacing is \(|u_m|/s\): the area of a fundamental parallelogram is the product of that spacing and \(1/|u_m|\). Here primitivity guarantees every consecutive level is present.

Choose a fixed small corner size \(c_P>0\) so that for all the queries \(0<x,y\le c_P\lambda\), the transformed polygon contains \([0,2]^2\). If its lattice hull misses \(q\), an open half-plane through \(q\) disjoint from the hull contains a Euclidean ball of a fixed radius \(r_0>0\) within this square. The same assertion holds with any fixed rectangle containing a fixed-radius neighborhood of the query. A shortest nonzero dual vector \(u\) is primitive; using its line spacing and Minkowski's disk bound \(|u|^2\le C s\) in the dual lattice, every point has distance to the affine lattice at most
\[
     \frac{1}{2|u|}+\frac{|u|}{2s}\le \frac{C'}{|u|}.
\]
Thus missing \(q\) forces \(|u_m|\le M\) for some primitive \(m\), with \(M\ge2\) a fixed constant for these rectangles. This is only a geometric covering estimate.

If \(x\le y\), \(|u_m|\le M\) implies \(|m|\le C_P/x\) and \(|e_2\cdot\rho m|\le M/y\). For \(y\ge1\) the angular probability for each \(m\) is at most \(C/(y|m|)\) (increase \(C\) to include the case \(M/(y|m|)\ge1/2\)). The elementary lattice bound \(\sum_{0<|m|\le L}|m|^{-1}\le C L\), with empty sum for \(L<1\), yields
\[
  \mathbb P(q\hbox{ missed})\le C_P\min(1,(xy)^{-1}).
  \tag{2}
\]
The case \(y<1\) follows by the trivial probability bound; the opposite ordering is symmetric. The bound also applies to an edge chart with its corresponding fixed rectangle.

## 2. Local limiting probability, including mixed layer signs

Let \(x\to0,\ y\to\infty,\ xy\to\infty,\ x,y=o(\lambda)\) at this vertex. Hence the transformed polygon contains every fixed bounded quadrant square eventually. For \(u_m\) in a fixed ball, there is at most one primitive axis \(\{m,-m\}\) there eventually: the determinant of two independent scaled dual vectors has absolute value at least \(s\to\infty\). No independence of different rotated \(m\)'s is used.

Ignoring the zero-probability phase endpoints, a continuum of parallel layers \(u\cdot z\in b+\mathbb Z\) with \(0<b<1\), intersected with \(C\), has convex hull
\[
  H_{u,b}=\left\{z\in C:\ 
      \mathcal L_{u,b}(z):=
      \sum_{i=1}^{2}z_i\left(\frac{u_i^+}{b}
                           +\frac{u_i^-}{1-b}\right)\ge1\right\},
  \tag{3}
\]
whenever both \(u_i\ne0\); here \(u_i^-=\max(-u_i,0)\). Indeed a layer point has \(u\cdot z\ge b\) or \(u\cdot z\le -(1-b)\), so belongs to the displayed half-space even when \(u\) has mixed signs. On each coordinate ray the first layer point is the corresponding intercept in (3), and there are unboundedly many subsequently. Their convex hull contains both entire rays beyond the intercepts. The convex hull of those rays equals the right side of (3): if \(\ell_i\) are the two positive coefficients and \(L=\sum\ell_i z_i\ge1\), mix the two ray points \((L/\ell_i)e_i^{\rm coord}\) with weights \(\ell_i z_i/L\). The half-space inclusion for lattice points also holds if a coefficient \(u_i\) vanishes.

In particular \(\mathcal L_{u_m,b_m}(q)<1\) guarantees that \(q\) is missed. Conversely fix \(\eta>0\). For a bounded dual vector with \(|u_i|\ge\eta,\ \eta\le b\le1-\eta\) and \(\mathcal L_{u,b}(q)\ge1+\eta\), the query is in the actual lattice hull for all sufficiently late members of every sequence just specified. To verify the uniform assertion, suppose otherwise and extract a convergent sequence \(u,b\) of such pairs. The limiting query is strictly interior to (3). A small cross \(q\pm h e_i^{\rm coord}\) lies inside it, so there is a finite collection of axis-layer points whose convex hull contains a neighborhood of \(q\), by the ray description. Move each axis point a sufficiently small distance into the quadrant along its own layer line; \(u_i\ne0\) allows this for points on the \(i\)-axis, and the convex hull still contains a neighborhood of \(q\). These finitely many strictly interior quadrant points continue to nearby points on the corresponding levels for nearby parameters, e.g. by orthogonal projection onto each moved line. Since each such line has lattice spacing \(|u|/s=o(1)\), choose actual lattice points converging to them. All are in the transformed polygon eventually, as it contains every fixed quadrant square. Their convex hull still contains \(q\), a contradiction. This proves the criterion uniformly away from its explicit null boundaries.

We record the exact rotational counting measure used to integrate this criterion:
\[
    s\,\mathbb E_\rho\sum_{m\ {\rm primitive}}\delta_{u_m}
             \ \longrightarrow\ \frac{du}{\zeta(2)}
    \quad\text{vaguely on }\mathbb R^2.
  \tag{4}
\]
To prove it, write \(e_1=J a+c e_2\) for an orthonormal pair \(a,e_2\). For a fixed primitive \(m\) of length \(r\), the angle of \(\rho m\) is uniform. On a bounded test support, put \(u_2=y\,e_2\cdot\rho m\); its two angular branches have density
\[
   \frac{du_2}{2\pi y r\sqrt{1-(u_2/(yr))^2}}
\]
each, and their first coordinates are
\(\pm xJr\sqrt{1-(u_2/(yr))^2}+xc\,u_2/y\).
All contributing \(r\)'s are \(\le C/x\). As \(y\to\infty\), replace the square roots by one and the first coordinates by \(\pm xJr\) with \(o(1)\) error after the factor \(s\), by uniform continuity of the test and \(x\sum_{r\le C/x}r^{-1}=O(1)\). The primitive disk count is
\(\#\{m\ {\rm primitive}:|m|\le R\}=\pi R^2/\zeta(2)+O(R\log(2R))\), by Möbius inversion of the ordinary area-plus-boundary disk estimate. Integrating this count against radial tests gives, for compactly supported continuous \(\varphi\),
\[
   h\sum_{m\ {\rm primitive}}\frac{\varphi(h|m|)}{|m|}
       \longrightarrow \frac{2\pi}{\zeta(2)}\int_0^\infty\varphi(t)\,dt .
\]
For the apparent origin singularity first discard \(h|m|\le\epsilon\) using \(h\sum_{|m|\le\epsilon/h}|m|^{-1}=O(\epsilon)\). Taking \(h=xJ\) and integrating the two branches in \(u_2\) proves (4). The same statement with uniform \(db\) holds jointly after averaging the independent translation because each \(b_m\) is uniform conditional on \(\rho\); no joint distribution of distinct phases is needed.

Now apply (4) and the upper and lower tests from (3). For the upper test, (2)'s deterministic covering argument forces a bounded axis; the only additional types are \(|u_i|<\eta\), phase within \(\eta\) of an endpoint, or \(\mathcal L_{u,b}(q)<1+\eta\). Letting \(\eta\downarrow0\) removes all artificial boundary strips, since the phase endpoints, coordinate axes and equality surface \(\mathcal L=1\) have zero \(du\,db\) measure. The limiting type \(\mathcal L(q)<1\) is entirely in \(|u|<M\). Every criterion is invariant under \((u,b)\mapsto(-u,1-b)\), so each axis contributes two oriented primitive vectors to (4), and at most one axis occurs. Thus
\[
 s\,\mathbb P(q\hbox{ missed})\ \longrightarrow\
 \frac1{2\zeta(2)}\int_0^1\int_{\mathbb R^2}
               1_{\{\mathcal L_{u,b}(1,1)<1\}}\,du\,db
 =\frac1{4\zeta(2)}.
  \tag{5}
\]
For the last equality, in the four sign quadrants the areas are \(b^2/2,\ b(1-b)/2,\ b(1-b)/2,\ (1-b)^2/2\), respectively. Their sum is \(1/2\) for each phase. In particular discarding mixed-sign lattice layers would give the wrong coefficient. The version \(y\to0,\ x\to\infty\) follows by interchanging coordinates; the original rotation law remains uniform.

## 3. Integrating on the logarithmic scale

The disjoint fixed corner boxes \(0<x,y<c_P\lambda\) can be chosen for each vertex. The part with \(xy<1\) has area \(O(\log\lambda)\) by integration, so may be discarded absolutely. On the other part write \(x=\lambda^\xi,\ y=\lambda^\upsilon\). The area element is \(Jxy(\log\lambda)^2\,d\xi\,d\upsilon\). The domain \(\xi+\upsilon\ge0\), \(\xi,\upsilon\le1+O(1/\log\lambda)\) is uniformly bounded, and the integrand \(Jxy\,\mathbb P(q\text{ missed})\) is bounded by (2). If \(\xi,\upsilon>0\) and both are \(<1\), the query is at distance tending to infinity from the boundary and is never missed for large \(\lambda\): the surrounding square-lattice fundamental square lies inside the polygon. For \(-\upsilon<\xi<0,\ 0<\upsilon<1\), (5) applies, and similarly with the exponents interchanged. All excluded boundary lines have measure zero. These two triangles of log coordinates have total area one, so dominated convergence gives \(1/(4\zeta(2))\) per vertex in the normalization of (1). In particular no unexplained uniformity as \(xy\to\infty\) is needed: the uniform bound (2) is applied to a bounded log domain, and (5) gives its pointwise limit.

Outside the corner boxes a missed query must be within a fixed distance \(D\) of the polygon boundary, again by the surrounding unit-lattice square. Its nearest supporting edge can be chosen with perpendicular foot on the edge: take the smallest signed slack in the half-space description, so the closed ball of that radius about the query lies in the polygon. The foot stays at least \(c'\lambda\) from both endpoints, with fixed \(c'>0\), since a bounded normal distance and a foot closer to an endpoint would put the point in that endpoint's corner box. If the boundary distance is \(r\), use an orthogonal chart of normal scale \(r\) and tangential scale \(c''\lambda\) centered at the foot. The query \((1,0)\) lies in a fixed rectangle contained in the rescaled polygon: other facets have uniformly order-\(\lambda\) slack on the trimmed edge, with the tangential scale chosen smaller than this trim. The argument for (2) bounds the missing probability by \(C\min(1,(r\lambda)^{-1})\). Integrating along the edges and \(0<r\le D\) yields \(O(\lambda\int_0^D\min(1,(r\lambda)^{-1})\,dr)=O(\log\lambda)\). Fubini over queries and addition of the vertex contributions now prove (1).
