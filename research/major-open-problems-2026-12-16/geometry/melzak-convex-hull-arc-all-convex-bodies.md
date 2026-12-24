# Melzak's shortest hull-generating arc: all convex bodies in \(\mathbb R^3\)

Let \(K\) be a compact convex body with nonempty interior in \(\mathbb R^3\), and let \(L_K(\varepsilon)\) be the infimum of lengths of simple rectifiable arcs whose convex hull lies within Hausdorff distance \(\varepsilon\) of \(K\). No inscribed-arc requirement is imposed. At an Alexandrov twice differentiable point of the boundary let \(k_1(x)\le k_2(x)\) be the nonnegative principal curvatures of its quadratic tangent graph. These are defined for surface-almost every point by the Busemann–Feller–Alexandrov theorem.

**Theorem.** For every such \(K\), the following limit exists and is finite:
\[
 \boxed{\displaystyle \lim_{\varepsilon\downarrow0}
      \sqrt\varepsilon\,L_K(\varepsilon)
   =\frac14\int_{\partial K}\sqrt{k_1(x)}\,d\mathcal H^2(x).}
 \tag{1}
\]
The value can be zero, for example for a polytope. This gives both clauses of [Melzak (1965), Problem (39), printed p. 572 / PDF p. 8](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/problems_connected_with_convexity.pdf#page=8), whose diameter-one normalization follows by scaling. It proves a leading term only. Strauss's earlier ball result as reported by Melzak is not new here: the integral gives \(\pi R^{3/2}\) for ball radius \(R\). Strauss’s displayed coefficient \(\pi\) therefore agrees in the unit-radius convention; a unit-diameter ball has coefficient \(\pi/(2\sqrt2)\).

The [smooth-body proof](melzak-convex-hull-arc-smooth-curvature-asymptotic.md) is a simpler standalone first part of the same result. [Croft–Falconer–Guy (1991), §A29](https://link.springer.com/book/10.1007/978-1-4612-0963-8) refer back to the old question from the related surface-covering problem. Relevant but different prior includes [Ghomi–Wenk (2024), Theorem 1.1](https://doi.org/10.1112/blms.13066) (sphere containment, no prescribed outer tolerance) and [Böröczky–Gomis–Tick](https://users.renyi.hu/~carlos/approxedge.pdf#page=1) (number of edges and volume error). Targeted searches by exact problem, Strauss, and Hausdorff arc-length/curvature variants did not find (1). The Alexandrov regularity, area formula and normal parametrization are classical; see [Bianchi–Colesanti–Pucci](https://flore.unifi.it/handle/2158/339702) and [Hug–Schneider](https://www.udg.edu/ca/portals/57/LluisSantalo/Altres%20publicacions/Hug_paper.pdf#page=7). The optimization and passage to the nonsmooth class below do not require singular curvature measures in (1).

## 1. Setup and regular target sets

Put \(M=\partial K\), \(dA=d\mathcal H^2|_M\), and write \(h_K\) for the support function. The path condition is \(\Gamma\subset K+\varepsilon B\) and \(h_\Gamma(u)\ge h_K(u)-\varepsilon\) for every unit \(u\). In particular, if \(x\in M\) has a unique outward unit normal \(n_x\), project any witnessing \(y\in\Gamma\) onto \(K\) by its 1-Lipschitz nearest projection \(P_K\), and write \(z=P_Ky\). Then
\[
 0\le (x-z)\cdot n_x\le 2\varepsilon .
 \tag{2}
\]
We may construct nonsimple rectifiable paths with a strict error margin and then approximate by simple polygonal arcs with arbitrarily small length increase and arbitrarily small trace Hausdorff error: take a fine chordal approximation, then perturb its finitely many vertices to distinct points with no three collinear and no four coplanar. Convex hulls do not increase the distance in this operation.

At an Alexandrov point \(x\) of a local convex graph use \(S_x\) for the positive shape operator on its tangent plane, extended by zero in the normal direction, and \(P_x\) for linear orthogonal projection onto that tangent plane. The top local graph has a quadratic expansion there, which in invariant notation gives, for \(p\in M\),
\[
 (x-p)\cdot n_x
 =\tfrac12\langle S_x P_x(p-x),P_x(p-x)\rangle+o_x(|p-x|^2).
 \tag{3}
\]
Indeed in any local signed graph the gap is the graph's second-order remainder divided by \(\sqrt{1+|\nabla f(x)|^2}\), and the tangent component is the graph differential applied to the parameter increment up to \(O_x(|p-x|^2)\). The boundary has finitely many local Lipschitz convex graph charts. By Alexandrov's theorem and the area formula these points have full surface measure.

The fields \(n_x,S_x\) can be chosen Borel on the regular set, using chart difference quotients. On compact subsets \(G\) of that set with arbitrarily small discarded surface measure, they are continuous and the error in (3) is uniform over \(x\in G\). This is Lusin plus Egorov: define the error modulus at radius \(r\) by the supremum of the normalized remainder in (3) over \(p\in M\), \(0<|p-x|<r\). The supremum can be taken over a fixed dense countable subset of \(M\), so it is measurable, and it tends to zero at each Alexandrov point. Apply Egorov to a sequence \(r\downarrow0\) and use surface-measure regularity. The same selection works on the measurable subset \(b\le k_1\le k_2\le B_0\) for any \(b>0\), \(B_0<\infty\).

## 2. Lower bound for arbitrary \(K\) without boundary smoothness

Fix such a compact \(G\) with \(k_1\ge b>0\). For \(x\in G\) and \(z\in K\) close to \(x\), move from \(z\) in direction \(n_x\) to the last point \(p\in K\) on that ray. The displacement is between zero and \((x-z)\cdot n_x\), so \(|p-x|\le2|z-x|\); thus \(p\in M\) is close to \(x\), with \(P_x(p-x)=P_x(z-x)\). By boundedness of \(S_x\) on \(G\) and uniform (3), \((x-p)\cdot n_x=O_G(|p-x|^2)\). This gives \(|p-x|^2\le(1+o(1))|P_x(p-x)|^2\), uniformly, so (3) implies
\[
 (x-z)\cdot n_x\ge \tfrac12(k_1(x)-\eta b)|P_x(z-x)|^2
\]
for any fixed \(\eta>0\) and \(z\) sufficiently close. Positive \(k_1\) makes \(x\) the sole support point with normal \(n_x\): otherwise a small segment in that support plane contradicts this inequality. Compactness of \(G\) and continuity of \(n_x\) now imply that all the witnesses \(z\) of (2) are uniformly close to their targets \(x\in G\). Combining the last display with the normal depth at most \(2\varepsilon\) gives
\[
 |z-x|\le (2+C\eta)\sqrt{\varepsilon/k_1(x)}
\]
for small \(\varepsilon\).

Split any admissible arc of length \(L\) into at most \(L/\delta+1\) subarcs of length at most \(\delta\), where \(\delta>0\) is fixed and small depending on \(G,\eta\). All targets in \(G\) witnessed by one piece lie within \(\delta+O_b(\sqrt\varepsilon)\) of a chosen witnessed target \(x_0\). Thus their curvatures \(\sqrt{k_1}\) are within a factor \(1+O(\eta)\) of \(\sqrt{k_1(x_0)}\), and their normals \(n_x\) have \(n_x\cdot n_{x_0}\ge1-\eta\). Orthogonal projection onto the plane perpendicular to \(n_{x_0}\) is injective on those targets: if two differ by a positive multiple of \(n_{x_0}\), the upper point violates the support inequality at the lower point. This projection has two-dimensional tangential Jacobian \(|n_x\cdot n_{x_0}|\), hence surface measure is at most \(1/(1-\eta)\) times area of the image, by the area formula. Witnessed target sets are Borel; the gap condition involving the compact subarc is closed on \(G\).

The projected targets are covered by the planar radius-\((2+C\eta)\sqrt{\varepsilon/k_1(x_0)}\) tube around the planar projection of the \(P_K\)-image of the subarc, whose length does not exceed the original subarc length \(\ell\). The elementary planar tube bound \(2r\ell+\pi r^2\) applies: each segment of a chordal approximation adds at most its rectangular area \(2r\) times the segment length beyond the common endpoint disk; take the uniform polygonal limit. Therefore the sum of the weighted target areas is bounded as follows:
\[
  \int_G\sqrt{k_1}\,dA
  \le4(1+C\eta)\sqrt\varepsilon\,L
      +C_G\varepsilon(L/\delta+1).
\]
Let \(\varepsilon\downarrow0\) after taking the infimum, and then let \(\eta\downarrow0\). Compact good subsets can approximate any curvature band \(b\le k_1\le k_2\le B_0\) in measure by §1; the integrand on a band is bounded. Exhausting the positive-curvature set by the bands proves the required lower bound, without assuming finiteness of the final integral.

## 3. The sharp upper bound on every \(C^{1,1}\) boundary

Now suppose \(M\) is \(C^{1,1}\), so its normal is Lipschitz and \(0\le k_1\le k_2\le B_0\) almost everywhere for a fixed finite \(B_0\). Let \(G\) be as in §1 with \(dA(M\setminus G)<\xi\). Fix \(b>0\) and \(0<\eta<1/20\). The small local rasters from the smooth proof are applied on \(G\), not on the whole surface. Here are the estimates including the exceptional targets.

Cover \(G\) by finitely many small patches centered at \(x_i\in G\) with tangent-plane graph charts. Choose the patch boundaries of area zero. For patches \(U_i\subset M\), make the pieces \(A_i=U_i\setminus\bigcup_{j<i}U_j\), using the full patches, not their intersections with \(G\). Their boundaries lie in the union of the patch boundaries, so the pieces and their plane projections have boundary of area zero; each patch has closure in a larger graph chart. Cover the closure of each projected piece by finitely many small lattice squares in that chart, with total area arbitrarily close to the projected piece's area. The parts of \(A_i\) outside \(G\) cost no more than the bounded-curvature \(O_{K,b}(\xi)\) term below. Squares are parallel to the principal directions of \(S_{x_i}\). Let \(k_i^*=\max(b,k_1(x_i))\). Continuity of \(S_x\) on \(G\), small slopes throughout the chart, and uniform (3) on \(G\) allow the following ordinary straight raster in the chart: run along the larger-curvature coordinate at \(x_i\), with line spacing at most
\[
 s_i=4(1-4\eta)\sqrt{\varepsilon/k_i^*}.
\]
The nearest line to any target \(x\in G\) in a covered square provides \(p\in M\) at the same larger-curvature coordinate. For small \(\varepsilon\) one has
\[
 |x-p|\le C_b\sqrt\varepsilon,\qquad
 (x-p)\cdot n_x\le\tfrac12 (1+\eta) k_i^*(s_i/2)^2.
 \tag{4}
\]
To see the coefficient, the graph coordinates differ by a single flatter-axis increment. Its graph differential at \(x\) is a tangent vector close to the original flat coordinate unit vector. Uniform (3) and the small slopes then bound the quadratic coefficient of this increment by \((1+\eta)k_i^*\), on choosing the patches small; errors in \(S\) may be required to be \(o(\eta b)\). This only uses the quadratic expansion at the target \(x\), not at the raster point \(p\).

Lift the raster point to \(y=p+(1-\eta)\varepsilon n_p\). Lipschitz normals give \(n_p\cdot n_x\ge1-\eta\) for sufficiently small \(\varepsilon\). Hence (4) gives \((x-y)\cdot n_x\le(1-2\eta)\varepsilon\). The raster length on a plane square \(Q\) is at most \(|Q|/s_i+O(\operatorname{perim}Q)\), with connectors staggered at alternate ends. The graph lift and outer shift multiply lengths by at most \((1+\eta)(1+O_K(\varepsilon))\). The lifts are contained in \(K+(1-\eta)\varepsilon B\), as are straight connectors. Fixed charts and squares contribute \(O(1)\) in connection lengths. Using \(\sqrt{k_i^*}\le(1+\eta)\sqrt{\max(b,k_1(x))}\) for \(x\in G\) in the piece, bounded curvature on all patches, and projected area no greater than surface area, the total multiplied by \(\sqrt\varepsilon\) is bounded in upper limit by
\[
 \frac{(1+\eta)^2}{4(1-4\eta)}
 \left(\int_M\sqrt{\max(b,k_1(x))}\,dA(x)+C_{K,b}\xi\right)
\]
plus an arbitrarily small square-cover error.

This same raster also covers all boundary targets \(x'\) within \(c\sqrt\varepsilon\) of \(G\), with inner support deficit at most \((1-\eta)\varepsilon\), for \(c=c(K,b,\eta)>0\). In fact if \(x\in G\) is the nearby point, then
\[
 (x'-y)\cdot n_{x'}-(x-y)\cdot n_x
 =(x'-x)\cdot n_{x'}+(x-y)\cdot(n_{x'}-n_x).
\]
The first term is \(O_K(|x'-x|^2)\) from \(C^{1,1}\) graph regularity, and the second is \(O_K(|x-y|\,|x'-x|)\), with \(|x-y|\le C_b\sqrt\varepsilon\) by (4) and the outer shift. Choose \(c\) so that the sum of these errors is at most \(\eta\varepsilon\).

For the remaining targets \(d(x',G)>c\sqrt\varepsilon\), take a maximal \(\rho\sqrt\varepsilon\)-separated subset, where \(0<\rho<c/2\) is fixed and small. Its \(N\) points have disjoint surface balls of radius \(\rho\sqrt\varepsilon/3\), contained in \(M\setminus G\), with area at least \(c_K\rho^2\varepsilon\) each by finite Lipschitz charts. Thus \(N\le C_{K,\rho}\xi/\varepsilon\); maximality implies every remaining point is within \(\rho\sqrt\varepsilon\) of a chosen sample. A sample used as a path point, without any outward shift, witnesses that target with gap at most \(C_K\rho^2\varepsilon\le(1-\eta)\varepsilon\), by the same quadratic \(C^{1,1}\) estimate. These samples can be joined by a polygonal path in \(K\) of length \(O_K(1+\sqrt N)\). For example assign them to finitely many Lipschitz surface charts; in each planar chart square sort the points strip by strip in \(\lceil\sqrt N\rceil\) horizontal strips, monotonically within each strip. The within-strip horizontal distances total \(O(\sqrt N)\), the vertical distances total \(O(N/\lceil\sqrt N\rceil)\), and the transitions between strips total \(O(\sqrt N)\). Connect the corresponding surface points by straight segments in \(K\), whose lengths are bounded by the chart Lipschitz constant times the planar distances. The finitely many interchart transitions cost \(O_K(1)\).

Combining all parts gives a path in \(K+(1-\eta)\varepsilon B\) with sufficiently large support in every direction: for a unit direction choose any boundary maximizer, whose exterior normal is that direction on a \(C^1\) boundary. There is a strict \(\eta\varepsilon\) margin for conversion to a simple arc. The extra multiplied length for the exceptional points is at most \(C_{K,b,\eta}\sqrt\xi+o(1)\); the constant is independent of \(G\). After \(\varepsilon\downarrow0\), take the cover-area error and \(\xi\) arbitrarily small at fixed \(b,\eta\), then take \(\eta\downarrow0\) and \(b\downarrow0\). This proves the upper bound on \(C^{1,1}\) boundaries.

## 4. Projection from parallel bodies and convergence of their curvature integrals

Write \(K_s=K+sB\) for \(s>0\). The Euclidean distance to \(K\) is \(C^1\) outside \(K\), with gradient \((y-P_Ky)/d(y,K)\); indeed the squared distance has derivative \(2(y-P_Ky)\) by the projection inequalities. The residual map \(I-P_K\) is 1-Lipschitz, also by those inequalities. Thus \(M_s=\partial K_s=\{d(y,K)=s\}\) is \(C^{1,1}\), with outward normal \(n_s(y)=(y-P_Ky)/s\) and almost-everywhere tangent shape derivative \(S_s\) with eigenvalues \(0\le a_1\le a_2\le 1/s\).

Projection gives an exact comparison of the approximation problems, with margin for simplicity. If an arc approximates \(K_s\) with tolerance \(e=(1-\eta)\varepsilon\), project it onto \(K_e\). Each point moves by at most \(s\) since it was in \(K_{s+e}\), and for each direction a former witness had height at least \(h_K+s-e\). Its projection has height at least \(h_K-e\). The new trace is in \(K_e\) and has no larger length. Keep the \(\eta\varepsilon\) margin to make it simple. Applying §3 at fixed \(s\), and then letting \(\eta\downarrow0\), proves
\[
 \limsup_{\varepsilon\downarrow0}\sqrt\varepsilon L_K(\varepsilon)
   \le \tfrac14\int_{M_s}\sqrt{a_1}\,dA_s .
 \tag{5}
\]

For \(t>0\) the map \(F_t(y)=y+(t-s)n_s(y)\) carries \(M_s\) bi-Lipschitzly onto \(M_t\), since the projection onto \(K\) is unchanged along each outward normal ray; the inverse is the corresponding map based at \(M_t\). The tangential derivative has eigenvalues \(1+(t-s)a_i>0\). The normal is unchanged by \(F_t\), so differentiating the normal identity at almost every \(y\), and using the area formula, gives
\[
 \int_{M_t}\sqrt{k_1^{(t)}}\,dA_t
  =\int_{M_s}\sqrt{a_1}\sqrt{1+(t-s)a_1}\,[1+(t-s)a_2]\,dA_s.
 \tag{6}
\]
Indeed the curvatures of \(M_t\) are \(a_i/[1+(t-s)a_i]\), in the same order, and its area Jacobian is the product of the two denominators. Bi-Lipschitzness permits differentiation on the intersection of both differentiability sets for every fixed \(t>0\). Formula (6) has a bounded integrand for \(0<t\le s\), and its limit integrand vanishes where \(a_2=1/s\).

To identify the limit without an unstated continuity assertion for curvature measures, use \(P=P_K|_{M_s}:M_s\to M\). It is Lipschitz with tangential Jacobian \(J=(1-sa_1)(1-sa_2)\). Almost every \(x\in M\) has a unique normal and therefore precisely one inverse image in \(M_s\), namely \(x+sn_x\). By the area formula, almost every \(y\) with \(J(y)>0\) maps to an Alexandrov point \(x=P(y)\). At a twice differentiable convex graph point, the outward normals of all nearby support points have first-order expansion with shape derivative \(S_x\). For completeness, if the graph's convex signed height is \(f\) and \(f(v)=f(0)+g\cdot v+\tfrac12v^T A v+o(|v|^2)\), bound any subgradient at \(v\) in each direction \(w\) by the two difference quotients with increments \(\pm\theta |v| w\). First let \(v\to0\), then \(\theta\to0\), to obtain \(g+Av+o(|v|)\) uniformly over its subgradients. Normalizing differentiably to unit normals gives the stated expansion in tangent coordinates.

Now differentiate \(n_s(y')\) at \(y\) using this expansion at \(x\) and the identity that \(n_s(y')\) is a supporting normal at \(P(y')\). The tangent planes at \(x\) and \(y\) agree as linear subspaces, so this yields \(S_s=S_x(I-sS_s)\) wherever \(J>0\) and both differentiabilities hold. In particular \(k_1(P(y))=a_1/(1-sa_1)\) there. The area formula, with multiplicity one at almost every \(x\), now gives
\[
 \int_M\sqrt{k_1}\,dA
 =\int_{M_s}\sqrt{a_1(1-sa_1)}(1-sa_2)\,dA_s .
 \tag{7}
\]
The integrand is taken as zero on \(J=0\), where \(a_2=1/s\). It is bounded, proving finiteness. The right side is exactly the limit in (6) as \(t\downarrow0\) by dominated convergence. Accordingly send \(s\downarrow0\) in (5) and combine with §2. This proves (1) for all convex bodies, including boundaries with flat parts, edges, and singular curvature.