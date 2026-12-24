# Melzak (1965), Problem 39: the curvature constant for smooth convex bodies

For a convex body \(K\subset\mathbb R^3\), let \(L_K(\varepsilon)\) be the infimum of lengths of simple rectifiable arcs \(\Gamma\) with \(d_H(\operatorname{conv}\Gamma,K)\le\varepsilon\). The arc is not required to lie inside \(K\).

**Theorem.** If \(\partial K\) is \(C^2\), allowing zero principal curvatures, then
\[
\lim_{\varepsilon\downarrow0}\sqrt{\varepsilon}\,L_K(\varepsilon)
 =\frac14\int_{\partial K}\sqrt{\kappa_{\min}(x)}\,dA(x).
\tag{1}
\]
Here \(\kappa_{\min}\) is the smaller of the two nonnegative principal curvatures. No uniqueness or asymptotic shape of a minimizing arc is asserted.

**Source and scope.** [Melzak, Problems connected with convexity (1965), Problem (39), printed p. 572](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/problems_connected_with_convexity.pdf#page=8) asks for precisely the arbitrary-body Hausdorff-tolerance asymptotic and a curvature integral, normalizing the diameter to one. There is no inscribed-arc restriction. Melzak credits E. Strauss with the ball leading term and a sharper remainder; (1) gives \(\pi R^{3/2}\) for a ball of radius \(R\), hence \(\pi\) for radius one. We do not claim a new result for the ball. [Croft–Falconer–Guy (1991), pp. 38–39](https://link.springer.com/book/10.1007/978-1-4612-0963-8) reprise the question as a related shortest-path problem. [Ghomi–Wenk (2024), Theorem 1.1](https://doi.org/10.1112/blms.13066) optimize the length of a closed curve whose hull *contains* a sphere without an outer-distance constraint, and [Böröczky–Gomis–Tick](https://users.renyi.hu/~carlos/approxedge.pdf#page=1) constrain the number of edges of an approximating polytope and use volume error, not the total length of a generating arc and the Hausdorff metric. Targeted searches by problem number, Strauss and these variants did not find (1) for general smooth bodies. This standalone proof concerns \(C^2\) bodies only.

## 1. Support tolerance and a planar tube inequality

Write \(h_K(u)=\max_{x\in K}x\cdot u\) for unit \(u\). The condition \(d_H(\operatorname{conv}\Gamma,K)\le\varepsilon\) is equivalent to
\[
\Gamma\subset K+\varepsilon B,\qquad
\text{for every unit }u\text{ there is }y\in\Gamma
\text{ with }y\cdot u\ge h_K(u)-\varepsilon.
\tag{2}
\]
Here \(B\) is the closed unit ball; the equivalence is immediate from the support functions of the two convex sets. If \(P_K\) denotes nearest projection onto the closed convex body, it is 1-Lipschitz. For \(x\in\partial K\) with outward normal \(n_x\), any witness \(y\) for \(u=n_x\) in (2) has projected point \(z=P_K(y)\) satisfying
\[
0\le (x-z)\cdot n_x\le2\varepsilon.
\tag{3}
\]
Thus the available contact depth in the lower bound is \(2\varepsilon\), not \(\varepsilon\). The upper construction uses virtually all of both sides of the tolerance in (2) by putting its surface curves on an outer parallel body.

For the trace \(P\) of a planar rectifiable path of length \(\ell\), the area of its radius-\(r\) neighborhood is at most \(2r\ell+\pi r^2\). For a polygonal path, start with the first endpoint disk; adjoining the capsule of each successive segment adds at most \(2r\) times its length, because the previous union already contains the disk at the common endpoint. Approximation by chordal paths of no greater length, enlarging the tube radius by the uniform approximation error and then letting that error vanish, proves the same inequality for rectifiable paths.

## 2. Lower bound: weighted coverage by short pieces of the projected arc

Write \(M=\partial K\) and \(k(x)=\kappa_{\min}(x)\). Fix \(b>0\) and \(G=\{x\in M:k(x)\ge b\}\), a compact set. If it is empty this lower bound is vacuous. Fix \(0<\eta<1/20\). Uniform Taylor expansion of the local boundary graphs in tangent coordinates gives, for all \(x\in G\) and \(z\in K\) sufficiently close to \(x\),
\[
 (x-z)\cdot n_x\ \ge\ \tfrac12(k(x)-\eta b)
       |\operatorname{proj}_{T_xM}(z-x)|^2.
\tag{4}
\]
Indeed the graph height above the tangent plane has quadratic term minus the second fundamental form divided by two, and \(K\) is on the inner side of that graph. Each \(x\in G\) is the only support point with normal \(n_x\): a second one would put a segment in the tangent support plane contradicting (4) near \(x\). By compactness of \(G\) and continuity of its normals, a point \(z\in K\) with support gap at most \(2\varepsilon\) is uniformly close to \(x\) for small \(\varepsilon\) (the gap has a positive minimum for \(|z-x|\) bounded below). Then (3)–(4) imply
\[
 |z-x|\le (2+C\eta)\sqrt{\varepsilon/k(x)}
 \quad(x\in G),
\tag{5}
\]
uniformly as \(\varepsilon\downarrow0\): the normal component is at most \(2\varepsilon\) and the tangent component has the bound from (4).

Split a candidate arc of length \(L\) into subarcs of length at most \(\delta\), using at most \(L/\delta+1\) pieces; \(\delta>0\) is fixed and sufficiently small depending on \(K,b,\eta\). For a piece which witnesses some target \(x_0\in G\), all the targets \(x\in G\) witnessed by that piece are within \(\delta+O_b(\sqrt\varepsilon)\) of \(x_0\), by (5) and the nonexpansiveness of \(P_K\). The piecewise target set is measurable (it is the projection of a closed incidence condition between compact parameter sets). On this neighborhood the boundary is a graph over \(T_{x_0}M\) with area Jacobian at most \(1+\eta\), and \(\sqrt{k(x)}/\sqrt{k(x_0)}\) lies between \(1-\eta\) and \(1+\eta\), by choosing \(\delta\) small. By (5) every witnessed target's orthogonal plane projection is in the tube of radius \((2+C\eta)\sqrt{\varepsilon/k(x_0)}\) around the plane projection of the \(P_K\)-image of the subarc. That planar path has length no greater than the subarc length \(\ell\). The weighted surface area witnessed by this piece is consequently bounded by
\[
4(1+C\eta)\sqrt\varepsilon\,\ell+C_b\varepsilon.
\]
All of \(G\) is witnessed under (2). Summation gives
\[
\int_G\sqrt{k}\,dA
\le 4(1+C\eta)\sqrt\varepsilon L+C_b\varepsilon(L/\delta+1).
\]
Take the infimum, then the lower limit as \(\varepsilon\downarrow0\), then \(\eta\downarrow0\) and \(b\downarrow0\). This proves the lower bound of (1), including arbitrary excursions of the original path.

## 3. Upper bound: exact-width local rasters

Fix \(0<\eta<1/20\) and \(b>0\). Cover \(M\) by finitely many small open surface patches with closures in tangent-plane graph charts. Choose the patch boundaries of area zero (e.g. ambient ball radii from the full-measure set with this property), and assign overlaps to the first patch. The resulting pieces \(A_i\) are disjoint, have boundaries of area zero, and their orthogonal projections to their chart planes have boundaries of planar measure zero. Each chart is based at a point \(x_i\), with tangent plane and two orthonormal principal directions there; chart slope at most \(\eta\) is arranged by shrinking. Put \(k_i^*=\max(b,k(x_i))\). Require the ambient second fundamental forms, extended by zero on their normal lines, to differ by at most \(c\eta b\) from their value at \(x_i\) throughout the chart, and take the charts so small that \(|k(x)-k(x_i)|\le\eta b\) there. These choices are possible by uniform continuity. The slope can be made smaller if necessary, depending on \(b\) and the global curvature bound, so that the second fundamental form of the chart-coordinate vector along the flatter axis at \(x_i\), transported to each tangent plane by the chart differential, is at most \((1+\eta/2)k_i^*\).

In the chart plane cover the closure of each projected piece by finitely many squares with sides parallel to the chosen principal directions, contained in the chart domain. Their interiors can be disjoint within the chart and total area arbitrarily close from above to that of the projected piece: use the small lattice squares meeting the closure, whose boundary has area zero. Fix these covers before letting \(\varepsilon\downarrow0\). In each square draw parallel lines along the more curved direction, spaced at most
\[
s_i=4(1-4\eta)\sqrt{\varepsilon/k_i^*}.
\]
Use midlines of equal strips with the number of strips equal to the ceiling of the square width divided by \(s_i\). Join consecutive segments alternately at their ends. This planar path has length at most \(|Q|/s_i+O(\operatorname{perim} Q)\) for its square \(Q\). Each projected target has a point on a line at the same more-curved coordinate, differing by at most \(s_i/2\) along the flatter coordinate.

Lift the raster by the chart map to \(M\), then take each point \(p\) to \(y=p+(1-\eta)\varepsilon n_p\). The length multiplier is at most \((1+\eta)(1+O_K(\varepsilon))\); the normals are Lipschitz, and the graph maps have small slope. For a target \(x\) and its raster point \(p\), the Taylor expansion of the chart graph at \(x\) along that single flat coordinate, uniformly for small \(\varepsilon\), gives
\[
(x-p)\cdot n_x\le\tfrac12(1+\eta) k_i^*(s_i/2)^2
       =2(1+\eta)(1-4\eta)^2\varepsilon .
\]
Here the graph's second derivative in the chosen coordinate divided by the normalizing slope factor is the second fundamental form on the chart-coordinate tangent vector. The additional \(\eta/2\) in the quadratic coefficient absorbs the uniform Taylor error. Since \(n_p\cdot n_x\ge1-\eta\) for small \(\varepsilon\), it follows that \((x-y)\cdot n_x\le(1-\eta)\varepsilon\). Every unit support direction is the normal of at least one boundary target, so the lifted rasters give all the inner support inequalities, regardless of whether flat faces occur. All lifted points lie in \(K+(1-\eta)\varepsilon B\), and finitely many straight connectors between raster subpaths stay in that convex enlargement and cost \(O(1)\) for the fixed covers.

This constructs a rectifiable path with hull error at most \((1-\eta)\varepsilon\). A path may be replaced by a simple polygonal arc with arbitrarily small Hausdorff change and arbitrarily small length increase: first approximate it uniformly by chordal interpolation, then perturb its finitely many vertices in \(\mathbb R^3\) to distinct points with no three collinear or four coplanar. Nonadjacent segments do not meet, and adjacent ones meet only at the common endpoint. Convexification does not increase Hausdorff distance, so choose the perturbation within the reserved \(\eta\varepsilon\) margin.

On the piece \(A_i\), \(\sqrt{k_i^*}\le(1+\eta)\sqrt{\max(b,k(x))}\), and projected area is no larger than surface area. These length bounds, after multiplying by \(\sqrt\varepsilon\) and letting \(\varepsilon\downarrow0\), bound the upper limit of \(L_K(\varepsilon)\sqrt\varepsilon\) by
\[
\frac{(1+\eta)^2}{4(1-4\eta)}
   \int_M \sqrt{\max(b,k(x))}\,dA(x)
\]
plus an arbitrarily small area-cover error. Discard that error and let \(\eta\downarrow0\) and \(b\downarrow0\). This proves the upper bound and completes (1).