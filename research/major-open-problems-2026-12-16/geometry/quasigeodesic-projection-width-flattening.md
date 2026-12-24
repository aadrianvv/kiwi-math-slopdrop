# A projection-width bound for simple convex-surface quasigeodesics

**Exact scope.** For a full-dimensional compact convex body \(K\subset\mathbb R^3\), write
\[
w_K(u)=h_K(u)+h_K(-u),\qquad
W_2(K)=\max_{\dim H=2}\min_{u\in S(H)}w_K(u).
\]
Every rectifiable simple closed quasigeodesic \(\Gamma\) on the intrinsic convex surface \(S=\partial K\) satisfies \(\ell(\Gamma)\ge 2W_2(K)\). Inequality is strict if \(K\) is strictly convex. The weak bound also holds for the doubled surface of a compact planar convex body \(P\) with interior, with \(W_2\) replaced by its planar minimum width \(w(P)\).

Consequently if full-dimensional smooth strictly convex \(K_i\) tend in Hausdorff distance to such a planar \(P\), the length of a shortest nontrivial closed geodesic tends to \(2w(P)\), without a symmetry or prescribed flattening assumption. Here smooth is safely taken to mean \(C^\infty\); the use of Calabi–Cao requires a \(C^3\) Riemannian surface. The optimal universal multiplier in the projection-width lower bound is therefore \(2\). General nonsmooth bounds are for simple Jordan quasigeodesics, not all immersed geodesics.

## 1. Known level comparison and new antipodal-loop bound

Use the intrinsic length metric on \(S\) and the two closed Jordan sides \(D_\pm\). Ieiri–Itoh–Vîlcu, *Quasigeodesics and farthest points on convex surfaces*, Theorem 1, Corollary 2 and the remarks following Theorem 2 ([author PDF](https://www.imar.ro/~purice/Inst/2013/CVilcu/Vilcu_Adv_Geom_3.pdf), PDF pp.8–11, DOI 10.1515/ADVGEOM.2011.033), give exactly the prior needed here: each side is relatively convex in its length metric, and, for equal-distance points on one side, distance in that side is at most the distance in that side between their nearest boundary projections. The latter distance is at most the shorter of the two boundary arclengths between projections. The authors explicitly use the resulting bound \(\ell(\Gamma)/2\) for equal-distance pairs in the proof of their Theorem 2, PDF pp.9–10. This includes convex surfaces given by doubles of planar convex bodies (definition in their introduction).

Define \(s:S\to\mathbb R\) by signed \(d_S(\,\cdot\,,\Gamma)\) with opposite signs on the two sides and zero on \(\Gamma\). It is continuous by Jordan separation and continuity of distance; unsigned intrinsic distance in either side to its boundary is the same as ambient distance to \(\Gamma\), by taking a shortest path to \(\Gamma\) only up to its first hit. Same nonzero values of \(s\) are on the same side and thus lie at mutual intrinsic distance at most \(\ell(\Gamma)/2\) by the prior comparison. For value zero use the two boundary arcs directly.

For *every* continuous comparison loop \(q:S^1\to S\) the continuous odd function \(s(q(u))-s(q(-u))\) has a zero. Hence
\[
\ell(\Gamma)\ge 2\min_{u\in S^1} d_S(q(u),q(-u)). \tag{1}
\]
No regularity, embeddedness or antipodal symmetry of the comparison loop is assumed. This is the new use of the comparison theorem, not a claim that the distance-level comparison is novel.

## 2. Support-point loops

Fix a plane of directions \(H\), and put \(R=\max_{x\in K}|x|\) (any fixed origin is allowed). For \(u\in S(H)\) let \(x_\varepsilon(u)\) uniquely maximize
\[
u\cdot x-\varepsilon |x|^2\quad (x\in K),\qquad 0<2\varepsilon R<1.
\]
Strict concavity on the compact convex body gives uniqueness, and compactness/uniqueness give continuity in \(u\). An interior maximizer would satisfy \(u=2\varepsilon x\) and is impossible. Comparing the value to a support maximizer gives \(u\cdot x_\varepsilon(u)\ge h_K(u)-\varepsilon R^2\); apply the same estimate at \(-u\). Consequently
\[
d_S(x_\varepsilon(u),x_\varepsilon(-u))
 \ge |x_\varepsilon(u)-x_\varepsilon(-u)|
 \ge w_K(u)-2\varepsilon R^2.
\]
Apply (1), let \(\varepsilon\downarrow0\), and maximize over \(H\). The maximum is attained by compactness of the Grassmannian and continuity of minimum width under a rotating orthonormal frame. For strictly convex full-dimensional \(K\) use the unique exact support point \(x(u)\), which is also continuous. For every \(u\), the two support points are distinct. Their intrinsic distance is strictly larger than their Euclidean chord length, since a length-realizing path of chord length would be the entire straight segment on the surface, contrary to strict convexity. Take the particular signed-distance antipodal pair from (1) for a maximizing plane to obtain strictness.

For planar \(P\) use the same maximizer in its affine plane with \(u\) tangent to the plane and choose the origin in the plane. The point lies on \(\partial P\), canonically a loop in the seam of the double. Projection of the double to \(P\) is 1-Lipschitz for intrinsic lengths, so the entire lower-bound proof works unchanged.

In the polygon case this gives a short rigorous lower proof of the already published O'Rourke–Vîlcu shortest-simple-quasigeodesic result (*Reshaping Convex Polyhedra*, 2024, Lemma 17.7; [earlier author PDF](https://www.science.smith.edu/~jorourke/Papers/Reshaping.pdf), p.234, lemma numbered 17.6 there). It does not classify closed geodesics as doubled chords. The matching upper is the explicit width-chord construction in their preceding lemmas; no novelty is claimed in that special equality. The lower bound here does not need that construction.

## 3. Sharp Hausdorff flattening

Let \(\varepsilon=d_H(K,P)\) for a smooth strictly convex full-dimensional body \(K\), with \(P\) in the affine plane parallel to \(H_0\). Direction widths change by at most \(2\varepsilon\). The lower bound, combined with [Calabi–Cao, Theorem D](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-36/issue-3/Simple-closed-geodesics-on-convex-surfaces/10.4310/jdg/1214453180.pdf), which makes every shortest nontrivial closed geodesic simple on a \(C^3\) nonnegatively curved two-sphere, gives \(L_{\min}(K)\ge2w(P)-4\varepsilon\).

Choose \(u\in S(H_0)\) achieving \(w(P)\), \(v\in S(H_0)\) perpendicular to it and \(e\perp H_0\) unit. The parallel plane sections \(x\cdot v=t\) sweep \(\partial K\) from point to point. At all intermediate heights their boundary is a smooth embedded convex curve: the only critical heights on a smooth strictly convex body are the unique supporting extrema. Flow along the normalized gradient of the height parametrizes intermediate circles continuously, and their diameters tend to zero at the endpoints by compactness and uniqueness of the support points. Their arclengths also tend to zero by planar convex perimeter versus diameter, so the arclength parametrized sweepout has the usual continuous bounded-energy loop-space representatives if desired. This is a degree-one sphere sweepout. Each section lies in the rectangle in the \(u,e\) coordinates of side lengths \(w_K(u)\le w(P)+2\varepsilon\) and \(w_K(e)\le2\varepsilon\); by planar convex perimeter monotonicity every section length is \(\le2w(P)+8\varepsilon\). By the classical Birkhoff sweepout inequality (e.g. [Dibble–Hoisington, Introduction and the sweepout definition](https://arxiv.org/html/2606.04112v1), and its references to Birkhoff/Croke), \(L_{\min}(K)\) is at most this maximum. The desired convergence follows, with the displayed explicit error bounds. The result also forces the Birkhoff width to the same limit, since it is between \(L_{\min}\) and the slice upper bound.

## 4. Priority and boundaries

The result for an already doubled polygon is expressly not new. Ieiri–Itoh–Vîlcu already have the equal-height comparison used in §1; §1–2 combine it with a support loop to get a different lower invariant. Itoh–Vîlcu 2006 [Corollary 2.5](https://numdam.org/item/10.1016/j.crma.2006.06.020.pdf) is an area/intrinsic-diameter bound, and [Croke 1982 Theorem 1.5](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-17/issue-4/Poincar%C3%A9s-problem-and-the-length-of-the-shortest-closed-geodesic/10.4310/jdg/1214437488.pdf) uses the three-dimensional inradius, which tends to zero in flattening. [Croke 1988 §6](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-27/issue-1/Area-and-the-length-of-the-shortest-closed-geodesic/10.4310/jdg/1214441646.pdf) treats a sharp upper-bound problem and singles out the doubled equilateral triangle. Dibble–Hoisington 2026 Theorems 1.1–1.2 bound shortest length and Birkhoff width **above** through mean width/mean curvature; their Lemma 4.4–4.5 continuity depends on positive inradii and does not apply at a planar body. Garza-Hume–Padilla 2003 [p.2](https://emis.de/ft/2366#page=2) explicitly motivate their different Allen–Cahn theorem by the analogy with a flattening convex surface and call the shortest normal chord its expected geodesic limit; the displayed quantitative Hausdorff statement for arbitrary smooth convex flattenings is not shown there. No targeted exact source for either \(2W_2\) or the full arbitrary Hausdorff flattening theorem located yet. No conclusion asserted about actual limiting images of geodesics, higher-dimensional geodesics, or shortest immersed quasigeodesics of an arbitrary nonsmooth convex surface.
