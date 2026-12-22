# A circular cone has polynomial upward hull fluctuations beyond the Gaussian scale

Fix \(d\ge3\), and sample uniformly in the one fixed right circular cone
\[
 K=\{(x,z)\in\mathbb R^{d-1}\times\mathbb R:0\le z\le1,\ |x|\le z\}.
\]
Let \(V_n\) denote the hull volume of \(n\) independent samples or of a Poisson sample of mean \(n\). Write \(Z_n=(V_n-\mathbb EV_n)/\sqrt{\operatorname{Var}V_n}\), \(h=n^{-2/d}\), and \(m=nh\). Then in both models
\[
 \operatorname{Var}V_n\asymp_d n^{-1-2/d},\qquad
 \boxed{\quad \mathbb P(Z_n\ge c_d u)
 \ \ge\ c_d n^{-1/d}u^{-2(d-1)/(d-2)}
 \qquad(C_d\le u\le\sqrt m) .\quad}                               \tag{1}
\]
In particular a normalized fluctuation of size \(c_d\sqrt m\) occurs with probability at least \(c_d/n\). For every real \(p>2d/(d-2)\), the absolute standardized \(p\)-th moment diverges at least as \(n^{p(d-2)/(2d)-1}\). At the endpoint \(p=2d/(d-2)\) these powers are not uniformly integrable. With the [existing general-body volume CLT](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/random-convex-hulls/r551-random-hull-mixed-gaussian/LOG-CONCAVE.md), the endpoint moment has liminf strictly above the Gaussian \(p\)-th absolute moment. Also
\[
 d_{\mathrm K}(\mathcal L(Z_n),N(0,1))
 \gtrsim_d n^{-1/d}(\log n)^{-(d-1)/(d-2)},                          \tag{2}
\]
so the classical inverse-square-root effective-count rate \(O(m^{-1/2})\) cannot hold for all fixed convex containers in dimensions \(d\ge5\).

For an independent uniform insertion point, the number \(J_n\) of visible vertices, or the number of visible facets, satisfies
\[
  \mathbb E J_n^p\gtrsim_{d,p} n^{-2+p(d-2)/d},\qquad p>0.          \tag{3}
\]
Thus the smooth-body upper order \(O(w_K(1/n))\) for these insertion moments fails on a fixed convex body for \(p>2(d-1)/(d-2)\). These are lower-tail obstructions to Gaussian-type estimates on the *upper* side of the volume fluctuation; no matching upper curve or claim of sharpness of the failure thresholds is made.

**Context.** [Vu, *Sharp concentration of random polytopes*, GAFA 15 (2005), pp.1285, 1294, 1311–12](https://www.researchgate.net/publication/225714680_Sharp_concentration_of_random_polytopes) asks about higher centered moments and proves the correct Gaussian upper scale for smooth \(K\) in Corollary 2.9. Corollaries 8.3–8.4 use his smooth-body insertion argument to control all visible-face moments by the wet part. We disprove extending these conclusions to arbitrary convex bodies, not the printed smooth results or the separate expectation-monotonicity question. Recent [Pafis, Theorem 1.2 and Proposition 6.5](https://arxiv.org/pdf/2612.01179#page=3) concern raw moments of missing probability and face counts, not the centered standardized moments here. Focused searches and the campaign index did not locate this volume or insertion obstruction.

## 1. Cone wet-volume and the standard deviation

Use normalized uniform probability on \(K\) when measuring depths; fixed volume factors do not affect comparisons. Its wet part satisfies \(w_K(t)\asymp_d t^{2/d}\). Here is a direct upper bound. At \((x,z)\in K\) put \(\rho=|x|\), \(\delta=z-\rho\) and orient a horizontal radial axis along \(x\) (arbitrary when \(x=0\)). Write displacement coordinates \((b,y,a)\) for horizontal radial, horizontal tangential, and vertical respectively. The full Macbeath region contains the box
\[
 |a|\le c\min(z,1-z),\qquad |b-a|\le c\delta,\qquad
 |y|\le c\sqrt{z\delta}.
\]
Indeed \(z\pm a-(\rho\pm b)=\delta\mp(b-a)\) and \(z\pm a+(\rho\pm b)\gtrsim z\); multiplying shows \((\rho\pm b)^2+|y|^2\le(z\pm a)^2\) if \(c\) is small. Vertical coordinates stay in \([0,1]\). A cap through a Macbeath center contains at least half the symmetric region, so normalized depth is at least
\[
 c_d\min(z,1-z)\,z^{(d-2)/2}\delta^{d/2}.
\]
Integrate the possible \(\delta\) from this inequality with radial density bounded by \(C_d z^{d-2}\). The wet volume is bounded by
\[
 C_d t^{2/d}\int_0^1
 z^{d-2-(d-2)/d}\min(z,1-z)^{-2/d}\,dz
 \lesssim_d t^{2/d}.
\]
The exponents near zero and one are \(d-3\) and \(-2/d\), both integrable for \(d\ge3\).

For the lower bound, fix \(u\in S^{d-2}\) in the horizontal space and use the planar cap \(z-u\cdot x\le h\). In the affine coordinates
\[
 w=(z-u\cdot x)/h,\qquad b=\operatorname{proj}_{u^\perp}x/\sqrt h,\qquad z=z,
\]
the cone inequalities read \(0\le z\le1\), \(w\ge0\), \(|b|^2\le2zw-hw^2\); the volume element is \(h^{d/2}\,dz\,dw\,db\). Thus the cap has volume \(O_d(h^{d/2})\), and it contains a box of volume \(\gtrsim_d h^{d/2}\) where \(z\) and \(w\) lie in fixed subintervals of \((0,1)\) bounded away from zero and \(|b|\) is small. All points of that box have horizontal direction within \(C_d\sqrt h\) of \(u\). A sphere packing gives \(\asymp_d h^{-(d-2)/2}\) disjoint such boxes inside caps of this size. Taking \(h\) a sufficiently small dimensional multiple of \(t^{2/d}\) gives the claimed lower bound. Now the [uniform Bárány–Reitzner wet-variance theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md), applied after homothetic volume normalization, gives the variance stated in (1). In particular \(\sqrt{\operatorname{Var} V_n}\asymp_d\sqrt m/n\) in both models.

## 2. What one low, lateral sample changes

Fix \(\epsilon>0\) small and let
\[
 A_R=\{(x,z)\in K:R\le z\le2R,\ z-|x|\le\epsilon h\},\qquad
 h\le R\le c_0\sqrt h,
\]
where \(c_0>0\) will be chosen small. The uniform probability of \(A_R\) is \(\asymp_d hR^{d-1}\), by the annulus thickness in each horizontal slice. Fix any \(X\in A_R\). If the horizontal direction \(u\) is within spherical distance \(\epsilon\sqrt{h/R}\) of the direction of \(X\), in the affine chart at \(u\) above the added point has \(w\le\epsilon+2\epsilon^2\), \(z\le2R\), and \(|b|\le 2\epsilon\sqrt R\). Thus \(w\) is small and the other coordinates tend uniformly to zero. A separated packing of this angular window, with spacing \(L_d\sqrt h\) for a sufficiently large fixed \(L_d\), yields
\[
  M_R\asymp_d R^{-(d-2)/2}
\]
directions. The count follows from the uniform small-ball volume comparison for \(S^{d-2}\); throughout the range of \(R\) the window radius divided by the spacing tends uniformly to infinity. The packing may be chosen separately for each \(X\): all lower bounds below are for geometric events with a well-defined measurable value, and hold pointwise conditional on any \(X\in A_R\).

In the rescaled chart for each direction choose \(d\) fixed centers at \(w=2\) spanning a \((d-1)\)-simplex in the variables \((z,b)\) in a small box contained in \(0.4<z<0.7,\ |b|<1/8\). Take tiny disjoint open neighborhoods of these centers, with closures contained in the interior of the rescaled cone for all small \(h\). They may be chosen such that arbitrary points \(Y_i\) in the neighborhoods span a plane
\[
 w=a+\alpha z+\beta\cdot b,\qquad |a-2|+|\alpha|+|\beta|<1/10.
\]
The halfspace on the low-\(w\) side, intersected with \(K\), is contained in the cap \(w\le6\): from \(|b|\le\sqrt{2w}\) and \(z\le1\), any point on that side has \(w\le2.2+0.1\sqrt{2w}\). The chosen neighborhoods have physical volume \(\asymp_d h^{d/2}=1/n\) each and are disjoint from \(A_R\) (their vertical coordinates are bounded away from zero).

Call a direction good for the old sample when there is exactly one sample in each of the \(d\) neighborhoods and no other sample in \(w\le6\), with at least one sample outside \(w\le6\). The latter condition makes the hull full dimensional almost surely. The event has probability at least a constant \(p_d>0\), both for \(n-1\) or \(n\) independent uniform points and for Poisson mean \(n\), and also when restricted to having no old points in \(A_R\). This is the multinomial or independent Poisson formula: the neighborhoods keep their \(\asymp_d 1/n\) probabilities or masses, and the total forbidden cap has probability or normalized mass \(O_d(1/n)\), even after deleting \(A_R\). Conditioned on having no old points in \(A_R\), a Poisson process has the original intensity outside \(A_R\). At a good direction the \(d\) selected points are an exposed facet of the old hull, visible from \(X\); the old hull is on the other side of their supporting plane. Away from the plane the simplex joining this facet to \(X\) is in the addition to the hull.

In each such simplex retain only the points \((1-\lambda)X+\lambda Y\) with \(1/4\le\lambda\le1/3\), \(Y\) in the chosen facet. The rescaled simplex has volume bounded below by a positive constant, by the nondegenerate base and the uniformly separated \(w\) of \(X\). The retained fraction of its volume is \((1/3)^d-(1/4)^d\), so the retained piece has physical volume \(\gtrsim_d 1/n\). It has height bounded away from zero, bounded rescaled \(w,b\), and hence horizontal unit direction within \(C_d\sqrt h\) of the packing direction. Choosing \(L_d>2C_d\) ensures disjoint retained pieces for distinct good directions. The original chosen point neighborhoods of distinct directions are disjoint for the same directional reason, enlarging \(L_d\) once if needed, so their visible facets and vertices are distinct as well.

Conditional on \(X\), the number of good directions is bounded by \(M_R\) and has expectation at least \(p_d M_R\). Therefore it is at least \(p_d M_R/2\) with probability at least \(p_d/2\). No independence of overlapping caps is needed. This proves that insertion adds at least \(c_d n^{-1}R^{-(d-2)/2}\) of volume with conditional probability at least \(c_d\), also for an old sample conditioned to contain no points in \(A_R\). It proves (3) directly for an independent uniform insertion using \(R=h\), where \(\mathbb P(X\in A_h)\asymp h^d=n^{-2}\) and the number of distinct visible facets and vertices is at least \(c_d m\) with conditional probability bounded below.

## 3. Turn the insertion into an actual centered tail event

Let \(E_R\) be the event of exactly one point of the sample in \(A_R\). Uniformly for \(h\le R\le c_0\sqrt h\), its probability is comparable to \(nhR^{d-1}\): this follows from the binomial or Poisson formula, since \(nhR^{d-1}\lesssim_d n^{-1/d}\). Given this event the one point has the normalized uniform law in \(A_R\) and is independent of the outside sample. In the fixed-count model the latter has the law of \(n-1\) independent uniform points conditional on none in \(A_R\), up to a relabeling irrelevant to the hull. In the Poisson model it has the law of the unconditioned Poisson sample of mean \(n\) conditioned on none in \(A_R\).

In either case the total variation error from dropping that no-point conditioning is at most \(C_d nhR^{d-1}=O_d(n^{-1/d})\). For the fixed count the change from the mean volume at \(n-1\) points to the mean at \(n\) is \(O_d(1/n)\) on this same cone. To see it, any point in a deterministic \(n\)-point hull has at most \(d+1\) indispensable sample points, by taking a Carathéodory subset. Integrate over the hull and average uniformly over the deleted point, then take expectations. In the Poisson case there is no mean change in the unconditioned comparison.

Write \(g_R=c_d n^{-1}R^{-(d-2)/2}\) for the gain lower bound from §2. By §1 and Chebyshev, the old hull volume is below \(\mathbb E V_n-g_R/2\) with conditional probability at most \(C_d(R/\sqrt h)^{d-2}+o(1)\), uniformly in \(R\). Here \(\operatorname{Var}V_{n-1}\asymp_d h/n\) as well, and \(1/n=o(g_R)\) uniformly. Choose \(c_0\) so small that this probability is less than half the gain probability from §2, for all large \(n\). The gain and old-hull size then jointly succeed with conditional probability at least a dimensional constant by the union bound. Hence
\[
 \mathbb P\{V_n-\mathbb EV_n\ge c_d n^{-1}R^{-(d-2)/2}\}
 \ \gtrsim_d nhR^{d-1}\qquad(h\le R\le c_0\sqrt h).
\]
Choose \(R=\sqrt h\,u^{-2/(d-2)}\) and use \(\sqrt{\operatorname{Var}V_n}\asymp_d\sqrt m/n\). This is exactly (1), with the upper limit \(\sqrt m=h^{-(d-2)/4}\). In (1) take \(u=A_d\sqrt{\log n}\) with a large fixed \(A_d\); the usual normal upper tail is \(o(n^{-1/d}(\log n)^{-(d-1)/(d-2)})\), proving (2). The far endpoint \(u=\sqrt m\) proves the moment divergence and failure of uniform integrability at the stated powers. For the strict Gaussian moment liminf at the endpoint, the existing volume CLT gives convergence of every fixed bounded continuous truncation of \(|Z_n|^p\); the escaping event contributes a further positive constant to the untruncated expectation, uniformly for large \(n\). Let the truncation level tend to infinity after taking the liminf.
