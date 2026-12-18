# A convex surface whose intrinsic endpoints have dimension one

Research proof, 18 December 2026. Awaiting independent review; not externally refereed.

**Question and result.** [Alain Rivière, *Hausdorff Dimension of the Set of Endpoints of Typical Convex Surfaces*, J. Convex Anal. 22 (2015), Question 1.3](https://journalofconvexanalysis.com/articles/jca22026/) asks for a convex body whose intrinsic endpoint set has positive \(\mathcal H^{d/3}\)-measure, where the boundary has dimension \(d\). His [2017 author slides, pp. 16–17](https://imar.ro/CFM/Riviere.pdf#page=16), also ask whether the Hausdorff dimension can exceed the then-known typical lower bound \(\max(d/3,d-2)\), emphasizing the measure question for \(d=2\). Here an intrinsic endpoint means a point not in the relative interior of any length-minimizing segment on the surface.

**Theorem.** There is an explicit three-dimensional convex body with interior whose intrinsic endpoint set has Hausdorff dimension exactly \(1\). In particular its \(\mathcal H^{2/3}\)-measure is infinite. The body is a genuine solid pyramid with a nonpolygonal base. No smoothness of the entire surface or assertion about typical bodies is made.

## 1. A base curve with large one-sided inward departure

Choose pairwise disjoint nonempty intervals inside \((0,1)\), and in the \(j\)-th interval take an affinely rescaled two-branch middle-gap Cantor probability \(\mu_j\) of similarity dimension \(\beta_j\uparrow1\), \(0<\beta_j<1\). Let \(\mu\) be a convex mixture giving positive weights to Lebesgue measure and to every \(\mu_j\). Set \(\theta(s)=\pi\mu([0,s])\) for \(0\le s\le1\) and extend by \(\theta(s+1)=\theta(s)+\pi\) over a period of length \(2\). Integrate the unit tangent \(e(s)=(\cos\theta(s),\sin\theta(s))\) to obtain a closed unit-speed \(C^1\) curve \(b(s)\), since \(e(s+1)=-e(s)\). This is the boundary of a strictly convex planar body \(D\): relative to the inward normal \(\nu(s_0)=J e(s_0)\), with \(J\) counterclockwise rotation through \(\pi/2\), the inward displacement from \(b(s_0)\) increases strictly over the first half-period after \(s_0\) and decreases strictly to zero over the second (differentiate it to obtain \(\sin(\theta(s)-\theta(s_0))\)). Thus every tangent supports only at its reference point, and the normal makes one full turn. Translate so \(0\in\operatorname{int}D\).

Let \(E\) be the union of the Cantor supports in the first half-period. Each \(s_0\in E\) has a sequence of signed \(t\to0\) along which, writing
\[
       F_b(t)=\nu(s_0)\cdot(b(s_0+t)-b(s_0)),\qquad
                       F_b(t)/t^2\longrightarrow\infty.                  \tag{1}
\]
Indeed, at \(s_0\) in the \(j\)-th Cantor support, every small radius \(r\) captures \(\mu_j\)-mass at least \(c_j r^{\beta_j}\), by taking the generation interval containing \(s_0\) of length comparable to and at most \(r\). One side of \(s_0\) captures at least half the mass. In that direction, on the next radial interval of parameter lengths from \(r\) to \(2r\), the tangent angle differs from \(\theta(s_0)\) by at least \(c'_j r^{\beta_j}\). Sine is comparable to angle for these small angles, and integration proves \(F_b(\pm2r)\ge c''_j r^{1+\beta_j}\) for the selected sign. The set \(b(E)\) has Hausdorff dimension \(1\), since the arc-length parameter is locally bi-Lipschitz on this regular \(C^1\) curve, and \(\dim_{\rm H}E=\sup_j\beta_j=1\).

## 2. The developed side, including the singular curvature

Let the pyramid be \(\operatorname{conv}((D,0),A)\) for \(A=(0,0,H)\), \(H>0\). The rim is the base boundary \(b(s)\) at height zero. Away from its apex the conical side locally develops isometrically into a plane. We record the development and curvature since the rim is only \(C^1\).

Put \(\lambda(s)=\sqrt{|b(s)|^2+H^2}\), \(U(s)=(b(s),-H)/\lambda(s)\), and let \(\phi\) be increasing spherical arc length along the unit vector \(U\). The conical coordinates \((\varrho,s)\mapsto A+\varrho U(s)\) have metric \(d\varrho^2+\varrho^2 d\phi^2\), hence develop by \((\varrho,s)\mapsto\varrho(\cos\phi(s),\sin\phi(s))\). The developed rim
\(\Gamma(s)=\lambda(s)(\cos\phi(s),\sin\phi(s))\) has unit speed, the local side domain lies on its left, and its tangent angle is
\[
       \Theta(s)=\phi(s)+\arccos a(s),\qquad a=\lambda'(s)=b(s)\cdot e(s)/\lambda(s).
\]
Indeed \(\lambda\phi'=\sqrt{1-a^2}>0\), and the side domain is radially below \(\lambda(s)\). Put \(h(s)=-b(s)\cdot\nu(s)>0\). The tangent angles are continuous of bounded variation and the elementary Stieltjes product and chain rules give
\[
 da=\frac{1-a^2}{\lambda}\,ds-\frac{h}{\lambda}\,d\theta,\qquad
                d\Theta=\frac{h}{\sqrt{h^2+H^2}}\,d\theta.                \tag{2}
\]
To see the cancellation, differentiate \(a=(b\cdot e)/\lambda\) using \(de=\nu\,d\theta\), use \(d(\arccos a)=-da/\sqrt{1-a^2}\), and note \(\lambda^2(1-a^2)=H^2+h^2\). These rules apply with no jump terms since the functions are continuous; \(|a|\) is bounded strictly below \(1\). In particular \(\Gamma\) is locally a strictly convex \(C^1\) arc, oriented with its inward direction to the left, because \(d\theta\) has positive mass on every interval and the weight in (2) is positive. Both the base and developed side, near a rim point, are therefore locally convex domains in their planar charts (use the inward epigraph over the tangent line).

The inward displacement \(F_\Gamma(t)\) from the tangent at \(\Gamma(s_0)\) is comparable to \(F_b(t)\) for both signs of \(t\to0\): by (2) the respective small angle increments have the same sign and comparable magnitudes, which can be integrated after taking their sines. In either unit-speed chart the tangential displacement is \(t+o(F_b(t))\). In fact \(1-\cos v\le C|v|\,|\sin v|\) for small \(v\), so integrating bounds the error by the inward displacement times the maximum tangent variation; the latter tends to zero. These claims do not require pointwise second derivatives of the curves.

## 3. Endpoint test at the rim

Suppose a minimizing segment passes through \(p=b(s_0)\), \(s_0\in E\), as an interior point. Shrink the segment around \(p\). It has no other rim intersection in this smaller open segment: the portion between any two distinct rim points must be their straight chord in the base, since that chord attains the ambient Euclidean lower bound on length. Three intersections would put a boundary point of the strictly convex base in the open chord. A minimizing segment is injective, so repeated intersections at the same point also cannot occur. Each half of the shortened segment is now in the interior of one sheet. They cannot be in the same sheet: then the chord between its endpoints within that sheet's local convex chart is strictly shorter than a path touching the boundary. Thus there is one base endpoint \(x\) and one side endpoint, written \(y\) in the planar development; both are interior points in their charts.

For \(t\) small the alternative that crosses at \(b(s_0+t)\) has length
\[
    A(t)=|x-b(s_0+t)|+|y-\Gamma(s_0+t)|,
\]
using the two straight chords in the local convex charts. The corresponding value \(A(0)\) is at most the length of the original segment, so by minimality it equals its length and \(A\) has a local minimum at zero. The two distances are differentiable there, and the coefficients of \(t\) cancel. In the two Euclidean charts, Taylor expansion of distance to their fixed interior endpoints consequently gives
\[
 A(t)-A(0)=-c_1 F_b(t)-c_2 F_\Gamma(t)+o(F_b(t))+O(t^2),
\]
where \(c_1,c_2>0\) are the inward projections of the unit vectors from the two rim points toward the corresponding interior endpoints. They are strictly positive by the support-line inequalities. This uses the tangential displacement estimates of §2, and the distance Taylor remainder is \(O(t^2)\) since both moving rim points have speed one. Along (1) the right side is strictly negative, which is impossible. Hence every point of \(b(E)\) on the rim is an intrinsic endpoint.

Conversely, every point off the rim and apex is in the interior of a minimizing segment: the base interior is planar and the cone side away from the rim and apex is locally Euclidean; a sufficiently short straight segment in a flat chart is globally minimizing between its two endpoints because leaving a larger one costs a fixed positive length. Consequently the endpoint set is contained in the union of the rim and apex, of dimension at most one, and includes \(b(E)\), of dimension one. This proves the theorem.

**Prior scope.** The proofs in Rivière's 2015 paper concern typical dimension at least \(d/3\), not positive \(\mathcal H^{d/3}\) on a single body. His [follow-on chapter](https://doi.org/10.1007/978-3-319-28186-5_8) and the cited slides improve the typical bound to \(d-2\) in higher dimensions and give a corresponding example; they do not establish the dimension-one rim phenomenon in dimension two. The example here uses a full-dimensional body, not a degenerate planar convex set doubled as a metric surface.
