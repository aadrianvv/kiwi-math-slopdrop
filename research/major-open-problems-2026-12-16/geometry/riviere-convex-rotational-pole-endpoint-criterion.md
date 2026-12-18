# The exact intrinsic endpoint test at a convex rotational pole

Research proof, 18 December 2026. Independently checked within the project; not externally refereed. A separate geometric statement in the same Rivière endpoint project, not a second count of the dimension question.

**Theorem.** Let \(p\) be a differentiable pole of a convex hypersurface of revolution in \(\mathbb R^{d+1}\), \(d\ge2\), with local profile \(z=z_0-f(r)\), where \(r\) is distance to the axis, \(f\) is convex and \(C^1\) near zero, and \(f(0)=f'(0)=0\). Then \(p\) is an intrinsic endpoint (not interior to any minimizing segment) if and only if
\[
                       \int_0^\epsilon \frac{f'(r)^2}{r^2}\,dr=\infty.   \tag{1}
\]
In particular, a pole touched from inside by a positive-radius Euclidean ball is not an endpoint. For a power cap \(f(r)\sim c r^\alpha\) with \(c>0\) and \(1<\alpha\), it is an endpoint exactly when \(1<\alpha\le3/2\). The criterion applies in all dimensions; an entire \(C^1\) convex hypersurface of revolution has no endpoints away from its two poles.

**Original scope.** [Rivière's 2017 slides, pp. 18–20](https://imar.ro/CFM/Riviere.pdf#page=20) ask about nested convex bodies \(C_0\subset C\) with a shared boundary point which is an endpoint of \(C\) but not of \(C_0\), mention \(C_0\) being a ball, and ask about \(C\) being a body of revolution with that point on the axis. The theorem rules out the combination of an inner ball and an outer rotational pole. It neither rules out the unrestricted nested construction nor a rotational construction with an arbitrary nonspherical inner body. See also the [separate dimension theorem](riviere-convex-endpoints-d-minus-one-all-dimensions.md).

## 1. Exact comparison between antipodal meridians

Put \(A(r)=\sqrt{1+f'(r)^2}\), \(a(r)=A(r)-1\). The cap length metric is
\[
                 A(r)^2\,dr^2+r^2\,|d\omega|^2_{S^{d-1}} .
\]
Here \(a\ge0\) is nondecreasing, tends to zero, and is comparable to \(f'^2\) near zero. Any minimizing path from the pole to a nearby point is radial in the cap, since its length is at least the variation of \(\int_0^r A\), attained by the radial path; equality requires constant angular coordinate where \(r>0\). A minimizing segment through the pole must consist of such radial halves with antipodal longitudes. Indeed on a small radius \(R\) the lifted Euclidean chord between nonantipodal longitudes has length at most \((1+o(1))R|\omega_1-\omega_2|<2R\), while the through-pole radial length is \(2\int_0^R A(r)\,dr\ge2R\).

Fix a sufficiently small \(R>0\) and opposite angular endpoints at radius \(R\). All relevant competitors can be taken within the cap chart, since leaving a fixed larger neighborhood costs a positive amount independent of \(R\), whereas the through-pole length tends to zero. For \(0\le b\le R\) write
\[
  S_R(b)=\pi b+2\int_b^R A(r)\sqrt{1-b^2/r^2}\,dr,\qquad
  I_R(b)=\int_b^R \frac{A(r)b}{r\sqrt{r^2-b^2}}\,dr\quad (0<b<R).
\]
Any avoiding path with minimum radius \(b>0\) has length at least \(S_R(b)\). This is the pointwise dual Cauchy inequality
\[
 \sqrt{A(r)^2|\dot r|^2+r^2|\dot\omega|^2}
   \ \ge\ A(r)\sqrt{1-b^2/r^2}\,|\dot r|+b|\dot\omega|,
\]
together with the two radial traversals from \(b\) to \(R\) and angular length at least \(\pi\). This lower bound even allows excursions to radii above \(R\) inside the chart. A path through the pole has length at least \(S_R(0)\), attained by the two meridians. At an interior \(b\) with \(I_R(b)=\pi/2\), the lower bound is exactly attained by the two symmetric paths from radius \(b\) to \(R\), whose azimuth along a great semicircle increases at rate
\[
                        \frac{d\vartheta}{dr}
                          =\frac{A(r)b}{r\sqrt{r^2-b^2}} .
\]
The singularity at \(b>0\) is integrable, the total angle is \(\pi\), and equality holds pointwise in Cauchy. For clarity these curves are explicit competitors; no geodesic-flow regularity is used.

Moreover
\[
               S_R(b)-S_R(0)=\int_0^b [\,\pi-2I_R(s)\,]\,ds.             \tag{2}
\]
For this identity write the square-root kernel, extended as zero when \(b>r\), as \(1-\int_0^{\min(b,r)}s/(r\sqrt{r^2-s^2})\,ds\), and use Tonelli. Also \(I_R(b)\) is continuous for \(0<b<R\) and tends to zero as \(b\uparrow R\), by the substitution \(r=b\sec v\). The antipodal cap distance is therefore exactly \(\min_{0\le b\le R}S_R(b)\): an interior minimizer satisfies \(I_R(b)=\pi/2\) by (2), and for the two endpoint values use the pole or the angular semicircle at radius \(R\). In particular no exchange of an unattained infimum and a limiting geodesic is needed.

## 2. The endpoint threshold

The Euclidean part of \(I_R(b)\) is \(\arccos(b/R)\); the remainder is
\[
                   b\int_b^R \frac{a(r)}{r\sqrt{r^2-b^2}}\,dr.          \tag{3}
\]
If the integral in (1) is finite, the kernel integral in (3) is bounded uniformly for all \(b\in(0,R)\) by \(C\int_0^{4R} a(r)r^{-2}\,dr\). For \(r\ge2b\) this is immediate; on \([b,\min(2b,R)]\) bound it by \(C a(2b)/b\), at most \(C'\int_{2b}^{4b}a(r)r^{-2}\,dr\) by monotonicity. For small \(R\) this uniform bound is less than \(1/R\). As \(\arcsin(b/R)\ge b/R\), it follows \(I_R(b)<\pi/2\) throughout \(0<b<R\). Now (2) shows that the opposite meridians through the pole minimize.

If (1) diverges, then at each fixed small \(R\), for all sufficiently small \(b>0\),
\[
   I_R(b)-\pi/2
      \ \ge\ -\arcsin(b/R)+b\int_{2b}^R a(r)r^{-2}\,dr\ >0.
\]
Since \(I_R\to0\) at \(R\), there is a first positive \(b_*\in(0,R)\) with \(I_R(b_*)=\pi/2\), and \(I_R>\pi/2\) between zero and \(b_*\). Equation (2) gives \(S_R(b_*)<S_R(0)\). The explicit competitors at \(b_*\) strictly beat the through-pole path. Since this works for every sufficiently small \(R\), and every minimizing through-pole segment would have opposite radial halves, the pole is an endpoint. This proves (1).

If there is an inner tangent ball, its support plane is the unique support plane of \(C\) at \(p\) (every support plane there would support the ball), so the local pole is differentiable and the convex graph satisfies \(0\le f(r)=O(r^2)\). Convexity then gives \(0\le f'(r)\le(f(2r)-f(r))/r=O(r)\), making (1) finite. Even if the graph is not \(C^1\) away from the pole, the proof applies with the nondecreasing right derivative \(f'_+\) in the metric almost everywhere. Indeed the convex graph is locally Lipschitz, lengths of radial-angular paths use the displayed metric almost everywhere (at a radius where the profile is nondifferentiable, the radial derivative of the path vanishes almost everywhere on its level set), and the \(r=b\sec v\) formula yields continuity of \(I_R\) by dominated convergence and countably many jumps of \(A\). Thus the inner-ball exclusion does not require assuming the rest of the outer surface is smooth. Rotational symmetry centers the unique tangent plane and the graph at the pole.

If \(f(r)\sim c r^\alpha\) with \(\alpha>1\), convex secant inequalities give \(f'(r)\asymp r^{\alpha-1}\), proving the claimed threshold, including \(\alpha=3/2\); for concrete entire \(C^1\) bodies use \(|X|^\alpha+z^2\le1\). At a nonpolar point, short pieces of its meridian always minimize: meridional arc length is a 1-Lipschitz coordinate in the local warped metric, attained by keeping the angular coordinate fixed. Any competitor leaving the local chart is excluded by choosing the piece short. This gives the remaining assertion.

**Prior scope.** The competitor integrals are the classical Clairaut expressions. [Grieser–Lye, *Geodesics orbiting a singularity*, J. Geom. 115 (2024), in particular §§5.3, 6.2.1 and Remark 24(b)](https://doi.org/10.1007/s00022-023-00701-6) discuss angular motion near singularities and include the neighboring power-profile geometry, but do not identify the minimization-versus-endpoint threshold at a differentiable convex pole. This note uses the same angular mechanism together with a pathwise dual inequality and a strict action comparison, and concerns actual minimizing segments, not trajectories or cut-locus endpoints of a fixed source.
