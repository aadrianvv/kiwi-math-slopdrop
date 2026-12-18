# Convex omitted-area maximizers have no interior corners: the Barnard–Waniurski area prediction is false

Proof companion, 18 December 2026; independently checked by a second internal reader. This concerns the **omitted-area** clause of [Barnard, Conjecture 7, announced in 1985 and printed in 1990, p. 10](https://www.math.ttu.edu/~rbarnard/Papers/Open_Problems_Conjectures_Complex_Analysis.pdf#page=10), restated with attribution to Waniurski in the [2000 survey, p. 10](https://kjpearce100.github.io/mathwebsite/papers/survey.pdf#page=10). It is separate from the [sharp omitted-length endpoint](barnard-pearce-omitted-length-sharp-endpoint.md). Write \(B_r=\{z:|z|<r\}\); for an open convex domain \(D\ni0\) of conformal radius \(R_D(0)=1\), maximize \(|B_r\setminus D|\) at fixed \(1/2<r<1\). The normalized images and the conformal-radius formulation are the same by the Riemann mapping theorem. The listed candidate shapes are half-planes, symmetric sectors \(F_\alpha(\mathbb D)\) (pole on the axis, as defined immediately before the conjecture), and domains bounded by a circle arc of radius \(r\) and its endpoint tangent lines.

**Theorem.** No maximizing convex domain has a genuine corner at any boundary point strictly inside \(B_r\). Moreover, for every
\[
 \sqrt{\frac14+\frac4{\pi^2}}<r<1
 \tag{1}
\]
none of the listed shapes maximizes omitted area. Thus the area clause, as well as the separate length clause, is false. This does not determine the optimal omitted area over all convex domains.

## 1. Chamfering a corner

Suppose \(v\in\partial D\cap B_r\) admits two distinct supporting lines. Their inward half-planes intersect in a wedge \(W=\{v+e^{i\beta}\zeta:|\arg\zeta|<\alpha\}\) containing \(D\), with \(0<\alpha<\pi/2\). Let \(p=\pi/(2\alpha)>1\). Cut off the tip by retaining the half-plane \(\operatorname{Re}\zeta>\epsilon\), and call the remaining open convex domain \(D_\epsilon\). For small \(\epsilon\) it contains the pole. The removed part lies within \(|z-v|\le\epsilon/\cos\alpha\) and hence within \(B_r\). It has area at least \(c_D\epsilon^2\): choose two points of \(D\) on independent directions from \(v\) and use the small similar triangle at the vertex of their convex hull with \(v\). The open triangle is contained in \(D\) by convexity and openness.

We show that the logarithmic loss of conformal radius is \(O(\epsilon^{2p})\). The power map \(u=\zeta^p\) takes \(W\) to \(H=\{\operatorname{Re}u>0\}\), sending the pole to a fixed interior \(u_0\). Let \(e=2(\epsilon/\cos\alpha)^p\), so the cut is inside \(|u|< e\). As the Green function of \(H\) with pole \(u_0\) is
\[
 G_H(u_0,u)=\log\left|\frac{u+\overline{u_0}}{u-u_0}\right|,
\]
it is \(O(e)\) uniformly for \(|u|\le e\) in \(H\). Thus \(G_D(0,z)\le G_W(0,z)=O(e)\) on the new cut, by domain monotonicity. The harmonic measure from \(u_0\) of the inner semicircle in \(H_e=H\cap\{|u|>e\}\) is also \(O(e)\): the map
\[
 u\ \longmapsto\ u-\frac{e^2}{u}
\]
takes \(H_e\) conformally onto \(H\) and the semicircle to the imaginary interval \([-2ie,2ie]\). Indeed the real part is positive, injectivity follows by factoring the difference at two points, and for any \(w\in H\) the two roots of \(u^2-wu-e^2=0\) cannot have \(|u|=e\); exactly one has \(|u|>e\) by their product, and it has positive real part. The half-plane Poisson kernel gives the asserted bound, since the image of \(u_0\) stays a positive distance from the imaginary axis.

The difference \(G_D(0,\cdot)-G_{D_\epsilon}(0,\cdot)\) is harmonic through the pole. It vanishes on the shared boundary, is at most \(Ce\) on the cut, and tends to zero at infinity since it is nonnegative and bounded by \(G_W\) there. Convex domains have regular finite boundary, so the maximum principle gives an upper bound \(Ce\) everywhere. Apply the maximum principle again in the component containing the pole of \(D_\epsilon\cap\{|u|>e\}\): the difference vanishes on the old boundary and is at most \(Ce\) on the artificial semicircle, so there it is bounded by \(Ce\) times the semicircle harmonic-measure function of \(H_e\), pulled back via the power map. At each imaginary-axis endpoint this comparison is also valid by \(0\le G_D-G_{D_\epsilon}\le G_W\to0\). Thus evaluation at the pole gives
\[
 0\le\log R_D(0)-\log R_{D_\epsilon}(0)
    \le C e^2 = O(\epsilon^{2p}),
 \tag{2}
\]
using the regular part \(G_U(0,z)+\log|z|\to\log R_U(0)\).

Dilating \(D_\epsilon\) about the pole by \(\lambda=1/R_{D_\epsilon}(0)=1+O(\epsilon^{2p})\) restores radius one. Since
\[
 |\lambda D_\epsilon\cap B_r|
  =\lambda^2|D_\epsilon\cap B_{r/\lambda}|
  \le \lambda^2|D_\epsilon\cap B_r|,
\]
the dilation costs at most \(\pi r^2(\lambda^2-1)=O(\epsilon^{2p})\) in omitted area. This is \(o(\epsilon^2)\), strictly less than the newly omitted triangular area. This proves the no-corner assertion, with no smoothness assumption on the rest of the boundary. In particular the boundary of an extremizer within \(B_r\) is locally \(C^1\): the two one-sided tangents of a planar convex graph can differ only at a corner, and a monotone slope with no jumps is continuous.

## 2. Excluding all three proposed shapes

A half-plane with conformal radius one has pole-to-line distance \(1/2\), and so omits a cap of positive area. For a symmetric normalized sector put
\[
 S_\alpha=\{x+iy:x>-\pi/(4\alpha)+|y|\cot\alpha\},
 \qquad 0<\alpha<\pi/2.
\]
The normalization follows, for example, from \(\frac{\pi}{4\alpha}[((1+z)/(1-z))^{2\alpha/\pi}-1]\), which has derivative one at zero. At \(\alpha=\pi/2-\eta\) the sector boundary ordinate in the \(x\)-direction is \(-1/2+\eta(|y|-1/\pi)+O(\eta^2)\), uniformly for \(|y|\le r\). With \(Y=\sqrt{r^2-1/4}\), slice the disk horizontally: the omitted slice is the length to the left of this boundary, clipped to the whole slice. It has derivative \(|y|-1/\pi\) for \(|y|<Y\), zero for \(|y|>Y\), and uniformly bounded difference quotients by the clipping Lipschitz bound. The increase of omitted area from the half-plane has right derivative
\[
 \int_{-Y}^Y(|y|-1/\pi)\,dy = Y^2-2Y/\pi.
\]
This is positive in (1). Hence no half-plane is extremal there.

If the sector vertex lies inside \(B_r\), Section 1 excludes the sector. If the vertex lies on or outside \(\partial B_r\), then \(\alpha\le \pi/(4r)\), and each supporting line has distance from the pole
\[
 d(\alpha)=\frac{\pi\sin\alpha}{4\alpha}\ \ge\ r\sin\bigl(\pi/(4r)\bigr)
\]
because \(\sin\alpha/\alpha\) decreases. The omitted region is the union of the two caps; their sum bounds its area even without disjointness. Divide by \(r^2\) and set \(t=1/(2r)\in(1/2,1)\). The half-plane cap is \(\arccos t-t\sqrt{1-t^2}\); the sum-of-caps upper bound for these sectors is \(\pi-\pi t-\sin(\pi t)\). Their difference \(F(t)\) is positive throughout \((1/2,1)\). Indeed
\[
 F(1)=0,\qquad F(1/2)=1-\pi/6-\sqrt3/4>0,\qquad
 F'(t)=\pi(1+\cos\pi t)-2\sqrt{1-t^2}.
\]
The ratio of the two positive terms defining the derivative is \(\pi\cos^2(\pi t/2)/\sqrt{1-t^2}\), strictly decreasing on \((1/2,1)\). Its logarithmic derivative is \(-\pi\tan(\pi t/2)+t/(1-t^2)<0\): with \(q=1-t\in(0,1/2)\), \(\pi\tan(\pi t/2)=\pi\cot(\pi q/2)\ge \sqrt2/q>t/(1-t^2)\), using \(\sin x\le x,\ \cos x\ge1/\sqrt2\) for \(x=\pi q/2\). Consequently \(F\) cannot have an interior minimum and is strictly positive before the endpoint \(t=1\). Thus all these sectors already lose to the half-plane.

Finally, any convex candidate made of a circle arc of radius \(r\) and its endpoint tangents, with the origin inside, contains \(B_r\). All its supporting lines at arc points and straight sides are at distance \(r\) and face inward toward the origin; a support at a smooth arc-line junction is the same tangent. If the two tangent segments meet in a corner, the supporting normals there are positive combinations of their unit normals; the distance remains at least \(r\) by the triangle inequality. Equivalently the body is the intersection of the inward half-planes tangent along its arc, plus the endpoint ones. It omits zero area in \(B_r\) and loses to the half-plane.

## 3. Source and scope

[Waniurski's primary 1986 paper, Theorems 1–2, pp. 275–276](https://dlibra.umcs.lublin.pl/Content/31378/PDF/czas4050_40_1986_26.pdf#page=7), and [his 1987 paper](https://doi.org/10.1080/17476938708814228), prove the half-plane solution for both objectives near the inner radius (\(r_1\approx .594\)), and the sector solution for **length** on \(r_1<r<r_2\approx .673\), as recorded in the cited survey. Those are not sector optimality for area. [Barnard–Pearce (1986)](https://doi.org/10.1016/0377-0427(86)90140-8) use rounding of gearlike domains for numerical bounds on **Goodman's unrestricted** omitted-area problem, without convexity; the no-corner argument above uses the quantitative corner wedge bound for arbitrary convex competitors and tests the actual three proposed shapes. The exterior-vertex comparison is for the symmetric, pole-on-axis sectors in the literal list. This is a negative answer to the proposed area-optimal shape list, not a formula for the omitted-area supremum or a result for Goodman's unrestricted class.
