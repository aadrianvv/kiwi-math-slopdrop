# Log-convexity of annular harmonic-level lengths characterizes nonpositive BIC curvature

Proof draft, 18 December 2026; independently checked by a second internal reader. [Adamowicz and Veronelli, Calc. Var. 61 (2022), online 2021, Theorems 2.10 and 3.2 and Remark 3.4](https://d-nb.info/1250135419/34#page=16) prove the smooth log-convex converse and the singular forward implication. Remark 3.4 asks for the singular converse to the log-convex theorem, although its explanatory clause writes convexity of \(L\) rather than of \(\log L\). The theorem here proves the **logarithmic** converse, including at finite cusps. The [ordinary-convexity reading](adamowicz-veronelli-ordinary-convexity-positive-curvature.md) is false even for smooth closed surfaces.

**Theorem.** Let \(S\) be a closed surface of bounded integral curvature with curvature measure \(\omega\). Suppose that for every nondegenerate annulus between Jordan curves the lengths \(L(t)\) of the levels of its harmonic Dirichlet solution with two distinct constant boundary values are log-convex on the interior value interval. For surfaces with finite cusps, harmonicity is taken in the intrinsic Reshetnyak conformal structure, described below. Then \(\omega\le0\). Conversely \(\omega\le0\) implies the log-convexity by Adamowicz–Veronelli Theorem 3.2. For necessity it suffices to test concentric coordinate-circle annuli in all local conformal charts.

## 1. Annular tests force the conformal density to be subharmonic

Use a local Reshetnyak isothermal chart \(z\in U\) with length element \(\lambda(z)|dz|\), \(\lambda=e^v\) and \(v\in L^1_{\rm loc}(U)\), such that the full curvature measure in this chart is \(-\Delta v\), with \(\Delta=\partial_1^2+\partial_2^2\). The local representation [Reshetnyak, 1960, Theorem II and proof in Section 8](https://link.springer.com/chapter/10.1007/978-3-031-24255-7_7) applies to disk domains in manifolds of bounded curvature. The proof explicitly handles atoms of mass at least \(2\pi\), excluding only points at infinite distance for the disk that is represented; it does not exclude a finite cusp. The equality of the curvature measure with the potential's measure, including any interior atoms, is [Reshetnyak, Turn of Curves, Section 8](https://link.springer.com/chapter/10.1007/978-3-031-24255-7_13). The conformality of isothermal transitions is the classical Huber–Reshetnyak theorem, see [Reshetnyak, Theorem 7.1.3](https://doi.org/10.1007/978-3-662-02897-1_1). Even using transition conformality only away from the finitely many cusps, the chart homeomorphisms extend those transitions across each puncture by the removable singularity theorem. On a nonorientable surface local chart orientations may instead give anticonformal transitions, which preserve the same harmonic functions. Thus harmonicity in these coordinates is well-defined and is the usual conformally invariant Dirichlet definition in the 2021 paper. This uses the local representation, not an extension of the global classification asked in [Troyanov, Problem 9.3](https://arxiv.org/pdf/2201.03354#page=16); it does not need the no-cusp restriction in Adamowicz–Veronelli's stated global representation theorem.

The function \(\lambda\) is locally integrable even at a finite cusp. In a sufficiently small disk the positive curvature measure has mass \(m<4\pi\), because each atom is at most \(2\pi\) at a point at finite distance (Reshetnyak's Theorem I). In a smaller disk write \(v\) as the logarithmic potential of the restricted measure plus a harmonic term, bounded above there. Take the enclosing disk of diameter less than one, so the negative part of the measure contributes nonpositively. For \(m>0\), Jensen applied to the positive measure normalized by \(m\) bounds \(\lambda\) by a constant times the average of \(|z-\zeta|^{-m/(2\pi)}\), uniformly integrable in \(z\) on the disk since \(m/(2\pi)<2\). If \(m=0\) the upper bound is immediate. This is why the critical \(2\pi\) atom is allowed: we only need local \(L^1\) of the length density, not a bound away from the cusp or local \(L^p\) of its square.

For each center \(a\in U\) and \(\overline{B(a,R)}\subset U\), let \(\ell_a(r)\) be the metric length of its coordinate circle of radius \(r\). The isothermal arc-length formula of [Reshetnyak, Sections 1 and 4](https://link.springer.com/chapter/10.1007/978-3-031-24255-7_12) gives
\[
 \ell_a(r)=r\int_0^{2\pi}\lambda(a+re^{i\theta})\,d\theta
 \tag{1}
\]
at least for a.e. \(r\in(0,R)\). Indeed the formula applies with the canonical conformal factor on Euclidean-rectifiable curves, and polar Fubini allows the use of its area-a.e. representative on a.e. such circle about each fixed \(a\). The ambient and locally induced metric lengths agree on each compact interior circle.

The harmonic Dirichlet solution in each concentric subannulus is affine in \(\log|z-a|\), by conformal invariance. Our hypothesis consequently makes
\[
 F_a(s)=\log \ell_a(e^s)-s-\log(2\pi)
\]
convex on \((-\infty,\log R)\). This is a single function because a circle's length is unchanged by varying the enclosing subannulus. It is finite there: (1) gives finite positive values a.e., and even if extended-valued convexity is allowed, such points bracket every interior point. No curve can have zero length because the chart is a homeomorphism and the circle has positive metric diameter.

Suppose \(a\) is a Lebesgue point of \(\lambda\), with \(0<\lambda(a)<\infty\). By polar integration of the disk averages of \(|\lambda(z)-\lambda(a)|\), there are radii \(r_j\downarrow0\) satisfying (1) whose circular means of that absolute difference tend to zero. Thus \(F_a(\log r_j)\to\log\lambda(a)\). A finite convex function on a left-infinite interval with a finite limit along such a sequence has no negative secant slope: one negative slope forces linear divergence to \(+\infty\) at the left end. It follows that \(F_a(s)\ge\log\lambda(a)\) for every \(s\) in its range. Using (1) and integrating in radius gives
\[
 \lambda(a)\le\frac1{\pi r^2}\int_{B(a,r)} \lambda(z)\,dz
\]
for every such \(r\), for a.e. \(a\) in the chart. This implies \(\Delta\lambda\ge0\) distributionally. Specifically, multiply the disk mean inequality by a nonnegative smooth compactly supported test, integrate in \(a\), and transfer the symmetric disk-average operator to the test by Fubini. The disk average of the test minus the test, divided by \(r^2\), converges uniformly to its Laplacian divided by eight.

## 2. Holomorphic coordinate changes recover the logarithm

The previous argument applies in every local conformal coordinate on the same surface. Given \(b=(b_1,b_2)\in\mathbb R^2\), near each point choose the coordinate \(\zeta=\psi(z)\) with \(\psi'(z)=\exp((-b_1+i b_2)z)\). This is locally univalent and \(|\psi'|=\exp(-b\cdot z)\), using real coordinates in the dot product. The new length density, composed back with \(\psi\), is \(\lambda(z)e^{b\cdot z}\). Subharmonicity of the new density pulls back under a conformal map, so
\[
 \Delta(\lambda e^{b\cdot z})\ge0
 \tag{2}
\]
locally in the original chart for every constant \(b\). Distributional pullback follows directly by transforming a test function and canceling the conformal Jacobian against the Laplacian factor.

Let \(\rho_\epsilon\) be a smooth nonnegative compactly supported approximate identity, and \(\lambda_\epsilon=\lambda*\rho_\epsilon>0\) locally in \(U\) away from the boundary. Equation (2) survives in the same form after smoothing because
\[
 e^{b\cdot z}\lambda_\epsilon
   =(\lambda e^{b\cdot z})*(e^{b\cdot z}\rho_\epsilon).
\]
The convolution kernel on the right is nonnegative. Dividing its smooth Laplacian inequality by \(e^{b\cdot z}\) therefore gives
\[
 \Delta\lambda_\epsilon+2b\cdot\nabla\lambda_\epsilon+|b|^2\lambda_\epsilon\ge0
\]
at each point for every \(b\). Minimizing in \(b\) yields \(\Delta\log\lambda_\epsilon\ge0\).

Finally \(\log\lambda_\epsilon\to v\) almost everywhere and locally in \(L^1\). For the latter, its positive part is bounded by \(\lambda_\epsilon\), and its negative part by \(|v|*\rho_\epsilon\) using Jensen's inequality \(\log\lambda_\epsilon\ge v*\rho_\epsilon\). These bounds are uniformly integrable on compact sets as \(\epsilon\downarrow0\) by local \(L^1\) convergence of convolutions. Passing to the distributional limit gives \(\Delta v\ge0\), hence \(\omega\le0\). This argument does not discard finite cusp atoms, other atoms, singular-continuous curvature, or points lacking a classical tangent metric; a.e. information enters only in the disk mean step and the resulting conclusion is the sign of the full curvature measure.

The key role of allowing coordinate changes is that radial tests in a single chart alone first give subharmonicity of \(e^v\), which is not the curvature sign. Their holomorphic tilts force subharmonicity of \(v\). The smooth planar-coordinate expansion in the original Theorem 2.10 and the later [smooth \(A\)-harmonic extensions](https://doi.org/10.1007/s00526-023-02651-y) do not provide this weak-curvature-measure converse.