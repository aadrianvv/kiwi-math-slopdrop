# Log-convexity of annular harmonic-level lengths characterizes nonpositive BIC curvature

Proof draft, 18 December 2026; independently checked by a second internal reader. [Adamowicz and Veronelli, Calc. Var. 61 (2022), online 2021, Theorems 2.10 and 3.2 and Remark 3.4](https://d-nb.info/1250135419/34#page=16) prove the smooth log-convex converse and the singular forward implication. Remark 3.4 asks for the singular converse to the log-convex theorem, although its explanatory clause writes convexity of \(L\) rather than of \(\log L\). The theorem here proves the **logarithmic** converse throughout their cusp-free conformal framework (Theorem 3.1), including non-atomic singular curvature and subcritical curvature atoms. Finite cusps are not covered; extending the conformal representation to them is a separate issue, [Troyanov, Problem 9.3](https://arxiv.org/pdf/2201.03354#page=16). Ordinary convexity is a distinct question.

**Theorem.** Let \(S\) be a closed surface of bounded integral curvature without cusps, with curvature measure \(\omega\). Suppose that for every nondegenerate annulus between Jordan curves the lengths \(L(t)\) of the levels of its harmonic Dirichlet solution with two distinct constant boundary values are log-convex on the interior value interval. Then \(\omega\le0\). Conversely \(\omega\le0\) implies the log-convexity by Adamowicz–Veronelli Theorem 3.2. It already suffices for the necessity to test concentric coordinate-circle annuli in all local conformal charts.

## 1. Annular tests force the conformal density to be subharmonic

Use a Reshetnyak conformal coordinate \(z\) on an open planar set \(U\). Write the length element as \(\lambda(z)|dz|\) with \(\lambda=e^v\), \(v\in L^1_{\rm loc}(U)\). In these coordinates the curvature measure is \(-\Delta v\), with the convention \(\Delta=\partial_1^2+\partial_2^2\); see the representation theorem in the source and [Troyanov, Proposition 7.5](https://arxiv.org/pdf/2201.03354#page=13). The function \(\lambda\) is also locally integrable. For example, on a sufficiently small disk the restricted positive curvature measure has mass \(m<2\pi\) by the no-cusp condition. In a smaller disk the harmonic term of the logarithmic potential is bounded above, and the negative part of the measure contributes a term bounded above if the enclosing disk is taken to have diameter less than one. Jensen applied to the positive part normalized by \(m\) bounds \(\lambda\) by a constant times the average of the kernels \(|z-\zeta|^{-m/(2\pi)}\), uniformly integrable in \(z\) on the disk. If \(m=0\) the bound is immediate. This is only a local integrability claim and uses no sign assumption on \(\omega\).

For each center \(a\in U\) and \(\overline{B(a,R)}\subset U\), let \(\ell_a(r)\) be the metric length of its coordinate circle of radius \(r\). The isothermal arc-length formula of [Reshetnyak, Sections 1 and 3](https://link.springer.com/chapter/10.1007/978-3-031-24255-7_12) gives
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

Finally \(\log\lambda_\epsilon\to v\) almost everywhere and locally in \(L^1\). For the latter, its positive part is bounded by \(\lambda_\epsilon\), and its negative part by \(|v|*\rho_\epsilon\) using Jensen's inequality \(\log\lambda_\epsilon\ge v*\rho_\epsilon\). These bounds are uniformly integrable on compact sets as \(\epsilon\downarrow0\) by local \(L^1\) convergence of convolutions. Passing to the distributional limit gives \(\Delta v\ge0\), hence \(\omega\le0\). This argument does not discard atoms, singular-continuous curvature, or points lacking a classical tangent metric; a.e. information enters only in the disk mean step and the resulting conclusion is the sign of the full curvature measure.

The key role of allowing coordinate changes is that radial tests in a single chart alone first give subharmonicity of \(e^v\), which is not the curvature sign. Their holomorphic tilts force subharmonicity of \(v\). The smooth planar-coordinate expansion in the original Theorem 2.10 and the later [smooth \(A\)-harmonic extensions](https://doi.org/10.1007/s00526-023-02651-y) do not provide this weak-curvature-measure converse.