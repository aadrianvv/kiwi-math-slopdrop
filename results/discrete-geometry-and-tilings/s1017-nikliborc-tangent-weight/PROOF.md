# Nikliborc's tangent-surface comparison is false: the spatial weights that are monotone

In [Nikliborc's Scottish Book entry 149, printed pp. 249–250](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=262), also [Mauldin–Ulam's 1977 source edition, p. 41](https://www.osti.gov/servlets/purl/7218289#page=47), two convex closed surfaces \(S_1,S_2\) are tangent at \(Q\), with \(S_2\) inside \(S_1\). The entry, labelled a theorem, asserts that \(\int_{S_1}|x-Q|^{-1}\,dS(x)>\int_{S_2}|x-Q|^{-1}\,dS(x)\). In fact the strict reverse is possible for real-analytic boundaries with all principal curvatures positive, touching at exactly one point.

**Theorem.** Fix \(d\ge2\) and a nonnegative function \(w\in C^1(\mathbb R^d\setminus\{0\})\). Suppose, for some \(0\le a<d-1\), that \(|w(x)|+|x|\|\nabla w(x)\|=O(|x|^{-a})\) as \(x\to0\). Write \(P_w(K)=\int_{\partial K}w(x)\,d\mathcal H^{d-1}(x)\) for a convex body \(K\). The following are equivalent.
1. \(P_w(K)\le P_w(L)\) for every \(K\subseteq L\) containing \(0\).
2. The same holds for all nested pairs with analytically smooth positively curved boundaries and \(\partial K\cap\partial L=\{0\}\).
3. \(w(x)=f(|x|)\) for a nondecreasing function \(f\).

If (3) fails, the counterexample in (2) can be taken to be a sheared oblate ellipsoid and an arbitrarily small analytic support-function perturbation of it. In particular every radial inverse power \(w(x)=|x|^{-a}\), \(0<a<d-1\), violates (2), and \(d=3,a=1\) answers the literal historical entry.

**Priority.** [Csató–Giovagnoli, arXiv:2610.11677, Theorem 1.3 and §3](https://arxiv.org/pdf/2610.11677#page=3) prove the radial sufficiency, with wider radial regularity, by metric projection. Their decreasing-power counterexample compares an origin-centered ball with a degenerate disk for powers sufficiently close to the integrability endpoint, not smooth bodies with a unique tangency at the origin. [Saracco–Stefani, *Math. Nachr.* 297 (2024), Theorem 1.1](https://arxiv.org/pdf/2306.07770#page=1) show that for unrestricted inclusions, with no prescribed anchor, monotonicity forces the weight to be constant. The distinction here is necessity for arbitrary spatial weights on the much smaller class of analytic, uniquely tangent pairs. The familiar radial sufficient argument is recalled for completeness.

## 1. Metric projection gives sufficiency

For convex bodies \(K\subseteq L\), the metric projection \(\pi:\mathbb R^d\to K\) is 1-Lipschitz and maps \(\partial L\) onto \(\partial K\). Indeed, for any \(p\in\partial K\), a supporting outer unit normal \(u\) gives \(\pi(p+tu)=p\) for \(t\ge0\), and this ray meets \(\partial L\). If \(0\in K\), also \(\pi(0)=0\), so \(|\pi(x)|\le |x|\). Thus for nondecreasing radial \(w\) the \(w>t\) part of \(\partial K\) lies in the projection of the \(w>t\) part of \(\partial L\). Hausdorff measure decreases under projection, and integrating these superlevel measures proves \(P_w(K)\le P_w(L)\). The value at the single point \(0\) is immaterial. The same unweighted projection bound, applied to \(K\cap\overline B_r\subseteq\overline B_r\), gives \(\mathcal H^{d-1}(\partial K\cap B_r)=O_d(r^{d-1})\) when \(0\in K\). The growth hypothesis then gives finiteness by summing dyadic annuli.

## 2. Tangency detects all outward directional derivatives

Fix \(x_*\ne0\) and a unit vector \(\nu\) with \(s=x_*\cdot\nu>0\). We show that if \(\nabla w(x_*)\cdot\nu<0\), monotonicity fails in (2). Write \(v=x_*-s\nu\). In the orthogonal coordinates \(y+t\nu\), \(y\perp\nu\), take the ellipsoid
\[
 |y|^2/R^2+(t-s/2)^2/(s/2)^2\le1
\]
and shear by \(y+t\nu\mapsto y+(t/s)v+t\nu\). The body \(K\) has south point \(0\) with normal \(-\nu\), and north point \(x_*\) with normal \(\nu\). At the north point its mean curvature \(H\), with the convention that this is the sum of the principal curvatures, is \((d-1)s/(2R^2)\). Indeed the unsheared top graph is \(t=s-(s/(4R^2))|y|^2+O(|y|^4)\); in the sheared horizontal coordinates centered at \(v\), the new horizontal displacement is \(y+O(|y|^2)\). Its quadratic term therefore does not change.

Take \(R\) so large that
\[
 \Phi(x_*):=H(x_*)\,w(x_*)+\nabla w(x_*)\cdot\nu<0.
\]
Let \(h\) be the support function of \(K\) on the unit sphere, and for an integer \(N\ge1\) put \(h_\varepsilon(u)=h(u)+\varepsilon \psi_N(u)\), where \(\psi_N(u)=(1+u\cdot\nu)^N\). For all sufficiently small \(\varepsilon>0\), \(h_\varepsilon\) is the support function of a real-analytic positively curved body \(K_\varepsilon\): the spherical curvature matrix \(\nabla^2_{\mathbb S}h_\varepsilon+h_\varepsilon I\) remains positive definite. Equivalently, the homogeneous extension is convex and its support parametrization \(X_\varepsilon=h_\varepsilon u+\nabla_{\mathbb S}h_\varepsilon\) has this positive-definite differential on the tangent planes, giving the inverse Gauss map. We have \(K\subseteq K_\varepsilon\), and at \(u=-\nu\) both the perturbation and its first derivatives vanish, so \(X_\varepsilon(-\nu)=0\). If the boundaries meet elsewhere, a supporting normal of \(K_\varepsilon\) at that point would have \(h_\varepsilon(u)=h(u)\); the only such normal is \(-\nu\), which exposes \(0\) alone.

In Gauss coordinates the first variation is
\[
 \left.\frac{d}{d\varepsilon}P_w(K_\varepsilon)\right|_{\varepsilon=0+}
  =\int_{\partial K} \big[H(x)w(x)+\nabla w(x)\cdot u(x)\big]\,\psi_N(u(x))\,dS(x).                \tag{4}
\]
To justify the singular point, write \(\theta=\operatorname{dist}_{\mathbb S}(u,-\nu)\). The inverse Gauss parametrizations are locally uniformly bi-Lipschitz near \(-\nu\), with \(|X_\varepsilon(u)|\asymp\theta\), since they all send \(-\nu\) to \(0\). Also \(\partial_\varepsilon X_\varepsilon=O(\theta)\) and the Gauss area Jacobian and its derivative are bounded. Hence the derivative of the parametrized integrand is \(O(\theta^{-a})\), integrable. The ordinary surface derivative off \(0\) decomposes into the displayed normal term and the tangential divergence \(\operatorname{div}_{\partial K}(w\,\nabla_{\mathbb S}\psi_N)\). Integrate off the normal cap \(\theta<\eta\); its edge has surface codimension-one area \(O(\eta^{d-2})\), and the tangential vector is \(O(\eta^{1-a})\) there. The flux tends to zero as \(\eta\downarrow0\), proving (4).

The coefficient \(\Phi=H w+\nabla w\cdot u\) is strictly negative in a fixed normal cap about \(\nu\). In the Gauss variable \(\Phi(X_0(u))\psi_1(u)\) is integrable against the area Jacobian, even if \(\Phi\) itself is singular at the south point. Outside this cap \(1+u\cdot\nu\le \rho<2\), while on a smaller cap \(1+u\cdot\nu\ge \rho'>\rho\) and \(\Phi\psi_1\) is bounded above by a negative constant. Factoring \(\psi_N=\psi_1(1+u\cdot\nu)^{N-1}\), the positive part of (4) is at most \(C\rho^{N-1}\), and its negative contribution on the smaller cap has magnitude at least \(c(\rho')^{N-1}\). For a large fixed \(N\) the derivative is negative. Then every sufficiently small positive \(\varepsilon\) gives \(P_w(K_\varepsilon)<P_w(K)\).

It follows that (2) forces \(\nabla w(x)\cdot u\ge0\) for every unit \(u\) satisfying \(x\cdot u>0\). Approaching any tangent direction to the sphere through \(x\), and its negative, gives zero tangential derivatives. The spheres are connected for \(d\ge2\), so \(w\) is radial, and taking \(u=x/|x|\) shows that its radial derivative is nonnegative. This proves necessity and the strict counterexample assertion. For example, for the historical \(d=3,\ w(x)=|x|^{-1}\), one can take \(s=2\), \(R=3\), \(v=0\) before the bump: the north-point first-variation density is \(1/9-1/4<0\).