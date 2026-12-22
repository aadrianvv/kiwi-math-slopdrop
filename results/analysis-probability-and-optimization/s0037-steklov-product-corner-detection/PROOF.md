# The Steklov spectrum distinguishes every simple polygon from smooth simply connected domains

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

Let \(P\) be a bounded planar domain bounded by a simple polygonal Jordan curve with at least one genuine corner. Angles may be reflex. Let \(L\) be its perimeter and \(0<\sigma_1(P)\le \sigma_2(P)\le\cdots\) be its positive Steklov eigenvalues with multiplicity. Define
\[
 \Delta_N(P)=\sum_{j=1}^{2N}\log\left(\frac{2\pi\lceil j/2\rceil}{L\,\sigma_j(P)}\right).
\]
**Theorem.** \(\liminf_{N\to\infty}\Delta_N(P)>0\). For every bounded smoothly bounded simply connected planar domain the same expression tends to zero. In particular no such polygon is Steklov-isospectral to a smooth simply connected planar domain.

The positive-liminf assertion strengthens the convex-case conclusion of [Dryden–Gordon–Moreno–Rowlett–Villegas-Blas, Conjecture 6.18](https://link.springer.com/article/10.1007/s12220-026-02597-5) (also [arXiv:2604.18977](https://arxiv.org/abs/2604.18977)) for all convex polygons and also for nonconvex simple polygons. Their Theorem 6.1 settles triangles and quadrilaterals, and their §6.2 derives restrictions and generic noncoincidence through the characteristic polynomial. Ali Uyar independently obtained the convex-case non-isospectrality using related finite products on December 20, 2026 ([DOI](https://doi.org/10.5281/zenodo.25442123)); the present result additionally proves a positive liminf for every simple polygon, including reflex corners. The earlier pentagon claims of [Badalov](https://doi.org/10.6084/m9.figshare.35204509) and [He](https://doi.org/10.5281/zenodo.24665919) are noted; their full texts were not available during the audit. Here the actual spectrum is used through a different invariant from the characteristic polynomial; no assertion is made that their characteristic polynomial alone suffices, nor that a zeta-regularized determinant exists for arbitrary polygons. Compare [Kalvin, arXiv:2607.23912](https://arxiv.org/abs/2607.23912), whose corner-dependent determinant is conjectural for the Neumann jump operator on doubled geometries. We use only ordinary finite products on the nonsmooth side, and the classical smooth determinant theorem on the smooth side.

## 1. A finite determinant controls leakage out of boundary Fourier modes

Scale so \(L=2\pi\). Parametrize the boundary by positively oriented arclength \(s\in\mathbb R/(2\pi\mathbb Z)\), and let \(F:\mathbb D\to P\) be a Riemann map, extended homeomorphically to the boundary. Write \(s=q(\theta)\) for the induced circle homeomorphism. In this section the argument uses only the energy equivalence established below, not detailed corner asymptotics.

Let \(H=L^2_0(ds/(2\pi))\) and let \(\mathcal V=H^{1/2}(\partial P)/\mathbb C\) be the complex boundary energy space, with inner product given by \(1/(2\pi)\) times the Dirichlet inner product of harmonic extensions to \(P\). This norm is equivalent to the homogeneous \(H^{1/2}\) norm in arclength coordinates. Indeed \(P\) is Lipschitz, so the trace and extension theorems and Poincaré modulo constants give the two estimates for minimal extension energy; boundary \(H^{1/2}\) is the arclength \(H^{1/2}\) space by the chord–arc equivalence for a simple finite polygon, or by local Lipschitz boundary charts. In particular the map \(R:\mathcal V\to H\) taking the zero-arclength-mean representative is compact, one-to-one, and dense-range. Conformal invariance of the two-dimensional Dirichlet integral identifies \(\mathcal V\) isometrically with the disk boundary space \(\dot H^{1/2}(d\theta)\) by pullback \(u(s)\mapsto u(q(\theta))\). For instance one can first use continuous smooth arclength data and their harmonic extensions, then complete; the reverse map is obtained from continuous smooth circle data and their extensions. Finite energy modulo constants and equivalence of the trace norm hold on both Lipschitz domains.

On the circle let \(J_\theta\) have Fourier multiplier \(\operatorname{sgn}(k)\), \(k\ne0\). It is a self-adjoint involution for the energy norm (which is diagonal with weights \(|k|\)). Let \(J\) denote its conjugate on \(\mathcal V\). The identity
\[
 \langle Ju,v\rangle_{\mathcal V}
   =\frac1{2\pi}\int_0^{2\pi}(-i\partial_s u)\bar v\,ds \tag{1}
\]
holds in the sense of the \(H^{-1/2},H^{1/2}\) pairing. On the disk it is the Fourier identity \(|k|\operatorname{sgn}(k)=k\). Passing to \(s\) is the chain rule and change of variables for the absolutely continuous increasing \(q\), first for smooth arclength data. That \(q\) is absolutely continuous follows, for example, from the local corner description in §2 and ordinary reflection away from vertices. Density gives the identity on the energy space.

Let \(A=RR^*\) on \(H\), the compact inverse of the Steklov operator restricted to the orthogonal complement of constants. Indeed \(R^* h\) solves the weak harmonic energy equation with right side \(\langle h,Rv\rangle_H\). Define \(B=RJR^*\). By \(J^2=I\) and (1), \(B\) is the compact signed inverse of \(-i\partial_s\) on \(H\): the class \(JR^*h\) solves the derivative equation with right side \(h\). Thus \(B e^{iks}=k^{-1}e^{iks}\) for every nonzero integer \(k\).

The polar decomposition gives \(R=A^{1/2}U\) for a unitary \(U:\mathcal V\to H\) (both initial and final closed spaces are full), and
\[
 B=A^{1/2} S A^{1/2},\qquad S=UJU^*.
\]
Here \(S\) is a self-adjoint involution. Let \(E_N=\operatorname{span}\{e^{iks}:0<|k|\le N\}\subset H\), and \(F_N=A^{1/2}E_N\). Denote by \(A_{E_N}\) the orthogonal compression of \(A\) to \(E_N\), and by \(S_{F_N}\) the orthogonal compression of \(S\) to \(F_N\). The injective map \(A^{1/2}:E_N\to F_N\) has Gram matrix \(A_{E_N}\). Taking determinants in the compression of \(B=A^{1/2}SA^{1/2}\) therefore gives
\[
 \prod_{j=1}^{2N}\lceil j/2\rceil^{-1}
    =|\det B_{E_N}|
    =\det(A_{E_N})\,|\det S_{F_N}|
    \le \left(\prod_{j=1}^{2N}\sigma_j(P)^{-1}\right)|\det S_{F_N}|. \tag{2}
\]
The last inequality is the min–max bound on the ordered eigenvalues of a positive compression. Since \(S_{F_N}\) is a contraction, this proves \(\Delta_N\ge-\log|\det S_{F_N}|\ge0\).

If a sequence \(N\to\infty\) had \(\Delta_N\to0\), the smallest singular value of \(S_{F_N}\) would tend to \(1\): every singular value is at most \(1\), and their product tends to \(1\). Since \(S\) is an isometry, this says
\[
 \sup_{v\in F_N,\ \|v\|=1}\operatorname{dist}(Sv,F_N)\longrightarrow0. \tag{3}
\]
Under \(U^*\), \(F_N\) becomes \(R^*E_N\), which equals \(JG_N\) where \(G_N\subset \mathcal V\) is the space of classes of the same arclength modes. To see this, \(RJR^* e^{iks}=k^{-1}e^{iks}\) and \(R\) is injective. Since \(J\) is an isometric involution, (3) is equivalent to the corresponding estimate for \(J\) and \(G_N\) in \(\mathcal V\). Let \(\Pi_N\) be ordinary arclength Fourier truncation to \(|k|\le N\), and \(H_\theta=-iJ_\theta\) the circle Hilbert transform; write \(T\) for its arclength conjugate. The equivalence of energy and standard homogeneous arclength norms, and the best-approximation property of Fourier projection in the latter norm, now give
\[
 \big\|(I-\Pi_N)T\Pi_N\big\|_{\dot H^{1/2}(ds)\to\dot H^{1/2}(ds)}\longrightarrow0 \tag{4}
\]
along the proposed sequence. All these assertions are modulo constants, which Fourier truncation keeps.

## 2. Every genuine corner leaks through the frequency cutoff

Choose a vertex of interior angle \(\alpha\in(0,2\pi)\setminus\{\pi\}\), at \(s=\theta=0\). Set \(\gamma=\alpha/\pi\), \(\beta=1/\gamma\ne1\), and \(g_\beta(x)=\operatorname{sgn}(x)|x|^\beta\). Locally, for \(d>0\),
\[
 q(\theta)=d\,\operatorname{sgn}(\theta)|\theta|^\gamma(1+O(|\theta|)),
 \qquad q'(\theta)\asymp |\theta|^{\gamma-1}\quad(\theta\ne0). \tag{5}
\]
For clarity, after a rotation about the vertex \(p\), the map \((F(z)-p)^{1/\gamma}\), with branch in its local wedge, maps the nearby portion of the disk to a half-plane, and extends analytically across the prevertex by reflection. The extension is locally injective: the original map is injective on the inner side, its reflection on the outer side, their images lie in the disjoint half-planes, and the boundary segment is mapped injectively to their common line. Its derivative is thus nonzero at the prevertex. On the adjacent straight edges \(|F(e^{i\theta})-p|=|q(\theta)|\), proving (5) with the same constant on both sides. At other vertices the corresponding positive powers hold. In particular \(q\) is globally Hölder of some positive exponent on circle charts.

Pick an even real Schwartz function \(f\) whose Fourier transform is a smooth, even, nonnegative, nonzero function compactly supported in \((-1,1)\). We use \(\widehat f(\xi)=\int e^{-ix\xi}f(x)\,dx\). Then \(f(0)>f(x)\) for \(x\ne0\) and \(f''(0)<0\) by the cosine integral. Define
\[
 f_N(s)=\sum_{m\in\mathbb Z}f(N(s+2\pi m)).
\]
Its circle Fourier coefficients are \((2\pi N)^{-1}\widehat f(k/N)\); therefore it lies in the \(\Pi_N\) range with bounded \(\dot H^{1/2}\) norm. Put \(h_N=T f_N\), choosing as representative the ordinary Hilbert transform in the conformal angle pulled back to \(s\). The choice of constant does not matter below.

We claim that \(h_N\) are uniformly bounded and, for every fixed real \(x\),
\[
 h_N(x/N)\longrightarrow h(x)
   :=\big[H_{\mathbb R}(f\circ g_\beta^{-1})\big] (g_\beta(x)), \tag{6}
\]
where \(H_{\mathbb R}F(w)=\pi^{-1}\operatorname{pv}\int_{\mathbb R}F(v)/(w-v)\,dv\). Here and below \(h_N\) is periodic in its argument. We give the localization details to account for the singular coordinate change. Take a smooth cutoff in \(\theta\) near zero contained in the chart of (5). The cutoff part of \(f_N(q(\theta))\) has \(L^1(d\theta)\) norm \(O(N^{-\beta})\), by (5) or substitution \(s=q(\theta)\) and the bound \(|d\theta/ds|\le C|s|^{\beta-1}\). Outside the cutoff the periodic argument \(q(\theta)\) stays a fixed distance from \(0\), and every derivative of \(f_N(s)\) there is \(O(N^{-M})\) for every \(M\). Thus the remainder has global \(C^\eta\) norm \(O(N^{-M})\) for some \(\eta>0\), using the global Hölder property of \(q\), and its circle Hilbert transform is uniformly negligible (subtract its value in the singular integral).

Put \(\epsilon_N=d^{-\beta}N^{-\beta}\). In \(w=\theta/\epsilon_N\) coordinates the cutoff part converges locally uniformly to
\[
 F_0(w)=f(g_\beta^{-1}(w)),
\]
by (5), and is bounded in magnitude by \(C_M(1+|w|^\gamma)^{-M}\) for any fixed \(M\). These bounds apply after extending the cutoff part by zero in the lifted \(w\) coordinate. It has uniform Hölder modulus of exponent \(\min(\gamma,1)\) for \(w\)-increments at most one. Indeed differentiation off \(w=0\) gives, for the main period term, the bound \(C_M|w|^{\gamma-1}(1+|w|^\gamma)^{-M}\) by (5); cutoff derivatives are harmless, as are the other period terms, which obey the same bound with rapidly decaying coefficients on this chart. Integrating this derivative over an interval gives the bound also through zero. Rescaling back gives modulus \(C(|u|/\epsilon_N)^{\min(\gamma,1)}\) for angular increments \(|u|\le\epsilon_N\), globally for this cutoff input. In the circle Hilbert integral, the region \(|u|\le\epsilon_N\) is consequently uniformly bounded by subtracting the central value, and the rest is bounded by \(C\epsilon_N^{-1}\) times its \(L^1\) norm. This proves the claimed uniform bound on \(h_N\).

Finally \(q^{-1}(x/N)/\epsilon_N\to g_\beta(x)\). At this argument in the Hilbert integral rescale \(\theta=\epsilon_N w\), and use \(\epsilon_N \cot(\epsilon_N a/2)\to 2/a\) for \(a\ne0\). Away from the evaluation point and infinity, local uniform convergence gives the limiting integral. A radius-\(r\) neighborhood of the evaluation point has truncated principal value bounded by \(C r^{\min(\gamma,1)}\), by the uniform Hölder modulus and oddness of the local kernel after subtracting its value. The complementary distant-\(w\) tail is controlled by the displayed rapid power bound and \(|\epsilon_N\cot(\epsilon_N a/2)|\le C/|a|\) on the small angular chart. This proves (6), including evaluation at \(x=0\).

Suppose (4) held along a subsequence. For any Schwartz test function \(\psi\) with smooth compactly supported Fourier transform outside \([-1,1]\), let \(\psi_N\) be its analogous periodization. Its low modes vanish, and \(N\psi_N\) has uniformly bounded \(\dot H^{-1/2}\) norm on the circle: the coefficients are fixed samples of \((2\pi)^{-1}\widehat\psi(k/N)\), supported at \(|k|\asymp N\), with weights \(1/|k|\) in the squared norm. Since \(f_N\) has bounded energy norm, (4) implies
\[
 N\int_{-\pi}^\pi h_N(s)\overline{\psi_N(s)}\,ds\longrightarrow0.
\]
On the other hand changing variables and unfolding the periodization gives the integral \(\int_{\mathbb R}h_N(x/N)\overline{\psi(x)}\,dx\), tending by (6) and the uniform bound to \(\int h\bar\psi\). Thus the distributional Fourier transform of \(h\) would be supported in \([-1,1]\). A distribution of compact Fourier support is real analytic on the real line by the Paley–Wiener–Schwartz theorem. The next step contradicts this.

## 3. The limiting profile is not analytic

The function \(F_0\) is real and even. On the positive half-line near zero set \(\rho=2/\beta\) and \(a=f''(0)/2\ne0\); then
\[
 F_0(y)=f(0)+a y^\rho+O(y^{2\rho}),\qquad
 F_0'(y)=a\rho y^{\rho-1}+O(y^{2\rho-1}).
\]
By evenness, for \(w>0\),
\[
 H_{\mathbb R}F_0(w)=\frac{2w}{\pi}\int_0^\infty
                   \frac{F_0(y)-F_0(w)}{w^2-y^2}\,dy. \tag{7}
\]
Indeed pairing \(y\) with \(-y\) gives this kernel, and the principal value of the constant term is zero. The remaining integral is ordinary by differentiability at \(w\).

* If \(\rho<1\), put \(y=wz\) and divide (7) by \(w^\rho\). Dominated convergence gives the nonzero limit \(\frac{2a}{\pi}\int_0^\infty(z^\rho-1)/(1-z^2)\,dz\). For domination away from \(1\) use \(|F_0(y)-F_0(0)|\le C y^\rho\) globally; near \(1\) use the derivative estimate. The integrand has one strict sign and is integrable for \(0<\rho<1\). Oddness then gives \(h(x)\sim c\,\operatorname{sgn}(x)|x|^2\) on the two sides of zero, for \(c\ne0\), not an odd analytic function.
* If \(\rho=1\), integrate on \([2w,\delta]\) for fixed small \(\delta\): the integrand in (7) is \(-a/(w+y)+O(1)\) there. The intervals \([0,2w]\) and \([\delta,\infty)\) contribute \(O(1)\) to the integral, using bounded derivative near zero for the first. Hence \(H_{\mathbb R}F_0(w)=-(2a/\pi)w\log(1/w)+O(w)\). Here \(\beta=2\), so \(h(x)\) is likewise nonanalytic after substituting \(w=g_\beta(x)\).
* If \(\rho>1\), the integral in (7) tends to \(\int_0^\infty(f(0)-F_0(y))/y^2\,dy>0\). For \(y\ge2w\), dominated convergence follows from the \(O(y^\rho)\) numerator near zero and boundedness at infinity. For \(y<2w\) the derivative bounds the integral by \(O(w^{\rho-1})\). Positivity follows from the strict maximum of \(f\). Thus \(h(x)\sim c\,\operatorname{sgn}(x)|x|^\beta\) on the two sides, where \(c\ne0\) and \(0<\beta<2\), \(\beta\ne1\). This is not analytic at zero.

This contradicts (4) on every sequence \(N\to\infty\). In view of (2)–(4) and \(\Delta_N\ge0\), it proves \(\liminf\Delta_N(P)>0\).

## 4. Smooth spectral comparison

For a bounded smooth simply connected domain of perimeter \(2\pi\), its ordered positive Steklov spectrum satisfies \(\sigma_j=\lceil j/2\rceil+O(j^{-\infty})\), by [Girouard–Parnovski–Polterovich–Sher, Theorem 1.4](https://arxiv.org/pdf/1311.5533#page=2) (earlier planar results are credited there). Its zeta-regularized positive Steklov determinant equals its perimeter by [Edward–Wu, *Determinant of the Neumann Operator on Smooth Jordan Curves*](https://doi.org/10.1090/S0002-9939-1991-1031662-0), also [Guillarmou–Guillopé, Theorem 1.1 and the disk computation](https://arxiv.org/pdf/math/0701727#page=3). The equal-perimeter round disk has the same determinant. The zeta difference with that disk is the entire function given by the absolutely locally uniformly convergent paired series
\(\sum_{j\ge1}(\sigma_j^{-z}-\lceil j/2\rceil^{-z})\); convergence and termwise differentiation follow from the superpolynomial pairing. Its derivative at zero equals \(\lim_N\Delta_N\) and is zero by determinant equality. This proves the smooth assertion. Perimeter is itself determined by the leading Weyl law, valid for these Lipschitz polygons as well as smooth domains (e.g. [Karpukhin–Lagacé–Polterovich, Theorem 1.1](https://link.springer.com/article/10.1007/s00205-023-01912-6)). Thus equality of the unscaled spectra would force equal perimeters and contradict the two different product limits.
