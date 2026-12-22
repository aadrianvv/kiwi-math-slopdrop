# Dwyer's mean Delaunay count: exact finite-boundary term under outer-ball support

**Research draft, 19 December 2026.** [Dwyer (1991), Theorem 1](https://link.springer.com/content/pdf/10.1007/BF02574694.pdf#page=8) and [equation (2.3)](https://link.springer.com/content/pdf/10.1007/BF02574694.pdf#page=13) derives the exact leading mean inside the Euclidean ball; [p. 365](https://link.springer.com/content/pdf/10.1007/BF02574694.pdf#page=23) conjectures the same leading coefficient for a uniform sample in any convex body. [Bienkowski–Damerow–Meyer auf der Heide–Sohler (2005)](https://pure.tue.nl/ws/portalfiles/portal/2099521/355791636371573.pdf#page=174) prove linear order for the cube, not the limiting coefficient. We prove Dwyer's leading formula and a universal surface term for convex bodies with a uniform supporting **outer** ball, without requiring smoothness or an inner rolling radius. This contains all \(C^2_+\) bodies and nonsmooth lenses, but not flat facets. The unrestricted conjecture is not asserted. We address geometric counts, not algorithm complexity.

Let \(K\subset\mathbb R^d\), \(d\ge2\), be compact, convex and full-dimensional, with the following condition for some \(R<\infty\):
\[
                K\subset B(p-Ru,R)
       \quad\text{for every }p\in\partial K,\ u\text{ an outward unit normal at }p. \tag{1}
\]
Take \(n\) uniform independent sites in \(K\), or a uniform Poisson sample of mean \(n\). Let \(D_n\) count the \(d\)-simplices of the ordinary Delaunay triangulation of the finite sample in all of \(\mathbb R^d\); let \(D_n^{\rm out}\) count exactly those whose circumcenters are strictly outside \(K\). Put \(m=d-1\), \(\omega_d=|B^d|\), and
\[
 w(a)=|\{y\in B^d:y_d\le a\}|,\qquad
 J(a)=\int_{(S^{d-1}\cap\{u_d\le a\})^{d+1}}\!
             |\operatorname{conv}(u_0,\dots,u_d)|\,d\sigma^{d+1}(u).
\]
Here \(\sigma\) is ordinary sphere area, and the simplex volume in \(J\) is \(d\)-dimensional. Define
\[
 A_d=\frac{\Gamma(d)J(1)}{d(d+1)\omega_d^d},\quad
 Q_d(a)=\frac{\Gamma(d+1/d)}{d(d+1)}\,\frac{J(a)}{w(a)^{d+1/d}}\quad(-1<a\le1),\quad
 b_d=\int_{-1}^1\{Q_d(a)-{\bf1}_{a\ge0}Q_d(1)\}\,da,\quad
 b_d^{\rm out}=\int_{-1}^0 Q_d(a)\,da.
\]

**Theorem.** In both sampling models,
\[
 \mathbb ED_n=A_d n+b_d\,\mathrm{Per}(K)(n/|K|)^{(d-1)/d}+o(n^{(d-1)/d}),\qquad
 \mathbb ED_n^{\rm out}\sim b_d^{\rm out}\,\mathrm{Per}(K)(n/|K|)^{(d-1)/d}. \tag{2}
\]
These integrals are finite and \(b_d^{\rm out}>0\). The leading \(A_d\) is Dwyer’s constant (2.3), the whole-space intensity of top Delaunay simplices for rate-one Poisson input. The exterior assertion includes every circumradius and center, rather than a bounded-center proxy. We do not assume the signed coefficient \(b_d\) is nonzero: in \(d=2\) it vanishes by the planar Euler count and the order \(n^{1/3}\) for the mean hull vertex count in the disk.

For completeness, (1) holds for a compact intersection of radius-\(R\) balls with nonempty interior, including lenses. At \(p\) the active ball normals generate the normal cone: if they did not contain a given normal in their nonnegative span, strict separation followed by a small shift of the separating direction toward a fixed interior point gives a direction increasing the alleged support coordinate and strictly entering all active balls. Compactness of the centers then gives a short step staying in every ball, a contradiction. Normalize a nonnegative combination of the active unit normals, \(\sum_i\lambda_i u_i\) with weights of sum one. Since each satisfies \(2R\,u_i\cdot(y-p)+|y-p|^2\le0\) and \(|\sum_i\lambda_i u_i|\le1\), its unit normalization satisfies the same bound. For \(C^2_+\) bodies, a uniform local lower bound for \(-u\cdot(y-p)/|y-p|^2\) on boundary pairs follows from positive curvature; off the diagonal it follows from strict convexity and compactness. This gives (1) on the boundary and then on \(K\) by convexity.

## 1. Spherical formula and an exterior all-radii bound

Put \(T=(n/|K|)^{1/d}\) and dilate to \(K_T=TK\) at rate one. Write \(V(z,r)=|K_T\cap B(z,r)|\), \(S(z,r)=\mathcal H^{d-1}(K_T\cap\partial B(z,r))\). The expected Poisson count has center density
\[
 \Phi_T(z)=\frac1{d+1}\int_0^\infty r^{-d}e^{-V(z,r)}
          \int_{(K_T\cap\partial B(z,r))^{d+1}}\!
               |\operatorname{conv}(y_0,\dots,y_d)|\,dS(y_0)\cdots dS(y_d)\,dr. \tag{3}
\]
This is Mecke and the spherical change of variables \(y_i=z+ru_i\). Its tangential Jacobian is \(r^{d^2-1}\), and the remaining normal determinant from \(z,r\) is \(|\det(u_i,1)_{i=0}^d|=d!|\operatorname{conv}(u_i)|\). Divide by \((d+1)!\) for unordered sites and rewrite using physical sphere area and volume to get (3). General position holds almost surely. In particular any restriction of the circumcenters just restricts the \(z\)-integral.

Let \(z\) be exterior and \(p\) its unique nearest point of \(K_T\). Set \(t=|z-p|\), \(u=(z-p)/t\), and \(r=t+h\) for a sphere meeting \(K_T\), where \(0<h\le\operatorname{diam}(K_T)\) except for null tangencies. Set \(M_r=\min(r,T)\); all constants below may depend on \(K,d\). Each sphere point \(y\in K_T\) lies on the near hemisphere in direction \(-u\), since \(u\cdot(y-p)\le0\). Its depth \(-u\cdot(y-p)\) is at most \(h\). From (1), \(|y-p|^2\le C T h\); from the sphere cap, its transverse displacement has squared norm at most \(2rh\). Thus the patch on the sphere has angular radius \(O(\sqrt{hM_r}/r)\) and area at most \(C(h M_r)^{m/2}\). The heights over the plane through \(p\) perpendicular to \(u\) vary over a range at most \(C h M_r/r\): use \(r(1-\cos\theta)\le r\sin^2\theta\) for the near hemisphere.

Two consequences of convexity improve these crude patch estimates:

* The cone from \(p\) to \(K_T\cap\partial B(z,r)\) is in the lens, and the normal component \((y-p)\cdot(y-z)/r\) on the sphere is at least \(r-t=h\). Distinct sphere points give disjoint cone rays because \(p\) is strictly inside the sphere. The cone volume formula gives \(S\le dV/h\).
* A dilation of a fixed interior ball of \(K_T\) toward \(p\), by factor \(h/(C T)\), gives an interior ball of radius \(c h\) in the lens: the whole copy is within distance \(h/2\) of \(p\). Hence if \(P\) is the \((d-1)\)-volume of the lens projection perpendicular to \(u\), then \(V\ge c h P\) by taking convex combinations of a vertical segment in this ball with points above every point of the projection. Every simplex in (3) lies over this same projection and in the height range just bounded, so its volume is at most \(C(M_r/r)V\).

Optimizing \(S\le\min(C(hM_r)^{m/2},dV/h)\) in \(h\) gives \(S\le C (M_r V)^{m/(d+1)}\). Also \(dV=S\,dr\) by radial coarea. Thus for \(t\ge1\)
\[
 \Phi_T(z) \le C\int r^{-d-1}M_r S^d V e^{-V}dV
 \le C\begin{cases}
 t^{-2d/(d+1)},&1\le t\le T,\\
 t^{-d-1}T^{\,1+dm/(d+1)},&t>T .
 \end{cases} \tag{4}
\]
For the last inequality bound \(r^{-d-1}\min(r,T)^{1+dm/(d+1)}\) at \(r=t\), where it is largest, and integrate the gamma moment. This accounts even for extremely remote exterior centers. The outside coarea layer has surface area \(\mathrm{Per}(K_T+tB^d)\le C(T+t)^m\), by perimeter monotonicity for convex bodies. Thus after division by \(T^m\) the expected count of exterior centers with \(t>H\) has \(\limsup\) bounded by \(C\int_H^\infty t^{-2d/(d+1)}dt\): the \(t>T\) part has normalized bound \(CT^{-m/(d+1)}\), since its remaining exponent in \(t\) is \(-2\). This tends to zero as \(H\to\infty\).

## 2. Interior and boundary layers, with no smoothness assumption beyond (1)

For \(z\) in \(K_T\), the integrand in (3) agrees with the full-space integrand when \(r<\operatorname{dist}(z,\partial K_T)\). For \(r\le\operatorname{diam}(K_T)\), homothety of a fixed inscribed ball toward \(z\) gives \(V(z,r)\ge c r^d\); at larger \(r\) no sphere points contribute. In unscaled angles the integrand is bounded by \(C r^{d^2-1}e^{-c r^d}\). Consequently \(|\Phi_T(z)-A_d|\le C e^{-c'(\operatorname{dist}(z,\partial K_T))^d}\). The same integrand bound holds for exterior centers of bounded \(t\) when \(r>2t+1\), by the inscribed-ball construction of §1 and \(r-t\ge r/2\). This gives uniform radius domination for all centers in any bounded boundary layer.

Take an interior origin with \(r_0B^d\subset K\subset R_0B^d\), and write \(p=\rho(\omega)\omega\) for its Lipschitz radial boundary parametrization. The points \(z=(T\rho(\omega)+v)\omega\) give signed radial height \(v\). Their distance to the boundary is between \(c|v|\) and \(|v|\), as long as \(z\) is in the radial chart: inside use the inscribed-ball homothety and outside use any supporting normal with \(u\cdot\omega\ge r_0/R_0\). Hence the interior exponential difference bound and the exterior tail (4) allow restriction to bounded \(|v|\) at normalized error tending to zero as the height cutoff grows. For a.e. \(\omega\) the boundary at \(p\) has a unique tangent plane. Then \(K_T-Tp\) converges locally to its tangent halfspace (the tangent-plane first-order approximation of a differentiable convex Lipschitz graph). With fixed \(v\), bounded-sphere angular indicators and lens volumes converge to those of that halfspace; its tangent-plane intersection has angular area zero. The radius domination gives \(\Phi_T(z)\to F(v\,u\cdot\omega)\), where the halfspace profile \(F\), at signed exterior height \(t\), is
\[
 F(t)=\frac1{d+1}\int_0^\infty r^{d^2-1} J(-t/r)\exp[-r^d w(-t/r)]\,dr,
\]
with zero integrand if \(-t/r\le-1\). For \(-t/r\ge1\) take the constant full-cap values. The scaled radial volume element is \(T^{-m}(T\rho+v)^m\,dv\,d\omega\to\rho^m\,dv\,d\omega\), and \(d\mathcal H^m(p)=\rho^m/(u\cdot\omega)\,d\omega\). Changing \(v\) to \(t=v\,u\cdot\omega\) therefore gives exactly the surface-area factor. Apply dominated convergence first to a bounded radial layer, then remove the cutoff using the above bounds (also valid directly for the halfspace profile). This yields the correction \(\mathrm{Per}(K)\int_{\mathbb R}(F(t)-A_d{\bf1}_{t<0})dt\), and the exterior term \(\mathrm{Per}(K)\int_0^\infty F(t)dt\), both multiplied by \(T^m\). Now substitute \(a=-t/r\) and integrate in \(r\), obtaining the displayed \(b_d,b_d^{\rm out}\). The interior difference is supported on \(-1\le a\le1\) before radial integration, and the same exponential/layer bounds justify absolute integrability. \(J(a)>0\) for every \(a>-1\), which makes the exterior constant strictly positive.

## 3. Fixed count

In (3) for exactly \(n\) points the Mecke factor is multiplied by \((n)_{d+1}/n^{d+1}=1+O(n^{-1})\), and \(e^{-V}\) is replaced by \((1-V/n)^{n-d-1}\) for \(0\le V\le n\). Its difference from \(e^{-V}\) is uniformly bounded by \(C n^{-1}(1+V)^2e^{-cV}\) for large \(n\), from the logarithm expansion on \(V\le n/2\) and exponential bounds above it. All center estimates above hold unchanged with \(e^{-V}\) replaced by a polynomial times \(e^{-cV}\): the exterior argument still integrates a gamma moment, and the interior long-radius tail is still exponential. The total comparison error is \(O(T^d/n)=O(1)\), \(o(T^m)\). This proves (2) for the literal fixed-size model as well.
