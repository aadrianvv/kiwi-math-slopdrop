# Cones at one fixed interior apex characterize ellipsoids

**Status.** Independently checked within the project; not externally refereed. This is the interior-apex case of the corrected Morales-Amaya conjecture, with the boundary case proved separately. Here an axial symmetry of a cone with apex \(o\) is the orthogonal map fixing a line through \(o\) pointwise and negating its perpendicular subspace. In dimension three this is exactly the rotation by \(\pi\) in the question.

**Theorem.** Let \(d\ge3\), let \(K\subset\mathbb R^d\) be a convex body, and let \(o\in\operatorname{int}K\). Suppose that for every unit vector \(v\) and every sufficiently small \(t>0\) the cone from \(o\) over \(K\cap\{x:v\cdot(x-o)=t\}\) has an axial symmetry. The cut thresholds may depend on \(v\). Then \(K\) is an ellipsoid. Conversely, for an ellipsoid every section with nonempty relative interior cut by a hyperplane through its interior has an axially symmetric cone from every apex outside that hyperplane. In particular the full fixed-interior-apex hypothesis in [Morales-Amaya, arXiv:2604.06553v1, Conjecture 1 and its axis definition in §2](https://arxiv.org/html/2604.06553v1#S2) characterizes ellipsoids, not ellipsoids of revolution.

The proof uses no boundary differentiability or strict convexity, and all limiting arguments can hold each direction fixed.

## 1. The first-order axial tilt

Translate to \(o=0\), and write \(g\) for the Minkowski functional of \(K\), which is convex, positive away from zero, positively homogeneous of degree one, and globally Lipschitz. For unit \(v\) and sufficiently small \(t>0\), the cut has interior points of \(K\) and the cone is precisely
\[
C_g(v,t)=\{x:v\cdot x\ge t g(x)\}.
\tag{1}
\]
Indeed for \(x\ne0\) on the right, the ray through \(x\) meets the cut at \(tx/(v\cdot x)\in K\), and the converse follows by homogeneity. Let \(L\) be a Lipschitz bound for \(g\). For \(tL<1\), the boundary of (1) is the graph over \(v^\perp\) of the unique solution
\[
 x=y+s_t(y)v,\qquad s_t(y)=t g(y+s_t(y)v).
\tag{2}
\]
The right-hand side contracts in \(s\), and the difference of the two sides is strictly monotone in \(s\). The fixed-point equation gives
\[
 |s_t(y)|\le \frac{tL}{1-tL}|y|,\quad
 \operatorname{Lip}(s_t)\le\frac{tL}{1-tL},\quad
 s_t(y)=t g(y)+O(t^2)|y|.
\tag{3}
\]
All constants can be uniform in \(v\).

The spherical link of (1) differs from the hemisphere \(v\cdot x\ge0\) only in a spherical belt of width \(O(t)\). Thus its (unnormalized) spherical first moment is \(c_d v+O(t)\), where \(c_d>0\) is the hemispherical moment. Since a symmetry preserves that moment, it determines the axis and orients a unit axial vector \(a_t=v+O(t)\). Write \(a_t=\alpha_t v+b_t\) with \(b_t\perp v\), so \(b_t=O(t)\) and \(\alpha_t=1+O(t^2)\). The map \(J_t=2a_t a_t^{T}-I\) applied to the boundary point in (2) has perpendicular component
\[
 -y+2b_t\bigl(b_t\cdot y+\alpha_t s_t(y)\bigr)=-y+O(t^2)|y|
\]
and \(v\)-coordinate
\[
 2\alpha_t b_t\cdot y+(2\alpha_t^2-1)s_t(y)
       =s_t(y)+2b_t\cdot y+O(t^3)|y|.
\]
As this point is again on the graph and its Lipschitz constant is \(O(t)\), it follows that
\[
 s_t(-y)-s_t(y)=2b_t\cdot y+O(t^3)|y|
 \qquad(y\perp v).
\tag{4}
\]
Divide (4) by \(t\), take a convergent subsequence of \(b_t/t\), and use (3). This proves the restriction of the odd part
\[
 \ell(y)=\tfrac12\bigl(g(y)-g(-y)\bigr)
\]
to every \(v^\perp\) is linear. Any two vectors lie in one such hyperplane because \(d\ge3\), so \(\ell\) is linear on the ambient space.

Equations (3) and (4) more precisely give \(b_t=-t\,P_{v^\perp}\ell^\sharp+O(t^2)\), where \(\ell^\sharp\) represents the linear form \(\ell\). The even part \(e=(g(x)+g(-x))/2=g-\ell\) is itself a gauge.

## 2. Second order on equators and smoothing

At a point \(y\ne0\) of \(v^\perp\) where \(g\) is differentiable, (2) gives
\[
 s_t(y)=t g(y)+t^2 g(y)D_vg(y)+o(t^2).
\]
The corresponding expansion at \(-y\) holds since \(e\) is even and \(\ell\) linear. In particular \(g(\pm y)=e(y)\pm\ell(y)\), and \(D_vg(\pm y)=\pm D_ve(y)+\ell(v)\). Thus, with \(F=e^2\),
\[
 s_t(-y)-s_t(y)
 =-2t\ell(y)-t^2\bigl(D_vF(y)+2\ell(y)\ell(v)\bigr)+o(t^2).
\tag{5}
\]
Subtract the first-order term from (4), divide by \(t^2\), and take a convergent subsequence of \((b_t+tP_{v^\perp}\ell^\sharp)/t^2\) for this fixed \(v\). Combining with (5), and noting that \(y\mapsto\ell(y)\ell(v)\) is linear, proves that \(D_vF(y)\) at every differentiability point of \(g\) in \(v^\perp\) is the restriction of a linear function of \(y\).

In particular, for almost every \(v\), differentiability holds at almost every unit \(y\in v^\perp\). To see this, the exceptional directions of differentiability have spherical measure zero by Rademacher and homogeneity, and either component of Haar measure on the orthogonal pairs \((v,y)\) is spherical uniform measure. For such a \(v\), write the resulting linear function as \(L_v\cdot y\), with \(L_v\in v^\perp\). A bounded measurable choice is given by
\[
 L_v=(d-1)\int_{\mathbb S^{d-1}\cap v^\perp} y\,D_vF(y)\,d\sigma_v(y),
\tag{6}
\]
where \(\sigma_v\) is probability measure, taking the derivative to be zero off the differentiability set. Formula (6) follows from the uniform second moment of the equator; integrals in measurable local rotation frames give measurability. The derivative and hence the coefficient are uniformly bounded on the sphere.

Let \(F_\epsilon(x)=\int_{\mathrm{SO}(d)}F(Qx)\,\varphi_\epsilon(Q)\,dQ\), for a smooth approximate identity of rotations. Then \(F_\epsilon\) is smooth off the origin, positively homogeneous of degree two, and tends uniformly to \(F\) on the sphere. For fixed \(x\ne0,v\), the derivative in \(v\) can be taken under the integral: \(F\) is uniformly Lipschitz on a surrounding compact annulus, and \(Qx/|x|\) is spherical-uniform under Haar, so differentiability holds for almost every \(Q\). For fixed unit \(v\), \(Qv\) is generic for almost every \(Q\); for each such \(Q\) the linear restriction identity for \(D_{Qv}F(Qy)\) holds at almost every unit \(y\in v^\perp\) by invariance of equatorial measure. Fubini therefore gives
\[
 D_vF_\epsilon(y)=
 \left(\int_{\mathrm{SO}(d)}Q^T L_{Qv}\,\varphi_\epsilon(Q)\,dQ\right)\cdot y
 \qquad(y\perp v,\ y\ne0).
\tag{7}
\]
Here the a.e. equality on the equator extends by smoothness to every unit \(y\) in it, then to every nonzero \(y\) there by homogeneity.

## 3. Third derivatives and the ellipsoid

Set \(T=D^3F_\epsilon(x)\) at \(x\ne0\). Homogeneity gives \(T(x,\cdot,\cdot)=0\). If \(v\perp x\), differentiate (7) twice tangentially to \(v^\perp\) to obtain \(T(v,w,w)=0\) for all \(w\perp v\). On the unit sphere of \(x^\perp\), the tangential derivative of \(w\mapsto T(w,w,w)\) thus vanishes in every tangent direction. That sphere is connected for \(d\ge3\), and the function is odd, so it vanishes identically. Polarization on \(x^\perp\) and the radial annihilation imply \(T=0\) on the ambient space. This holds at every \(x\ne0\), so \(F_\epsilon\) is a quadratic form on the connected punctured space by homogeneity. The uniform limit on the sphere remains a quadratic form: \(e(x)^2=x^T A x\) with \(A>0\).

Thus the original gauge is \(\sqrt{x^TAx}+\ell(x)\). Positivity at both \(x\) and \(-x\) implies \(x^TAx>\ell(x)^2\) away from zero. The condition that this gauge be at most one is equivalent to
\[
 x^TAx-\ell(x)^2+2\ell(x)\le1.
\]
Indeed the quadratic inequality itself forces \(\ell(x)\le1/2\) and so causes no extra solution when squared. Its quadratic part is positive definite, and its sublevel set is an ellipsoid.

The standard converse (also [Seeger–Torki (2020), Theorem 2.4 and §3.4](https://journalofconvexanalysis.com/articles/jca27031/jca27031.pdf#page=6)) has an elementary proof. An ellipsoidal section can be written \(e+A B^{d-1}\) for an injective map \(A\) into the direction of the section plane. For an apex \(p\) not in that plane, \((z,r)\mapsto Az+r(e-p)\) is invertible, and sends the standard Lorentz cone \(r\ge|z|\) to the section cone after translating the apex to zero. The latter is one of the two nappes of a quadratic form of signature \((d-1,1)\). Fixing its negative eigendirection pointwise and negating its perpendicular preserves the form and the same nappe. This is the required axial symmetry. In dimension three any ellipsoid with three different semiaxes consequently refutes the original conclusion “ellipsoid of revolution”, even for an interior apex.

## 4. Priority and scope

- [Bianchi–Gruber (1987), Conjecture 2, p. 344](https://people.dimai.unifi.it/bianchi/lavori/bianchi_gruber_characterization_ellipsoids.pdf#page=1) concerns cones generated by the **whole body** from all apexes on a surrounding topological sphere disjoint from the body. The exterior smooth case in [Soltan's 2019 author survey, §7, Theorem 7.3](https://www.researchgate.net/publication/329744219_Characteristic_properties_of_ellipsoids_and_convex_quadrics_Aequationes_Math_93_2019_no_2_371-413) is attributed to Gruber–Ódor. Neither uses one fixed interior apex and variable planar sections.
- The separate [Gruber–Ódor characterization reported in the same survey, Theorem 12.4](https://www.researchgate.net/publication/329744219_Characteristic_properties_of_ellipsoids_and_convex_quadrics_Aequationes_Math_93_2019_no_2_371-413) assumes a \(C^4\) positive-curvature body and projective centers of all almost-supporting cuts. It does not concern near-central cuts or fix a common Euclidean metric apex.
- The companion all-apex theorem fixes a section and varies its apex, then uses this dimension bound to deal with all boundary apexes. The proof here fixes **one interior point**. The separate fixed-boundary-apex proof covers boundary points. Neither proof addresses the additional stereographic-image hypothesis in Morales-Amaya's Theorem 4.
