# No equivariant selector for \(L^p\)-optimal isometries unless \(p=2\)

Research draft, not externally refereed.

**Theorem.** In every \(d\ge2\) and for every finite \(1\le p<\infty\), an isometry-equivariant selector associated with the support-function distance
\[
 \rho_p(A,B)=\left(\int_{S^{d-1}}|h_A(u)-h_B(u)|^p\,d\sigma(u)\right)^{1/p}
\]
exists on convex bodies if and only if \(p=2\). For \(1<p\ne2\) nonexistence holds already for smooth positive-curvature bodies of constant width, by comparing a single near-ball body with centered balls. The two comparator radii can be prescribed as \(1\) and any \(R\ne1\), \(R>0\); thus all the bodies in conflicting comparisons can be arbitrarily close to the unit ball. The obstruction does not require the selector to select a point inside the body.

This answers [Moszyńska, *Open Problem Session*, Banach Center Publ. 84 (2009), no. 13, p. 221](https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=5) for \(p>2\), with the same conclusion below two. “Associated” requires \(s(f(A))=s(B)\) for every isometry \(f\) giving a closest placement of \(A\) to \(B\). The same-volume paper [Herburt–Moszyńska](https://doi.org/10.4064/bc84-0-7) gives the support-function metric as above, treats existence of optimal isometries for \(p\ge2\), and proves nonexistence of an associated selector for the **Hausdorff** metric on strictly convex bodies. Their Theorem 2.4 already uses two different ball radii against one body in the Hausdorff setting. That comparator framework is prior; the balanced perturbation and exclusion at every finite \(p\ne2\) are new. The \(p=2\) case is Arnold's classical Steiner-point result, cited in both sources.

## 1. A single balanced odd perturbation

Fix an axis \(e\). Write \(t=u\cdot e\), and use normalized or unnormalized spherical area consistently. On the positive hemisphere the measure \(t\,d\sigma(u)\) pushed to \(t\in[0,1]\) is a constant multiple of Lebesgue measure in the coordinate
\[
 z=1-(1-t^2)^{(d-1)/2}.
\]
Choose disjoint intervals \((z_+,z_++\ell)\), \((z_-,z_-+2\ell)\) strictly inside \((0,1)\), and one nonnegative nonzero \(C^\infty\) bump \(\eta\) supported in \((0,1)\). Put
\[
 f(u)=2\eta((z-z_+)/\ell)-\eta((z-z_-)/(2\ell))\quad(t>0)
\]
and extend oddly in \(t\). This gives a smooth zonal function, since it vanishes near \(t=0\) and \(|t|=1\). By axial symmetry, \(\int f(u)u\,d\sigma(u)=0\), because the axial component is proportional to \((2\ell-2\ell)\int\eta\). On the other hand
\[
 \int |f(u)|^{p-2}f(u)u\,d\sigma(u)
   = c_d\,e\,\ell(2^{p-1}-2)\int_0^1\eta^{p-1}\ne0\qquad(1<p\ne2)
 \tag{1}
\]
with \(c_d>0\). Thus the same \(f\) works for every such \(p\). For small positive \(\varepsilon\), \(h_{K_\varepsilon}=1+\varepsilon f\) is a support function with positive spherical curvature-radius matrix, so \(K_\varepsilon\) is smooth and has positive curvature. Since \(f\) is odd its width is constantly two.

## 2. The comparator contradiction

For a ball \(RB^d\) the minimum over all rigid motions of \(K_\varepsilon\) equals the minimum over translations alone: rotate the entire comparison back about the ball's center. A unique optimal translation \(v_R\) exists for \(1<p<\infty\) by coercivity and strict convexity of
\[
 E_R(v)=\int |1-R+\varepsilon f(u)+v\cdot u|^p\,d\sigma(u).
\]
In particular translation by \(v_R\) is optimal among all isometries, not just among translations. An equivariant associated selector would have \(s(RB^d)=0=s(K_\varepsilon+v_R)=s(K_\varepsilon)+v_R\); hence \(v_R\) would have to be the same vector \(v\) for every \(R\).

For such a fixed \(v\), stationarity says \(\int |1-R+b|^{p-2}(1-R+b)u\,d\sigma=0\), where \(b(u)=\varepsilon f(u)+v\cdot u\). Let \(r=R-1\) tend to infinity. Uniformly in \(u\), the scalar integrand coefficient is \(-r^{p-1}+(p-1)r^{p-2}b+O(r^{p-3})\). The constant term integrates to zero against \(u\); dividing by \(r^{p-2}\) gives \(\int b(u)u\,d\sigma=0\) and hence \(v=0\) by the first-moment balance of \(f\) and the positive definite spherical covariance of \(u\). But stationarity at \(R=1,v=0\) contradicts (1).

In fact any fixed \(R\ne1\) suffices paired with \(R=1\), if \(\varepsilon\) is small. At \(R=1\) homogeneity gives \(v_1(\varepsilon)=\varepsilon v_1(1)\) with the nonzero vector \(v_1(1)\) defined by the same scalar minimization (whether or not \(1+f\) is itself a support function). At fixed \(R\ne1\) the stationarity equation near \((\varepsilon,v)=(0,0)\) is smooth since its scalar argument stays away from zero. Its derivative in \(v\) is \((p-1)|1-R|^{p-2}\int uu^T\,d\sigma\) and its derivative in \(\varepsilon\) is zero. The implicit function theorem and strict convexity give \(v_R(\varepsilon)=o(\varepsilon)\), establishing the claimed near-ball version.

For \(p=1\), any translated smaller ball contained in a larger centered ball is optimal: the sign is constant in the integrand and the triangle inequality lower bound from \(|\int(h_A-h_B)d\sigma|\) is attained. Translations with noncoincident centers contradict equivariant association. For \(p=2\), orthogonality to the first spherical harmonics at an optimal translation says exactly that the Steiner points coincide; the same test against a ball forces any equivariant associated selector to be the Steiner point. In dimension one (intervals) the midpoint works for \(1<p<\infty\) by symmetry and strict convexity of the translation objective, explaining the \(d\ge2\) restriction.