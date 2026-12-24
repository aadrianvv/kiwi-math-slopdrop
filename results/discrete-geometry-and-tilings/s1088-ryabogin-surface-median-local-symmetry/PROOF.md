# Surface-bisecting maximal sections: local symmetry around the ball

**Theorem.** For every \(d\ge3\), let \(k=\lceil d/2\rceil\) (in particular, \(k=2\) in dimensions three and four). There is \(\varepsilon_d>0\) with the following property. If a convex body in \(\mathbb R^d\), after a translation and uniform scaling, has \(\|\rho_K-1\|_{C^k(S^{d-1})}\le\varepsilon_d\), and in each direction one maximum-volume hyperplane section bisects the surface area of the body, then \(K\) is centrally symmetric. More generally, after fixing the translation as in §1, if \(t_S(u)\) is the surface-area median height, then
\[
 \big\|(\rho_K^{\,d-2})_{\rm odd}\big\|_{H^{2-d/2}(S^{d-1})}
 \le C_d\big\|\partial_t A_K(u,t_S(u))\big\|_{L^2(du)},
 \qquad A_K(u,t)=|K\cap\{x:u\cdot x=t\}|_{d-1}.
 \tag{1}
\]
The right side measures failure of the median to be a stationary slice. The conclusion is a local answer, not the general answer to [Ryabogin–Yaskin–Zvavitch §8 Question 15, p. 9](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=9) (2012 online / 2013 proceedings). Their adjacent Question 14 concerns *central* slices maximizing a lower intrinsic volume, not surface-area median heights. [Makai–Martini–Ódor](https://doi.org/10.1112/S0025579300015680) and [Ryabogin–Yaskin](https://doi.org/10.1016/j.jmaa.2012.05.022) treat the distinct case of a common point of the maximal hyperplanes. The present proof uses the classical central parallel-section derivative from that work, and eliminates the unknown moving height before applying a spherical spectral estimate.

## 1. Translation and exact height elimination

Use a small further translation to arrange that the first spherical harmonic of \(f=\rho_K^{d-2}\) vanishes. Indeed,
\[
 a\longmapsto \int_{S^{d-1}}\theta\,\rho_{K-a}(\theta)^{d-2}\,d\theta
\]
has derivative \(-(d-2)|S^{d-1}|I/d\) at the unit ball and \(a=0\). The radial function of \(K-a\) is given by the unique intersection \(a+r\theta\in\partial K\); the radial derivative of its defining equation is uniformly bounded away from zero for all small \(a\) and all the bodies under consideration. Therefore the derivative of the displayed map is uniformly close to the invertible ball derivative for all small \(a\), and the map's value at \(a=0\) is \(O(\varepsilon_d)\). Subtracting the inverse of the ball derivative times the map is a contraction on a sufficiently large ball of radius \(O(\varepsilon_d)\), proving the normalization without changing \(C^k\) closeness beyond a fixed factor. Denote the resulting bound \(\|\rho_K-1\|_{C^k}\le\varepsilon\), with \(\varepsilon\) as small as needed.

Write \(F(u,t)=\mathcal H^{d-1}(\partial K\cap\{x:u\cdot x>t\})-\tfrac12\mathcal H^{d-1}(\partial K)\). The density in radial directions of surface area is
\[
 \sigma=\rho^{d-2}\sqrt{\rho^2+|\nabla_{S^{d-1}}\rho|^2},\qquad \rho=\rho_K .
\]
For \(Hg(u)=\int_{\theta\cdot u>0}g(\theta)\,d\theta\), we have \(F(u,0)=H\sigma_{\rm odd}(u)\), since the even part integrates to half its sphere integral. For clarity about smoothness, near the equator write a sphere point as \(y=s u+\sqrt{1-s^2}\,\theta\), \(\theta\in S^{d-1}\cap u^\perp\). Boundary height is \(s\rho(y)\), with \(s\)-derivative close to 1 for small \(|s|\); for \(|t|\) small the equation \(s\rho(y)=t\) has a unique small root, and all other \(s\) have a fixed side of this level. In the surface cap integral, the differential is \(\sigma(y)(1-s^2)^{(d-3)/2}ds\,d\theta\). Thus uniformly for \(|t|\le C\varepsilon\),
\[
 F_t(u,t)=-|S^{d-2}|+O(\varepsilon).
\]
Since \(F(u,0)=O(\varepsilon)\), the median \(t_S(u)\) is unique and \(|t_S(u)|\le C\varepsilon\), increasing \(C\) if necessary. The area formula with horizontal radius \(R=\rho(y)\sqrt{1-s^2}\) at the same root is \(A_K(u,t)=(d-1)^{-1}\int R^{d-1}\,d\theta\). The \(C^2\) closeness and implicit root differentiation give, again uniformly on this range, \(A_{tt}(u,t)=-|S^{d-2}|+O(\varepsilon)\). The constants are identical at the origin of the unit ball, by its spherical cap and slice formulas. Both estimates hold for the entire segment from 0 to \(t_S(u)\).

Write \(\overline{A}_{tt}(u)=\int_0^1 A_{tt}(u,\tau t_S(u))\,d\tau\), and analogously \(\overline F_t\). Since \(0=F(u,t_S)=H\sigma_{\rm odd}+t_S\overline F_t\), we get the exact relation
\[
 E(u):= A_t(u,t_S(u))
       = A_t(u,0)-a(u)H\sigma_{\rm odd}(u),\qquad
 a=\overline A_{tt}/\overline F_t,\quad \|a-1\|_\infty\le C\varepsilon.
 \tag{2}
\]
It needs only the indicated uniform bound for the multiplier \(a\), not derivatives of the section selector.

At \(t=0\), the derivative of horizontal radius is \(D_u\rho(\theta)/\rho(\theta)\), where \(D_u\) means the sphere tangent derivative at \(\theta\perp u\). Therefore
\[
 A_t(u,0)=\frac{1}{d-2}\int_{\theta\perp u}D_u f(\theta)\,d\theta
          =\frac{1}{d-2}(-\Delta H f_{\rm odd})(u).
 \tag{3}
\]
The last equality follows from the divergence theorem on the hemisphere: its outward tangent normal on the equator is \(-u\), giving \(\int_{\theta\perp u}D_u f=-H\Delta f\); the rotation-invariant hemisphere operator commutes with the spherical Laplacian. Even parts do not contribute.

## 2. Linear gap and nonlinear control

On degree \(\ell=2j+1\) harmonics, \(H\) has nonzero multiplier of magnitude comparable to \((1+\ell)^{-d/2}\). In fact with \(\nu=(d-2)/2\), the multiplier is
\[
 \frac{|S^{d-2}|(C_\ell^\nu)'(0)}
 {\ell(\ell+d-2)C_\ell^\nu(1)} ,
\]
where \(C_\ell^\nu\) is the Gegenbauer polynomial. This follows by evaluating the rotation-invariant operator in (3) at the pole on a zonal harmonic. Now \((C_{2j+1}^\nu)'(0)=2\nu(-1)^j\Gamma(j+\nu+1)/[\Gamma(\nu+1)\Gamma(j+1)]\) and \(C_\ell^\nu(1)=\Gamma(\ell+2\nu)/[\Gamma(2\nu)\Gamma(\ell+1)]\), giving both nonvanishing and the claimed magnitude. Thus \(H\) gains \(d/2\) derivatives on odd Sobolev spaces. Set \(s=2-d/2\). The operator \(L=(-\Delta-(d-1))H\) has, on odd functions orthogonal to the first harmonics, the inverse estimate
\[
 \|g\|_{H^s}\le C_d\|L g\|_2.
 \tag{4}
\]
There are no other null harmonics because \(\ell(\ell+d-2)>d-1\) for odd \(\ell\ge3\). The estimate is valid whenever \(L g\in L^2\) in distributions, by its spectral expansion.

In terms of \(f\), the density is the smooth function of its first jet
\[
 \sigma=G(f,\nabla f),\qquad
 G(r,p)=r^{(d-1)/(d-2)}\sqrt{1+\frac{|p|^2}{(d-2)^2r^2}} .
\]
Compare the jet with its antipodal pullback and integrate the exact gradient of \(G\) along the segment joining the two jets. Since \(D_rG(1,0)=(d-1)/(d-2)\) and \(D_pG(1,0)=0\), this gives
\[
 \sigma_{\rm odd}=\frac{d-1}{d-2}f_{\rm odd}
                      +U f_{\rm odd}+V\cdot\nabla f_{\rm odd},\qquad
 \|U\|_{C^{k-1}}+\|V\|_{C^{k-1}}\le C_d\varepsilon.
 \tag{5}
\]
Here \(V\) is a tangent field; the antipodal comparison of tangent vectors is by the differential of the antipodal map. For \(d=3,4\), the remainder in (5) has \(H^{-1}\) norm at most \(C\varepsilon\|f_{\rm odd}\|_2\) by writing the last term as \(\operatorname{div}(V f_{\rm odd})-(\operatorname{div}V)f_{\rm odd}\). Thus its image under \(H\) has \(L^2\) norm at most \(C\varepsilon\|f_{\rm odd}\|_{H^s}\), since \(s\ge0\). For \(d\ge5\), put \(m=\lceil -s\rceil=k-2\). The coefficients \(U,V,\operatorname{div}V\) have small \(C^m\) norms, and \(C^m\) multipliers on \(H^s\) are bounded by integer Sobolev product estimates, interpolation, and duality. Hence the remainder is \(O(\varepsilon\|f_{\rm odd}\|_{H^s})\) in \(H^{s-1}\), by the same divergence rewriting. Its image under \(H\) is again bounded in \(L^2\) by the same quantity, as \(s-1+d/2=1\).

From (2)–(3),
\[
 L f_{\rm odd} = (d-2)E
  +(d-2)\big[(a-1)H\sigma_{\rm odd}
          + H(\sigma_{\rm odd}-\tfrac{d-1}{d-2}f_{\rm odd})\big].
\]
The bounds above, \(\|a-1\|_\infty=O(\varepsilon)\), and \(\|H f_{\rm odd}\|_2\le C\|f_{\rm odd}\|_{H^s}\) give (1) by absorption. Under the theorem's hypothesis \(t_S(u)\) is an interior maximizing height and \(E=0\). Hence \(f\) and \(\rho\) are even, proving central symmetry. ∎