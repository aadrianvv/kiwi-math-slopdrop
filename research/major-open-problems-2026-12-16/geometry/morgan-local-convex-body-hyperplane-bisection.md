# Volume-bisecting hyperplanes near the ball in dimensions at least three

Research manuscript. Independently checked internally; not externally refereed.

## 1. Statement and priority

Write \(\kappa_j=|B^j|\). For a convex body \(K\subset\mathbb R^d\), let \(m_K(u)\) be the unique offset of the hyperplane normal to \(u\in S^{d-1}\) cutting \(K\) into two equal-volume parts, and let \(A_K(u,t)=\mathcal H^{d-1}(K\cap\{x\cdot u=t\})\). Let \(d\bar\sigma\) denote spherical probability measure. For each \(d\ge3\) there are \(c_d,\delta_d>0\) such that if \(|K|=\kappa_d\), its centroid is \(0\), and \(d_H(K,B^d)<\delta_d\), its radial function \(r_K=1+f\) satisfies
\[
 \int_{S^{d-1}} A_K(u,m_K(u))\,d\bar\sigma(u)
 \le \kappa_{d-1}-c_d\|f\|_{L^2(d\bar\sigma)}^2. \tag{1}
\]
No symmetry, smoothness, or curvature hypothesis is needed. In particular, even requiring the interface to be a hyperplane, the equal-volume ball is a strict local maximizer of the shortest volume-bisecting interface, in the Hausdorff topology modulo translations and volume normalization.

This is a local half-volume result for the [convex-body isoperimetric conjecture formulated by Morgan in 2010](https://sites.williams.edu/Morgan/2010/07/03/convex-body-isoperimetric-conjecture/), which asks for minimal *unrestricted relative perimeter* at every fixed volume fraction. Morgan gives the centrally symmetric half-volume comparison, by averaging *central* sections, and a dimension-free factor \(e/2\) for arbitrary bodies. The distinction between hyperplanes and unrestricted interfaces matters: [Esposito–Ferone–Kawohl–Nitsch–Trombetti, Theorems 1.1 and 1.2](https://cvgmt.sns.it/media/doc/paper/556/EFKNT.pdf#page=3) establish Pólya's planar half-area conjecture for unrestricted interfaces and the different planar optimum for straight chords. Classical noncircular Zindler curves include arbitrarily small perturbations of the circle and have longer halving chords than the equal-area circle; we do not claim (1) in dimension two. [Wang–Wang 2021, Theorem 14](https://arxiv.org/pdf/2104.04954) treat smooth perturbations for the unrestricted planar comparison, and [Chambers, 2026-12-16](https://doi.org/10.5281/zenodo.25296763) reports a formalized all-fraction planar result. Searches for near-ball, nonsymmetric, higher-dimensional median-section bounds did not locate (1). No global or off-half-volume result is claimed here.

## 2. Median offsets and the shell calculation

Use ordinary surface measure \(d\sigma\) on spheres and equators unless barred; brackets \(\langle\cdot\rangle\) are averages on \(S^{d-1}\). Put \(C=\kappa_{d-1}\), \(q=d-1\), \(S=|S^{d-2}|=qC\), and \(\eta=\|f\|_\infty+\|\nabla f\|_\infty\). First assume \(K\) is smooth strictly convex. All implicit constants in this proof depend only on \(d\). For Hausdorff distance \(\delta\) from the unit ball, convexity gives \((1-\delta)B\subset K\subset(1+\delta)B\) and
\(\eta=O(\sqrt\delta)\): at \(r(\omega)\omega\) an outward unit normal \(v\) satisfies \(v\cdot\omega\ge(1-\delta)/(1+\delta)\); the radial normal formula gives \(|\nabla r|/r=\tan\angle(v,\omega)\).

Write \(m=m_K\), and set the odd hemisphere transform
\[
 b(u)=\frac1{2C}\int_{S^{d-1}}\operatorname{sgn}(\omega\cdot u) f(\omega)\,d\sigma(\omega).
\]
We will use
\[
 \|m\|_\infty\lesssim\|f\|_2,\qquad
 \|m-b\|_{H^1}\lesssim\eta\|f\|_2,\qquad
 \|\nabla m\|_\infty+\|\nabla^2m\|_\infty\lesssim\eta,\qquad
 \|b\|_{H^1}\lesssim\|f\|_2. \tag{2}
\]
In fact the central half-volume difference is \(C b(u)+O(\eta\|f\|_2)\) uniformly, by integrating \(((1+f)^d-1)/d\) against half the sign. Since sections at \(|t|\le1/4\) have area uniformly bounded below, the median is there for small \(\eta\) and \(\|m\|_\infty\lesssim\|f\|_2\). At \(|t|\le\|m\|_\infty\), \(A_K(u,t)=C(1+O(\eta))\) by the two containing balls. Integrating the cross sections from zero to \(m\) gives \(\|m-b\|_\infty\lesssim\eta\|f\|_2\).

Differentiating the cap volume in \(u,t\) gives
\[
 \nabla m(u)=A_K(u,m(u))^{-1}
   \int_{K\cap\{x\cdot u=m(u)\}}(x-m(u)u)\,d\mathcal H^{d-1}(x).
\]
The differentiations are valid by transversality to the smooth boundary, or directly by integrating the derivative of a smooth approximation of the halfspace indicator; the boundary integral depends continuously on the plane. If \(\rho(u,\theta)\) is the radial length of this section about \(m(u)u\), \(\theta\perp u\), the numerator is \(\int_{u^\perp\cap S^{d-1}}\theta\rho^d\,d\sigma/d\). Here \(\rho^2+m^2=(1+f(\omega))^2\) for \(\omega=(\rho\theta+mu)/\sqrt{\rho^2+m^2}\); hence \(\rho=1+f(\theta)+O(\eta|m|+m^2)\). Consequently \(\|\nabla m\|_\infty\lesssim\eta\), and comparison with \(\nabla b(u)=C^{-1}\int_{u^\perp\cap S^{d-1}}\theta f(\theta)\,d\sigma\) gives the pointwise error bound \(O(\eta[|m|+\int_{u^\perp}|f|\,d\sigma])\). Equatorial averaging is bounded on spherical \(L^2\) by Jensen and rotation invariance, proving the \(H^1\) assertions. In a smooth local moving orthonormal frame for \(u^\perp\) with bounded derivatives, differentiating the displayed implicit equation gives \(\|\partial_u\rho\|_\infty\lesssim\eta\): the derivative with respect to \(\rho\) of its defining equation is bounded away from zero, and at fixed \(\rho\) the derivatives of \(f(\omega)\) and \(m\) are \(O(\eta)\). Differentiating the centroid and area expressions in this moving frame gives \(\|\nabla^2 m\|_\infty\lesssim\eta\). A fixed finite atlas suffices; no second derivative of \(f\) enters.

To average the sections, first average \(A_B(u,m(u))\) with the same offset function. Its value is \(C\langle(1-m^2)^{q/2}\rangle\). The difference between the two averages comes from the signed radial shell between \(1\) and \(1+f(\omega)\), with integrand \(s^{d-1} W_m(s,\omega)\,ds\,d\bar\sigma(\omega)\), where
\[
 W_m(s,\omega)=\int_{S^{d-1}}\delta_0(s\,u\cdot\omega-m(u))\,d\sigma(u).
\]
This identity can be read without distributions: replace \(\delta_0\) by a smooth approximate identity, apply Fubini, and take the limit. In the original plane integration the sections vary continuously near median offsets. In the radial shell the roots are uniformly transverse, as follows next, so the reverse integration also converges boundedly.

For \(u=\nu\cos\alpha+\omega\sin\alpha\), \(\nu\perp\omega\), the only zero of \(s\sin\alpha-m(u)\) has \(|\alpha|\lesssim\|m\|_\infty\); on that neighborhood its derivative is \(s\cos\alpha-\partial_\alpha m(u)\) and is bounded away from zero. Spherical coarea therefore gives the angular integrand \(\cos^{d-2}\alpha/(s\cos\alpha-\partial_\alpha m(u))\) at this zero. Uniformly on the shell,
\[
 W_m(s,\omega)=\frac S s
  + \frac1{s^2}\int_{\omega^\perp\cap S^{d-1}}D_\omega m(\nu)\,d\sigma(\nu)
  + O\!\left(\eta\|f\|_2+
       \eta\int_{\omega^\perp\cap S^{d-1}}|\nabla m(\nu)|\,d\sigma(\nu)\right). \tag{3}
\]
Indeed the cosine terms differ from 1 by \(O(\|m\|_\infty^2)\), moving the directional derivative from the root to \(\alpha=0\) costs \(O(\|\nabla^2m\|_\infty\|m\|_\infty)\), and expanding the denominator costs \(O(\eta |D_\omega m(\nu)|+\eta\|m\|_\infty)\). After signed shell integration, the error in (3) is \(O(\eta\|f\|_2^2)\), by equatorial \(L^2\) averaging, Cauchy–Schwarz and (2). The same bound permits replacing the cross-term radial weight \(s^{d-3}\) by 1. Swapping the two equator integrations (the invariant measure on orthonormal pairs is symmetric) shows that the cross term is \(C\langle\nabla b\cdot\nabla m\rangle\).

The main radial term from (3) is \(S(\langle f\rangle+(d-2)\langle f^2\rangle/2)+O(\eta\|f\|_2^2)\). Volume normalization yields
\(\langle f\rangle=-(d-1)\langle f^2\rangle/2+O(\eta\|f\|_2^2)\). The ball term is \(C-Cq\langle m^2\rangle/2+O(\eta\|f\|_2^2)\). Combining the three terms and replacing \(m\) by \(b\) using (2), we obtain
\[
 \int A_K(u,m(u))d\bar\sigma(u)
 = C+C\left(-\frac q2\|f\|_2^2+\|\nabla b\|_2^2-\frac q2\|b\|_2^2\right)
   +O(\eta\|f\|_2^2). \tag{4}
\]

## 3. Uniform spectral gap and rough bodies

For the spherical harmonics of degree \(l\), let \(\lambda_l=l(l+d-2)\) and normalize the zonal Gegenbauer polynomial \(P_l(1)=1\) in dimension \(d\). The multiplier of \(f\mapsto b\) is zero for even degrees and, for odd \(l\), is
\[
 \gamma_l=(d-1)\int_0^1 P_l(t)(1-t^2)^{(d-3)/2}dt
           =\frac{(d-1)P_l'(0)}{\lambda_l}.
\]
The second identity integrates the Gegenbauer equation in divergence form. For \(l=2j+1\),
\[
 \gamma_{2j+1}=(-1)^j\prod_{a=1}^j\frac{2a-1}{d+2a-1}.
\]
For example, expand \((1-2tz+z^2)^{-(d-2)/2}\) at \(t=0\), differentiate in \(t\), and divide the degree-\(l\) coefficient by the value \((d-2)_l/l!\) at \(t=1\). Thus \(\gamma_1=1\), \(\gamma_3=-1/(d+1)\), and \(|\gamma_{l+2}/\gamma_l|=l/(l+d)\) for odd \(l\). For \(d\ge3\) and \(l\ge3\) odd, the sequence \((2\lambda_l-q)\gamma_l^2\) decreases strictly: after clearing the squares in the ratio, its decrease is equivalent to
\[
 (2l+d)\big[2l(l+d)(d-2)-d(d-1)\big]>0 .
\]
Its maximum \((5d+7)/(d+1)^2\) is strictly less than \(q=d-1\), already for \(d=3\) and thereafter. The degree-one term in the quadratic in (4) cancels exactly. The centroid condition \(\int\omega(1+f(\omega))^{d+1}d\sigma=0\) gives \(\|f_1\|_2\lesssim\|f\|_2^2\), where \(f_1\) is the degree-one component. Hence all other components, including the even part, have a fixed negative spectral gap; shrinking \(\eta\) absorbs the remainder in (4) and proves (1) for smooth \(K\).

Finally approximate any given convex body by smooth positively curved bodies in Hausdorff distance (smooth its support function by rotations and add a small ball), translate by their centroids and normalize volume to \(\kappa_d\). Centroid and volume converge, and the normalized radial functions converge uniformly. Central-near sections \(A_K(u,t)\) converge for every \(u\) and uniformly in \(t\) on a sufficiently small central band, as seen for example by sandwiching the approximants between dilates \((1\pm o(1))K\) and using continuity of interior section areas. Halfspace volumes converge uniformly by symmetric-difference volume, and therefore median offsets converge; the lower section-area bound on the band is uniform. Section areas at the medians are uniformly bounded, so bounded convergence passes (1) to \(K\), with the same dimension-only constants.
