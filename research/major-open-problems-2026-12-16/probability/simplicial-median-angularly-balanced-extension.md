# General angularly balanced laws: deepest simplicial count and the planar convention split

This is a same-package extension of [the closed spherical/elliptical simplicial depth theorem](arcones-chen-gine-planar-simplicial-median-and-deza-expected-maximum.md). It broadens the distribution to an arbitrary angularly balanced smooth density and also records the contrasting planar limit when simplex boundaries are **excluded**. The new formulas are in terms of the original angular law, and require no near-ellipticity.

## 1. Statement

Let \(d\ge2\), \(m=d+1\), and take i.i.d. \(X_i\) with a smooth probability density \(f\) on \(\mathbb R^d\), rapidly decreasing with its derivatives (smooth compact support is allowed), and \(f(0)>0\). Assume the law of \(U=X/|X|\) is antipodally invariant. This includes every centrally symmetric such density; it is equivalent to all hyperplanes through zero bisecting the measure, by [Wagner–Welzl, Remark 3.8(1)](https://people.inf.ethz.ch/emo/PublFiles/ContAnalog_DCG26_01.pdf#page=12).

Write \(\Lambda\) for the law of the unoriented unit normal line of the hyperplane spanned by \(d-1\) independent angular points. Choose either unit representative \(\nu\) in the formulas below; their integrands are invariant under \(\nu\mapsto-\nu\). Denote by \(f_\nu(0)\) the zero value of the density of \(\nu\cdot X\), and define
\[
 A=m d\,2^{-(d-2)}\int f_\nu(0)^2\,\nu\nu^T\,d\Lambda(\nu),\qquad
 b(u)=d\,2^{-(d-1)}\int f_\nu(0)\,\operatorname{sgn}(\nu\cdot u)\nu\,d\Lambda(\nu),\qquad
 \Sigma=\operatorname{Cov}(b(U)).
\]
Both \(A\) and \(\Sigma\) are strictly positive definite. Let \(G\sim N(0,\Sigma)\), \(Y_*=m A^{-1}G\), and \(Q_*=\frac12 Y_*^T A Y_*\). Use \(D_n,M_n\) for the normalized depth and its global maximum as in the companion; \(D_n(0)\) is almost surely the same in the closed and open conventions.

* For **closed** simplices in \(d\ge3\), \(n(M_n-D_n(0))\Rightarrow Q_*\) and every measurable maximizing location, multiplied by \(\sqrt n\), tends to \(Y_*\).
* For **closed** simplices in \(d=2\), put \(B=9/4\), \(\gamma=\pi f(0)/\sqrt{\det A}\), and let \(Z\) be independent of \(G\) with density \((\gamma/\pi)e^{-\gamma|z|^2}\) in \(\mathbb R^2\). The location and gain limits are
\[
 Y_*+A^{-1/2}Z\,{\bf1}_{\{|Z|^2<2B\}},
       \qquad
 Q_*+(B-|Z|^2/2)_+.
\]
Every nonzero one-dimensional projection of the location limit is nonnormal.
* If instead **open** simplices are counted and maximized over the entire space, both conclusions in the first bullet hold for **all** \(d\ge2\); in particular the open planar location is asymptotically normal. No sample-only optimization is used in either convention.

In all cases the gains are uniformly integrable. Thus the expected maximum raw count is
\[
 \binom n{d+1}\left(2^{-d}+\frac{C(f,d)}n+o(n^{-1})\right),
 \qquad
 C(f,d)=\frac{m^2}{2}\operatorname{tr}(A^{-1}\Sigma)
     +{\bf1}_{\{d=2,\ {\rm closed}\}}\left[B-\frac{1-e^{-2\gamma B}}{2\gamma}\right],
\]
where the bracket is used only in the planar closed case. This gives the opposite answers to planar normality for the two conventions. The 1994 [Arcones–Chen–Giné closed-simplex convergence question, Remark 3.4, printed pp.1472–73](https://www.researchgate.net/profile/Evarist-Gine/publication/38357593_Estimators_Related_to_U-Processes_with_Applications_to_Multivariate_Medians_Asymptotic_Normality/links/02e7e528e0e4200f24000000/Estimators-Related-to-U-Processes-with-Applications-to-Multivariate-Medians-Asymptotic-Normality.pdf#page=13) concerns the closed convention and already identifies the diagonal and nearest-point scale. Their Theorem 3.1 already proves an open-simplex CLT under its hypotheses; the open calculation here records the contrasting mechanism and includes its gain and expectation. [Deza–Huang–Stephen–Terlaky Question 5.5, arXiv v2 of July 19, 2005](https://arxiv.org/html/math/0506003v2#S5.SS1), discusses expected maxima, with the open and closed quantities introduced immediately above the question; the paper appeared in the May 2006 journal issue. Our result is second-order asymptotics for i.i.d. smooth laws, not a finite-sample formula for arbitrary symmetric samples.

## 2. The angular coefficients, including their signs

Use the direction density \(p_x\) with respect to normalized sphere measure \(\sigma\) from the companion. It is smooth jointly in \((x,u)\), with the needed derivatives bounded on bounded \(x\)-sets, by the stated decay. The unshifted \(p_0\) is even and bounded below by a positive constant since \(f>0\) on some ball about zero. Antipodal signs of independent draws are consequently conditionally independent fair signs given their unoriented lines. One fixed direction has conditional containment probability \(2^{-d}\).

For two fixed noncollinear directions \(u,v\), the same spanning-hyperplane argument as in (4) of the companion shows that their conditional kernel is
\[
 K(u,v)=2^{-(d-1)}\int
      \frac{1-\operatorname{sgn}(\nu\cdot u)
                \operatorname{sgn}(\nu\cdot v)}2\,d\Lambda(\nu).
\]
Opposite, not equal, normal signs are required to cancel positive multiples. Under that event the remaining line orientations have exactly one compatible sign pattern out of \(2^{d-1}\). The normal law is equivalent to a uniform unoriented normal: the \(d-1\) angular points have a joint density bounded above and below relative to independent uniform points, and uniform rotation invariance gives the uniform normal after taking their span. Thus directions orthogonal to a particular normal or pairings with zero coordinates are on negligible sets in the integrals.

For a displacement direction \(w\) let \(p'_w(u)\) be the derivative of \(p_x(u)\) at \(x=0\) along \(w\). Its integral is zero. Furthermore, the signed hemisphere mass for \(p_x\) is \(1-2F_\nu(\nu\cdot x)\), because it is the sign expectation of \(\nu\cdot(X-x)\). Therefore
\[
 \int \operatorname{sgn}(\nu\cdot u)p'_w(u)\,d\sigma(u)
        =-2 f_\nu(0)\,\nu\cdot w.
\]
Inserting this in the one-factor differentiation of the conditional depth \(J(x,u)\) gives \(D_w J(0,u)=w\cdot b(u)\). Inserting it into two differentiated factors gives
\[
 \int K(u,v)p'_w(u)p'_w(v)\,d\sigma(u)d\sigma(v)
      =-2^{-(d-2)}\int f_\nu(0)^2(\nu\cdot w)^2\,d\Lambda(\nu).
\]
The single-factor second derivatives vanish after integration by the constant \(2^{-d}\) first projection. Multiplying the pair term by \(\binom m2\) proves
\(\rho(x)=2^{-d}-\frac12 x^TAx+O(|x|^3)\).

Each \(f_\nu(0)\) is bounded below uniformly by integrating \(f\) on the corresponding section of a ball where it is positive. Since \(\Lambda\) has full angular support, \(A>0\). The vector \(b\) is odd, so \(\mathbb E b(U)=0\). For \(w\ne0\) taking \(u=w/|w|\) gives
\(w\cdot b(u)=d\,2^{-(d-1)}\int f_\nu(0)|\nu\cdot w|\,d\Lambda(\nu)>0\).
Continuity, oddness and \(p_0>0\) then give \(\operatorname{Var}(w\cdot b(U))>0\). Smoothness of \(b\), and the smoothness in \(u\) needed for the uniform local projection expansion, can be seen without differentiating the sign formula. In a sphere chart choose a smooth family of rotations carrying a fixed pole to \(u\), rotate all random directions back to that pole, and transfer the \(u\)-derivatives onto their smooth bounded densities. This makes \(J(x,u)\) smooth in both variables in that chart. The compact sphere yields uniform local derivative bounds.

## 3. Transferring localization and the planar limit

The population depth has its unique maximum at zero: the Wagner–Welzl equality criterion and \(f>0\) near zero show that the hyperplane perpendicular to \(x\ne0\) through \(x\) is not balanced. The continuity and vanishing at infinity used in the companion are unchanged. Near zero \(A>0\) gives the uniform quadratic drop.

For \(y\ne x\), the first projection is again \(J(x,u_{y-x})\). With the same regularization at \(y=x\), the replacement of the angular linear term is \(x\cdot b(u_y)\). Since \(b\) is smooth and \(|u_{y-x}-u_y|\le C\min(1,|x|/|y|)\), the projection residual bound (8) of the companion and the uniform far-Hessian Taylor expansion still hold. Boundedness of the spatial density at zero supplies the identical truncated inverse-radius estimates, and the VC/chaos argument depends only on simplicial incidence, not rotation invariance. Thus the localization, uniform integrability, local remainder, and root-\(n\) diagonal decomposition in §§3–4 of the companion apply verbatim with the new Hessian and projection. The smooth part of the local objective is \(mG_n\cdot y-y^TAy/2\) for \(G_n=n^{-1/2}\sum_i b(U_i)\), and has optimum at \(mA^{-1}G_n\) by completing the square.

In the closed convention the diagonal bonus is still \(m(1-2^{-d})\) at the marked sample points. In dimension at least three they disappear from fixed root-\(n\) neighborhoods in probability. In dimension two the same joint Laplace–Fourier computation uses bounded \(b(U)\) in place of \(U\); it gives a homogeneous Poisson cloud of intensity \(f(0)\) independent of \(G\). The \(A^{1/2}\)-image of the cloud is homogeneous of intensity \(f(0)/\sqrt{\det A}\). Its nearest-point offset from \(A^{1/2} Y_*\) is independent of \(G\) by stationarity; its squared norm has rate \(\gamma\), and its vector has exactly the stated density. The uniqueness and gap of the limiting argmax are as in the companion in these coordinates. The planar perturbation is bounded and has both an atom at zero and positive variance in every projection; division of characteristic functions excludes normality of each corresponding location projection.

For open simplices, the lone conditional difference at \(x=y\) is that the first projection equals zero rather than one. (For every deterministic \(y\ne x\) the conditional probability of a boundary coincidence is zero.) The local mark term is therefore a **negative** spike of size \(m2^{-d}\), not a bonus. Uniform canonical estimates apply to the open-incidence class as well. A maximizing sequence can approximate the smooth quadratic maximizer arbitrarily closely *without* using any of the finitely many sample marks, so negative spikes do not change the limiting optimum value. The strict smooth quadratic gap then gives the same Gaussian location for every maximizing choice. This is the ambient-space open result only.
