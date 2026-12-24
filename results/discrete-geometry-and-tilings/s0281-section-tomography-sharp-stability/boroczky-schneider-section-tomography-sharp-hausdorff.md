# Sharp Hausdorff stability from central section volumes and centroids

Let \(d\ge3,\ 2\le k<d,\ 1\le p\le\infty\), and fix \(0<r<R\). On convex bodies \(rB^d\subset K,L\subset RB^d\), write \(V_K(E)=|K\cap E|_k\), \(c_K(E)\) for its centroid, and use Haar probability \(L^p\) on \(\mathrm{Gr}(d,k)\). Define
\[
  \delta_p=\|V_K-V_L\|_p+\|c_K-c_L\|_p.
\]
If both bodies are origin-symmetric the centroid term is identically zero. There is a uniform constant such that
\[
  d_H(K,L)\le C_{d,k,p,r,R}\,\delta_p^{\,1/[k+(d-k)/p]}.
  \tag{1}
\]
The exponent is optimal for every indicated \(d,k,p,r,R\), already for nested origin-symmetric bodies. On classes with a common \(C^{1,1}\) bound on the radial functions the sharp exponent improves to
\[
  \frac{2}{k+1+(d-k)/p}.
  \tag{2}
\]
In (2) optimality holds even on some arbitrarily small fixed \(C^2\) neighborhood of a ball strictly inside the same radius bounds, via smooth uniformly positively curved inputs. For both formulas \(1/\infty=0\). The data compare actual section centroids, not ambient centroids or hyperplane locations.

**Scope and priority.** [Böröczky–Schneider, *Studia Sci. Math. Hungar.* 46 (2009), 367–376, Theorem p. 370](https://home.mathematik.uni-freiburg.de/rschnei/stabledeter.pdf#page=4), already prove symmetry-free uniqueness and stability for \(k=d-1\) from volume and the first moment (called centroid there), hence also from volume and true centroid under the radius bounds. Their \(L^2\)-data estimate concerns the radial \(L^2\) distance, with exponent \(2/d\), and their indicated general conversion to Hausdorff gives exponent \(4/[d(d+1)]\). [Kiderlen, Eq. (16)](https://pure.au.dk/ws/files/34828043/imf_thiele_2007_04.pdf#page=14), obtains radial \(L^2\) exponent \(3/(d+1)-\gamma\) on origin-symmetric bodies and credits Campi for that exponent in the hyperplane-section-volume case, and Groemer for a weaker estimate. Here the exact Hausdorff exponents, the whole \(p,k\) range and matching obstructions are the claims, not the underlying uniqueness. A targeted search for exact Hausdorff exponents on these data and the named papers did not find an exact predecessor. This is a sharp refinement of a published stability theorem, not a purported solution of a separately posed historical conjecture.

## 1. A cap probe for the adjoint spherical section transform

Let \(\mathcal R_k f(E)=\int_{S^{d-1}\cap E}f(v)\,d\sigma_E(v)\) with normalized spherical area on each \(E\). On the incident pairs \(v\in S^{d-1}\cap E\), the joint rotation-invariant probability can equivalently be sampled by uniform \(v\) and a uniform \(k\)-plane through its span. Thus \(\mathcal R_k^*\Phi(v)\) averages \(\Phi(E)\) over that second conditional law.

Fix a pole \(e\in S^{d-1}\), \(0<w\le1/4\), and choose \(\psi_0\in C^\infty[0,\infty)\) nonnegative, one on \([0,1/4]\), and zero for \(x\ge1\). There is a signed bounded function
\[
 \Phi_{e,w}(E)=F\big(\|\pi_{E^\perp}e\|/w\big)
\]
of one real variable such that
\[
 \mathcal R_k^*\Phi_{e,w}(v)=
        \psi_0\big((1-(v\cdot e)^2)/w^2\big),\qquad
 \|\Phi_{e,w}\|_q\le C_{d,k,q}\, w^{(d-k)/q}\quad (1\le q\le\infty).
 \tag{3}
\]
Set \(\alpha=(d-k)/2>0,\ \beta=(k-1)/2>0\). Given \(v\), \(E^\perp\) is a uniform \((d-k)\)-plane in \(v^\perp\). If \(t=\sqrt{1-(v\cdot e)^2}\), the squared length of the projected pole divided by \(t^2\) has \(\mathrm{Beta}(\alpha,\beta)\) distribution. This follows by representing the corresponding unit vector by a normalized standard Gaussian, and remains valid at the poles by continuity of the formula. Writing \(x=(t/w)^2\) and substituting \(z=xu\) into the beta integral, the average is
\[
  \frac{x^{1-\alpha-\beta}}{B(\alpha,\beta)}
     \int_0^x z^{\alpha-1}(x-z)^{\beta-1}F(\sqrt z)\,dz .
\]
Let \(I^s g(x)=\Gamma(s)^{-1}\int_0^x(x-y)^{s-1}g(y)\,dy\) for \(s>0\), \(I^0g=g\), and choose \(m=\lceil\beta\rceil\), \(\lambda=m-\beta\). With \(g(x)=x^{\alpha+\beta-1}\psi_0(x)\), define
\[
 F(\sqrt z)=\frac{B(\alpha,\beta)}{\Gamma(\beta)}
                   z^{1-\alpha}D^\beta g(z),\qquad
 D^\beta g=(I^\lambda g)^{(m)}.
 \tag{4}
\]
Near zero \(I^\lambda g\) is a constant multiple of \(x^{\alpha+m-1}\), so all its derivatives of orders \(0,\ldots,m-1\) vanish at zero, and its \(m\)-th derivative is locally integrable there. Away from zero the derivative is smooth (split the integral near zero and differentiate the convolution of the cut-off smooth remainder). Consequently \(I^mD^\beta g=I^\lambda g\) by ordinary integration. The beta convolution identity \(I^\lambda I^\beta=I^m\) and injectivity of \(I^\lambda\) now yield \(I^\beta D^\beta g=g\); for \(0<\lambda<1\), injectivity follows by applying \(I^{1-\lambda}\) and differentiating the ordinary integral. This proves the adjoint identity in (3), with the value at the poles obtained from the near-zero power.

Formula (4) makes \(F\) bounded at zero. If \(\beta\) is an integer it is zero for \(\sqrt z>1\). Otherwise, for \(z\ge2\), differentiating the fractional integral off the compact support of \(g\) gives \(|D^\beta g(z)|\le C z^{-1-\beta}\). Hence \(|F(s)|\le C(1+s)^{-2(\alpha+\beta)}=C(1+s)^{-(d-1)}\) in all cases. For Haar \(E\) without the conditioning on \(v\), \(\|\pi_{E^\perp}e\|^2\) has \(\mathrm{Beta}((d-k)/2,k/2)\) law. Its square-root density is bounded by \(C t^{d-k-1}\); here \(k\ge2\). Changing variables \(s=t/w\) proves the \(L^q\) bound in (3) for every finite \(q\ge1\), since \(d-1>d-k\); the \(q=\infty\) case follows from boundedness.

## 2. Recovering a height, and applying to the two data sets

For an even function \(f\) with a fixed Lipschitz bound and bounded sup norm, let \(a=\|f\|_\infty\). For \(a>0\) choose a signed maximum at \(e\), reversing \(f\) if necessary. Then \(f\ge a/2\) on the support of the nonnegative cap bump in (3) with \(w=c a\), where \(c>0\) depends on the uniform function bounds. Both antipodal caps have the same sign. The spherical area where that bump is one is at least \(c_d w^{d-1}\). Adjointness and Hölder give
\[
  c a w^{d-1}\le\left|\int f\,\mathcal R_k^*\Phi_{e,w}\,d\sigma\right|
   \le C\|\mathcal R_kf\|_p\, w^{(d-k)/p'},
\quad\text{hence}\quad
  \|\mathcal R_k f\|_p\ge c a w^{\,k-1+(d-k)/p}.
  \tag{5}
\]
Take \(w\le1/4\) by choosing \(c\) small using the uniform sup bound. For functions with a uniform \(C^{1,1}\) bound, the tangential derivative vanishes at the maximum and the same proof allows \(w=c\sqrt a\).

For convex bodies under the radius bounds, \(\rho_K=1/h_{K^\circ}\) has a uniform Lipschitz bound. Polar coordinates in \(E\) show, up to fixed dimensional constants, that the two data before division by the volume are
\[
 \mathcal R_k(\rho_K^k)(E),\qquad
 \mathcal R_k(v\rho_K(v)^{k+1})(E).
\]
The latter is the vector first moment of a section. Its distance in \(L^p\), taken jointly with volumes, is equivalent to \(\delta_p\): multiply or divide by volumes in \([\kappa_k r^k,\kappa_k R^k]\), using \(|c_K(E)|\le R\). Odd parts of the input vanish in \(\mathcal R_k\); the relevant even scalar and even vector inputs are consequently
\[
 \frac{\rho_K(v)^k+\rho_K(-v)^k}{2},\qquad
 v\,\frac{\rho_K(v)^{k+1}-\rho_K(-v)^{k+1}}{2}.
\]
Apply (5) to their differences and to each coordinate of the vector. All the indicated functions inherit the same type of Lipschitz or \(C^{1,1}\) bounds. The two recovered scalar quantities determine \((\rho_K(v),\rho_K(-v))\) with a uniformly Lipschitz inverse on \([r,R]^2\): the difference of \((x^k+y^k,x^{k+1}-y^{k+1})\) for two pairs equals
\[
  \begin{pmatrix}A&B\\ C&-D\end{pmatrix}
  \binom{x-x'}{y-y'}
\]
with each coefficient a positive divided difference in \([c_{k,r},C_{k,R}]\). Its determinant is \(-AD-BC\), bounded away from zero. The recovered odd scalar is the dot product of the recovered even vector with \(v\). Finally \(d_H(K,L)\le\|\rho_K-\rho_L\|_\infty\) by comparison along rays. For the symmetric subclass the scalar alone suffices. Substituting \(w=c a\) and \(w=c\sqrt a\) in (5) proves (1) and (2).

## 3. Sharpness throughout the range

Choose \(1/R<s<c<1/r\), and let \(P=c B^d\cap\{x:|x\cdot e|\le s\}\). Its two facets at height \(\pm s\) contain \((d-1)\)-balls of radius \(b=\sqrt{c^2-s^2}>0\). For small \(a>0\) set
\[
  P_a=\operatorname{conv}(P\cup\{\pm(s+a)e\}),\quad K=P^\circ,\quad L_a=P_a^\circ .
\]
Both polars satisfy the required strict radius bounds. On the sphere \(h_{P_a}=\max(h_P,(s+a)|v\cdot e|)\), and \(h_P(v)\ge s|v\cdot e|+b\|\pi_{e^\perp}v\|\). So the radial difference of the polars is bounded by \(C a\) and vanishes outside two caps of angular size \(O(a)\). The support distances of \(K,L_a\) along \(e\) are precisely \(1/s,1/(s+a)\), respectively, by polarizing the corresponding pair of axial points and slabs; thus \(d_H\ge c'a\).

In general, if an even radial power difference is bounded by \(Ca\) and supported in two caps of width \(w\), the section-volume difference has amplitude at most \(C a w^{k-1}\), and is zero unless \(E\) is at distance \(O(w)\) from \(e\). Indeed any intersected cap lies inside a cap of radius \(O(w)\) in \(S^{d-1}\cap E\) centered at the normalized projection of its pole onto \(E\): there \(v\cdot\pi_E e/\|\pi_E e\|\ge v\cdot e\). The Haar probability of the indicated \(E\)'s is \(O(w^{d-k})\) by the beta law used in §1. Thus
\[
   \|V_K-V_L\|_p\le C a w^{k-1+(d-k)/p}.
\]
The centroid discrepancy is exactly zero for the symmetric pair. With \(w=O(a)\) this rules out every larger exponent in (1).

For (2), put a nonnegative smooth even radial bump of height \(a\) and width \(w=\sqrt{a/\varepsilon}\) at \(\pm e\) on a fixed ball of radius strictly between \(r\) and \(R\); in particular one can use \(a\psi_0((1-(v\cdot e)^2)/w^2)\). The \(C^2\) norm of the perturbation is \(O(\varepsilon)\) uniformly, so for fixed sufficiently small \(\varepsilon>0\) the resulting sets are convex uniformly positively curved bodies (their squared gauges are a uniformly small spherical \(C^2\) perturbation of a positive definite quadratic form). At \(e\) the radial derivative vanishes and the support increases by \(a\). The same volume estimate with \(w\asymp\sqrt a\) proves sharpness of (2). The ball is one of the two bodies in this sharpness family.
