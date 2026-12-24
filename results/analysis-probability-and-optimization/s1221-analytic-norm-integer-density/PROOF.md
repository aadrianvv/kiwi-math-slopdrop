# Marstrand's integer-density theorem for positively curved real-analytic norms

**Theorem.** Let \(K\) be an origin-symmetric convex body in \(\mathbb R^d\) whose boundary is real analytic with positive definite second fundamental form everywhere. Write \(N=\|\cdot\|_K\). If a Radon measure \(\mu\) has a positive finite limit \(r^{-\alpha}\mu(x+rK)\) on a set of positive \(\mu\)-measure, then \(\alpha\) is a nonnegative integer. The statement holds with open or closed balls.

This proves the indicated class of [De Lellis, *Rectifiable sets, densities and tangent measures* (2008), Conjecture 10.9, p. 112 / PDF p. 116](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Delellis_note136_corrected.pdf#page=116), not the unrestricted norm or the separate rectifiability Conjecture 10.12. [Lorent (2007)](https://doi.org/10.1007/s00208-007-0083-5) proves the different polyhedral case \(1<\alpha<2\). [Del Nin–Merlo (2025), Theorem 1.1](https://arxiv.org/html/2508.15400v1) treat all planar norms and in §1.3 explain the obstruction to their two-dimensional touching argument in higher dimensions. The polynomial-power case is already accessible by the [Kirchheim–Preiss analytic kernel](https://doi.org/10.7146/math.scand.a-14367), explicitly noted for homogeneous groups with polynomial norms in Del Nin–Merlo §1 (compare [Chousionis–Tyson (2015), §3](https://www2.math.uconn.edu/~chousionis/marstrand.pdf#page=4)). The present argument does not assume an analytic radial kernel at the origin. For example \(N(x)=|x|\exp(\varepsilon x_1^2/|x|^2)\) for sufficiently small nonzero \(\varepsilon\), with \(N(0)=0\), is in the stated class by \(C^2\) perturbation on the Euclidean sphere. No nonzero positive power is a polynomial: the power would have positive integer degree by homogeneity, whereas its restriction to \(x=e_2+te_1\) has an essential complex singularity at \(t=i\). Targeted prior searches found no identical higher-dimensional statement for nonpolynomial analytic norms.

## 1. Uniform measures and vanishing jets

By the usual density-to-tangent reduction, a counterexample gives a normalized \(\alpha\)-uniform measure \(\nu\), that is, \(\nu(B_N(z,r))=r^\alpha\) for every \(z\in\operatorname{supp}\nu\) and \(r>0\). This reduction is valid for any norm: see [Del Nin–Merlo, Propositions 2.11 and 2.14](https://arxiv.org/html/2508.15400v1#S2.SS3) and their exact reference to De Lellis Proposition 3.4. To pass from a positive-measure set of density points to their a.e. hypothesis, restrict \(\mu\) to that set. At almost every point there, Euclidean differentiation and norm equivalence give \(\mu(B_N(x,r)\setminus E)=o(r^\alpha)\) because \(\mu(B_{\mathrm{Eucl}}(x,Cr))=O(r^\alpha)\). Squeezing in radius identifies the two density conventions. Uniform measures have both open and closed ball masses \(r^\alpha\). A fixed-ball covering by \(O(r^{-d})\) coordinate boxes, with each occupied box contained in a constant-radius multiple of \(rK\) centered on the support, gives \(\alpha\le d\). The exponent zero is already integral, and negative \(\alpha\) cannot give a positive limit for a locally finite measure.

Suppose \(\alpha\) is nonintegral. Choose a counterexample uniform measure in least ambient dimension \(d\) in this class of norms, and translate so that \(0\in\operatorname{supp}\nu\). The one-dimensional norm is a multiple of the absolute value, so the classical theorem covers it; \(0<\alpha<d\) and \(d\ge2\). Restricting \(N\) to a linear subspace preserves this class: \(N\) is analytic away from zero by the transverse radial parametrization of \(\partial K\), and its Hessian is positive definite on tangent vectors to the level surface. This condition restricts to tangent vectors of the subspace level surface.

If a \(C^1\) function \(f\) vanishes on \(\operatorname{supp}\nu\) and \(Df(z)\ne0\) at some support point, a nonzero tangent of \(\nu\) at \(z\) is supported on the tangent hyperplane to \(\{f=0\}\). Indeed each rescaled support point in a fixed bounded region has linearized \(f\)-coordinate tending uniformly to zero. Tangents of a uniform measure at every support point are again nonzero and uniform for the restricted norm. This contradicts minimal dimension. Thus \(Df=0\) on the support, and induction shows that every positive-order derivative of any smooth \(f\) vanishing on the support also vanishes there.

Take any smooth compactly supported \(\phi:[0,\infty)\to\mathbb R\) constant near zero. The convolution \(\Phi_{\phi,\nu}(x)=\int\phi(N(x-y))\,d\nu(y)\) is smooth and constant on the support by uniformity, so all its positive-order derivatives vanish there. This also holds for every normalized dilation
\[
\nu_r=r^{-\alpha}(y\mapsto y/r)_\#\nu
\]
at zero, either by the preceding argument or by rescaling \(\phi\). Use a subsequential vague limit \(\lambda\) of \(\frac1T\int_0^T\nu_{e^t}\,dt\) as \(T\to\infty\). Existence follows from the fixed uniform mass bound on every centered compact ball; a continuous nonzero nonnegative radial bump supported near zero has the same strictly positive integral for every dilate, so \(\lambda\ne0\). For each fixed \(a>0\), normalized dilation by \(a\) shifts the averaging interval by \(\log a\); the two end intervals contribute \(O(|\log a|/T)\) against each compactly supported test. Therefore \(\lambda(aE)=a^\alpha\lambda(E)\). The derivative tests \(D^\gamma[\phi(N(\cdot))]\) are smooth compactly supported, so
\[
D^\gamma\Phi_{\phi,\lambda}(0)=0\qquad(|\gamma|\ge1). \tag{1}
\]
We do not assume that this averaged measure is uniform. It has no atom at zero and in Euclidean polar coordinates has the form
\[
d\lambda(r\omega)=r^{\alpha-1}\,dr\,d\sigma(\omega),
\]
where \(\sigma\) is a finite nonzero positive measure on the Euclidean unit sphere. This follows by homogeneity on each cone of directions and then monotone class, with \(\sigma(U)=\alpha\lambda(\{0<|x|\le1,\ x/|x|\in U\})\).

## 2. Homogeneous translated-ball mass is constant inside the ball

Write \(G(x)=\lambda(x+K)\). For \(x\in\operatorname{int}K\), every ray from zero meets \(x+\partial K\) exactly at a positive radius \(\rho(x,\omega)\). The defining equation is \(N(\rho\omega-x)=1\). With \(z=\rho\omega-x\), the radial derivative is
\[
DN(z)\cdot\omega=\frac{1+DN(z)\cdot x}{\rho}\ge\frac{1-N(x)}{\rho}>0
\]
by the supporting dual norm inequality and Euler's identity. Thus
\[
G(x)=\frac1\alpha\int \rho(x,\omega)^\alpha\,d\sigma(\omega)
\]
is real analytic at every interior point: the analytic implicit solutions have a uniformly sized local complex extension in \(x\) with a uniform bound for all real \(\omega\), by compactness and transversality. On a smaller such neighborhood the positive radial root stays uniformly away from zero, permitting the analytic power and integration. Closed or open radial endpoints have zero mass.

Choose any nonzero smooth \(\eta\ge0\) supported in \((1,2)\), and put \(\phi(s)=\int_s^\infty\eta(t)\,dt\). Homogeneity gives
\[
\Phi_{\phi,\lambda}(x)=\int \eta(t)\lambda(x+tK)\,dt
=\int\eta(t)t^\alpha G(x/t)\,dt.
\]
The derivative at zero of order \(|\gamma|\) is \(D^\gamma G(0)\) times the strictly positive factor \(\int\eta(t)t^{\alpha-|\gamma|}\,dt\). By (1), all positive-order Taylor coefficients of \(G\) vanish. Hence \(G\) is constant on the connected interior of \(K\).

## 3. The normal-average fractional coefficient

We show that no nonzero positive \(\alpha\)-homogeneous measure with \(0<\alpha<d\) nonintegral can have the preceding constancy. This part in fact only needs a smooth positively curved \(K\). Denote by \(p(n)\) the inverse Gauss map, \(n\in\mathbb S^{d-1}\), and let \(dn\) be normalized spherical area. For all small \(\delta>0\), \(x_\delta(n)=p(n)-\delta n\) is in the interior uniformly in \(n\). We expand
\[
J(\delta)=\int_{\mathbb S^{d-1}}G(x_\delta(n))\,dn
=\int d\sigma(\omega)\int_0^\infty r^{\alpha-1}
\int_{\mathbb S^{d-1}}{\bf1}_K(p(n)-\delta n-r\omega)\,dn\,dr. \tag{2}
\]
The sign in (2) uses central symmetry of \(K\). All integrals have a common bounded effective radial range.

First use a smooth radial cutoff \(\chi(r)\) supported at small \(r\) and equal to one near zero. The complementary part of (2) is smooth in \(\delta\) through zero. For its boundary incidence at \(\delta=0\), write \(y=p(n)-r\omega\in\partial K\), with \(r\) bounded away from zero. If the derivative in the \(n\)-variables of \(N(y)-1\) vanishes, invertibility of \(Dp\) onto the tangent space of \(\partial K\) means the normal at \(y\) is \(\pm n\). By strict convexity, the plus case would give \(y=p(n)\), hence \(r=0\); the minus case gives \(y=-p(n)\) and \(r\omega=2p(n)\), so the \(r\)-derivative of \(N(y)-1\) is nonzero by Euler's identity. Thus the level surface is a submersion in \((n,r)\) uniformly near the compact incidence set for all \(\omega\). In local level-set coordinates the indicator simply integrates over one fixed half-line; a finite partition of unity on the common compact parameter set proves joint smoothness in \(\delta,\omega\). Any harmless large radial cutoff can be chosen to be one on the whole incidence set.

For the near part put \(s=\delta/r\) and use the level function, defined also at \(r=0\) by Taylor expansion,
\[
H(r,s,n,\omega)=\frac{N(p(n)-r(sn+\omega))-1}{r\,|DN(p(n))|},\qquad
H(0,s,n,\omega)=-s-n\cdot\omega.
\]
Let \(A_r(s,\omega)=\int{\bf1}_{H(r,s,n,\omega)\le0}\,dn\). For \(|s|\le1/2\) the zero set at \(r=0\) is uniformly transverse in \(n\), since \(|n\cdot\omega|\le1/2\) there. The same smooth-level coordinates now show that, uniformly on this range and over directions, the \(s\)-derivatives through any fixed order of \(A_r-A_0\) are \(O(r)\). For \(0\le s\le2\) the two indicators can differ only on \(|s+n\cdot\omega|\le C r\), a spherical band of mass \(O(r^{1/2})\) uniformly in \(s,\omega\) when \(d\ge2\). For \(s>2\) with \(\delta,r\) small, \(p(n)-\delta n-r\omega\) is inside \(K\) for all \(n,\omega\): the first-order gauge decrease is at least \(|DN(p(n))|(\delta-r)\), while the remainder is \(O((\delta+r)^2)\). The model \(A_0\) is then also one.

Let \(m=\lfloor\alpha\rfloor\). In the near integral, replacing \(A_r\) by \(A_0\) changes the expansion only by a degree-\(m\) polynomial in \(\delta\) and \(o(\delta^\alpha)\). Indeed, for \(r\ge2\delta\) Taylor expand \(A_r(s,\omega)-A_0(s,\omega)\) in \(s\) through order \(m\); the integrated remainder is at most
\[
C\delta^{m+1}\int_{2\delta}^{\operatorname{supp}\chi_{\max}}
r^{\alpha-m-1}\,dr=O(\delta^{m+1}).
\]
The coefficient integrals extend down to zero (the \(j\)-th derivative is \(O(r)\)); restoring the omitted \(r<2\delta\) contributions to those terms costs \(O(\delta^{\alpha+1})\). On \(r<2\delta\) the actual difference is \(O(r^{1/2})\) or zero by the preceding bounds, contributing \(O(\delta^{\alpha+1/2})\). These estimates are uniform in \(\omega\) and hence integrable against arbitrary \(\sigma\).

## 4. The model coefficient is nonzero

The model \(A_0(s,\omega)=A(s)\) is direction independent. For \(s\ge0\) it is
\[
A(s)=\frac12+c_d\int_0^{\min(s,1)} f(u)\,du,\qquad
f(u)=(1-u^2)^{(d-3)/2},
\]
where \(c_d>0\) is the density normalization of a spherical coordinate. In the model one can use a sharp radial cutoff at any fixed small radius \(R\); changing the cutoff away from zero adds a smooth term. Rescaling to \(R=1\) does not change a coefficient of \(\delta^\alpha\). By Tonelli, for \(0<\delta<1\),
\[
\int_0^1 r^{\alpha-1}A(\delta/r)\,dr
=\frac{1}{2\alpha}+
\frac{c_d}{\alpha}\int_0^\delta f(u)\,du+
\frac{c_d}{\alpha}\delta^\alpha\int_\delta^1 u^{-\alpha}f(u)\,du. \tag{3}
\]
Expand the even analytic \(f\) at zero as \(\sum a_j u^{2j}\). Subtract all terms with \(2j+1<\alpha\) in the last integral and integrate those monomials exactly. This gives integer powers of \(\delta\) through degree \(m\), a remainder \(o(\delta^\alpha)\), and the coefficient of \(\delta^\alpha\)
\[
\frac{c_d}{\alpha}\left(\int_0^1u^{-\alpha}\Big(f(u)-\sum_{2j+1<\alpha}a_j u^{2j}\Big)\,du+
\sum_{2j+1<\alpha}\frac{a_j}{2j+1-\alpha}\right)
=\frac{c_d}{2\alpha}\,
\frac{\Gamma((1-\alpha)/2)\,\Gamma((d-1)/2)}{\Gamma((d-\alpha)/2)}. \tag{4}
\]
The equality is the beta integral after substituting \(u^2=v\) for \(\Re\alpha<1\), and its meromorphic continuation by the displayed Taylor subtractions. Formula (4) is finite and nonzero since \(\alpha\) is nonintegral and \(\alpha<d\). The same coefficient in (2) is multiplied by the strictly positive \(\sigma(\mathbb S^{d-1})\); all other terms through order \(\alpha\) are a polynomial. This expansion cannot be constant even on the one-sided interval \(\delta>0\), a contradiction. \(\square\)
