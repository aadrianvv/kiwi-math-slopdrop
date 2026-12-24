# Ordering, and reversal, of Brownian local time on deterministic curves

Let \(B\) be standard real Brownian motion started at zero, and write \(L_T(f)=L_T^0(B-f)\) in the occupation-density normalization. Two statements separate the roles of a curve's shape and its amplitude.

1. **Concave increasing curves.** Suppose \(f,g\) on \([0,T]\) are continuous, absolutely continuous with square-integrable derivatives, and \(f\) and \(g-f\) are each nonnegative, nondecreasing and concave. Then \(L_T(g)\) is stochastically dominated by \(L_T(f)\). In particular this holds for \(f=a_1F,\ g=a_2F\), \(0\le a_1\le a_2\), for every such \(F\). This gives an affirmative answer to the concave clause of [Burgess Davis (1998), p. 87, after (5)](https://nyjm.albany.edu/j/1998/3A-6p.pdf#page=7) when read in the natural nonnegative nondecreasing class, and gives an ordering between curves, not only a comparison to zero. Concavity alone, with no sign or monotonicity hypothesis at all, is not enough (see §3).
2. **Every shared smooth LIL cutoff reverses the proposed order at some finite time.** Let \(F\) be any smooth nonnegative function with \(F(t)=0\) for \(t\le50\) and \(F(t)=\sqrt{2t\log\log t}\) for \(t\ge100\). No assumption of monotonicity in the intervening interval is necessary. There exist \(T\in(50,100)\), \(x>0\) and \(a_0>0\), depending on \(F\), such that for every \(0<a_1<a_2<\min(1,a_0)\),
\[
 \mathbb P\{L_T(a_1F)>x\}
 <
 \mathbb P\{L_T(a_2F)>x\}.
 \tag{1}
\]
This gives a negative answer to the deterministic-time stochastic order in [Burdzy–San Martín (1995), Problem (i), author PDF pp. 2–3](https://digital.lib.washington.edu/bitstreams/f3956a36-0d86-40e8-95a4-f389df417323/download#page=3) for the family with one common cutoff and proportional amplitudes \(a=1-\varepsilon\). It fails for every permissible common cutoff (including every nondecreasing one), not just one chosen artifact. The argument makes no claim at arbitrarily large observation times or for independently selected unrelated cutoffs at different amplitudes. Their separate Problem (ii), about two general increasing curves, was answered negatively by Davis in the added-in-proof sentence; Davis's [1998 BLMS paper](https://doi.org/10.1112/S0024609397003470) proves the sharp factor-two bound against the zero curve for the general increasing class. We use a different meander covariance comparison which forces a reversal along each of these proportional families.

## 1. A folded-Gaussian comparison

Let \(K\) be a real positive definite precision matrix with nonpositive off-diagonals. For each \(h\ge0\) coordinatewise, let \(X_h\) be Gaussian with covariance \(K^{-1}\) and mean \(K^{-1}h\). Then
\[
 h\le h'\quad\Longrightarrow\quad |X_h|\le_{\mathrm{st}} |X_{h'}|
 \quad\text{in coordinatewise stochastic order}.
 \tag{2}
\]
On \(r\in(0,\infty)^n\) factor the density of \(|X_h|\) into a constant times \(\exp(-\tfrac12\sum K_{ii}r_i^2)\) times the partition function of signs \(\sigma_i=\pm1\), whose exponent is
\[
 U(r,\sigma)=\sum_{i<j}(-K_{ij})r_i r_j\sigma_i\sigma_j+
              \sum_i h_i r_i\sigma_i .
\]
All couplings and fields are nonnegative. By the [Griffiths–Kelly–Sherman inequalities](https://doi.org/10.1063/1.1664600), any spin product expectation is nonnegative and any two spin products have nonnegative covariance. For \(i\ne j\) the mixed derivative of the log partition function is
\(\mathbb E(\partial_{ij}U)+\operatorname{Cov}(\partial_iU,\partial_jU)\ge0\), by these two inequalities and the nonnegative coefficients. The Gaussian diagonal factor has zero mixed derivatives. Thus the folded density is log-supermodular, and its measure is associated by the continuous FKG inequality (see the original [Karlin–Rinott MTP2 paper](https://doi.org/10.1016/0047-259X(80)90065-2), which also treats centered folded normals).

For the straight interpolation from \(h\) to \(h'\), the derivative of the log folded density in the interpolation parameter, apart from a constant independent of \(r\), is \(\sum (h'_i-h_i)r_i\mathbb E\sigma_i\). Each magnetization is nonnegative and increasing in all \(r_j\), again by GKS monotonicity in the fields and couplings. The density ratio of \(h'\) to \(h\) is therefore increasing in \(r\). Association under \(h\) gives (2): for any bounded increasing test, its covariance with this density ratio is nonnegative, first with truncated ratio and then by dominated/monotone convergence.

At finite times \(0<t_1<\dots<t_n=T\), the Brownian precision is the matrix of \(\sum_{i=1}^n(x_i-x_{i-1})^2/(t_i-t_{i-1})\), \(x_0=0,t_0=0\), so its off-diagonals are nonpositive. For a nonnegative nondecreasing concave curve \(u\), the \(i<n\) coordinate of \(Ku\) is the divided slope \((u_i-u_{i-1})/(t_i-t_{i-1})\) minus the succeeding slope, with the initial slope computed from the imposed coordinate \(u_0=0\). It is nonnegative by concavity, including if \(u(0)>0\), which only increases the first slope. The last coordinate is the nonnegative final slope. Thus \(Kf\le Kg\) and \(Kf\ge0\) under the stated hypotheses. Folding a Gaussian with mean \(-u\) has the same law as folding one with mean \(u\), by global sign reflection. Equation (2) compares all Riemann sums of \(\mathbf1_{\{|B_s-u(s)|<b\}}\) for every fixed \(b>0\), in reverse order. Their boundary level sets have Lebesgue measure zero almost surely, by Fubini and the Gaussian density at every positive time, so the sums converge. Divide by \(2b\) and send \(b\downarrow0\) by occupation density. The local-time spatial continuity here also follows from Cameron–Martin equivalence to Brownian motion started at \(-u(0)\). Stochastic order is closed under weak limits, proving statement 1.

## 2. A strict variance deficit in the final half of a Brownian meander

Write \(\mathcal A_x=\{L_T(0)\le x\}\), and let \(M\) be a Brownian meander of duration \(T\). As \(x\downarrow0\), the law of \(|B|\) conditional on \(\mathcal A_x\) converges on continuous paths to \(M\), with uniformly bounded moments of the supremum of every fixed order. Indeed Tanaka and reflection give \(|B|=W+L\) and \(L_t=-\min_{u\le t}W_u\), where \(W\) is standard Brownian motion. On \(\mathcal A_x\), \(W+x\) is Brownian motion from \(x\) conditioned to stay positive up to \(T\), and \(\||B|-(W+x)\|_\infty\le x\). For the conditioning limit and moment bound use the killed-Brownian to BES(3) transform: for any nonnegative path functional \(G\),
\[
 \mathbb E_x[G(W)\mid T_0>T]
   =\frac{x}{\mathbb P_x(T_0>T)}
       \mathbb E_x^{\mathrm{BES}(3)}\frac{G(R)}{R_T}.
\]
The prefactor has a finite positive limit by reflection. BES(3) from \(x\) is the radius of three-dimensional Brownian motion from \((x,0,0)\), so the paths couple uniformly to those from zero; the inverse endpoint moments of orders \(<3\) are uniformly bounded for \(0\le x\le1\) by its three-dimensional Gaussian density. This gives the meander limit and the moment bounds. The meander has positive minimum on every \([s,T]\), \(s>0\), almost surely. Therefore \(B\) has a single sign there with conditional probability tending to one. The squared value of a continuous linear path functional supported in that segment, and bounded in absolute value by \(C\sup |B|\) before squaring, has conditional expectation tending to its meander expectation.

We show that for any nonzero smooth real \(u\) supported in \([T/2,T]\), without a sign assumption,
\[
 \mathbb E\left(\int_{T/2}^T u(s)\,dM_s\right)^2
 <\int_{T/2}^T u(s)^2\,ds.
 \tag{4}
\]
Integrals on the left may be interpreted by pathwise integration by parts with smooth deterministic \(u\); no drift-integrability issue at time \(T\) is needed.

For \(0<s<t<T\), let \(h_t(y)=\mathbb P_y(T_0>T-t)\) for \(y>0\), and let \(P^D\) be the Brownian semigroup killed at zero. Put \(\omega_s(y)=y s^{-3/2}\exp(-y^2/(2s))\). The meander density at time \(s\) is \(\sqrt T\,\omega_s(y) h_s(y)\), as follows by letting the initial point tend to zero in the killed Gaussian density; its conditional transition from \((s,y)\) uses \(P^D_{t-s}\) with weights \(h_t/h_s(y)\). Differentiating \(C(s,t)=\mathbb E M_s M_t\) in \(t\) therefore gives
\[
 A(s,t):=\partial_t C(s,t)
  =\sqrt T\int_0^\infty y\,\omega_s(y)\,(P^D_{t-s}h_t')(y)\,dy
 \tag{5}
\]
where the prime on \(h_t'\) is a spatial derivative. For this derivative one uses the backward heat equation for \(h_t\), so \((\partial_t+\tfrac12\partial_{yy})(y h_t)=h_t'\). The same heat calculation in the one-time density gives \(\frac{d}{dt}\mathbb E M_t^2=1+2A(t,t)\). Since \(\partial_s\omega_s=\omega_s''/2\), integration by parts in (5) gives the off-diagonal mixed derivative
\[
 K(s,t):=\partial_s A(s,t)
  =-\sqrt T\int_0^\infty \omega'_s(y)\,(P^D_{t-s}h_t')(y)\,dy
  \qquad (s<t).
 \tag{6}
\]
Indeed differentiating the semigroup in \(s\) contributes minus one half its spatial second derivative, and transferring it to \(y\omega_s\) leaves \(-\omega'_s\). The zero boundary values and Gaussian decay eliminate all boundary terms. Define \(K(t,s)=K(s,t)\). For \(s\ge T/2\) this kernel is bounded up to the terminal time, since \(\|\omega'_s\|_\infty\) is bounded there, the killed heat kernel contracts \(L^1\), and \(\int_0^\infty h_t'=1\). Also \(A(s,t)\to A(t,t)\) as \(s\uparrow t<T\) by the killed heat semigroup at zero time.

For two disjoint intervals their meander increments' mixed second moment is the integral of \(K\) over their product, by differentiating \(C\) as above. For one interval \([a,b]\subset[T/2,T)\), differentiate \(\mathbb E(M_t-M_a)^2\) in \(t\in(a,b)\): its derivative is \(1+2[A(t,t)-A(a,t)]\). Equation (6) therefore gives its squared-increment expectation as \(b-a+\int_a^b\int_a^b K(s,t)\,ds\,dt\). These identities extend to \(b=T\) by continuity and the supremum moment bound. They yield, by Riemann sums for the smooth integrand and integration by parts,
\[
 \mathbb E\left(\int_{T/2}^T u(s)\,dM_s\right)^2
 =\int_{T/2}^T u(s)^2\,ds
  +\int_{T/2}^T\int_{T/2}^T u(s)u(t)K(s,t)\,ds\,dt .
 \tag{7}
\]
The Riemann sums converge in \(L^2\) since the pathwise integration-by-parts estimate bounds them by \((2\|u\|_\infty+\int|u'|)\sup M\). This derivation includes the diagonal bracket in (7), rather than mistaking it for part of the bounded off-diagonal kernel.

Here the negative sign in (7) can be seen exactly even for signed \(u\). Write \(p_v\) for the one-dimensional centered normal density of variance \(v\) and \(\Phi\) for the standard normal CDF. Direct Gaussian convolution gives, for \(s<t\),
\[
 (P^D_{t-s}h_t')(y)=2p_{T-s}(y)\,[2\Phi(\beta y)-1],\qquad
 \beta=\sqrt{\frac{T-t}{(t-s)(T-s)}}.
\]
Inserting this in (6), use
\(\int_0^\infty e^{-\kappa y^2}\operatorname{erf}(\beta y/\sqrt2)\,dy
=(\pi\kappa)^{-1/2}\arctan(\beta/\sqrt{2\kappa})\),
and its derivative in \(\kappa=T/(2s(T-s))\). This integral follows immediately by differentiating in \(\beta\) and using its value zero at \(\beta=0\). Substitution and simplification give
\[
 -K(s,t)=\frac{2}{\pi T}
 \left[\arcsin(\rho)-e^{-\min(r_s,r_t)}\rho\sqrt{1-\rho^2}\right],
 \quad r_s=\log\frac{s}{T-s},\quad \rho=e^{-|r_s-r_t|/2}.
 \tag{8}
\]
For clarity, the arctangent variable before this simplification is
\(c=\sqrt{s(T-t)/(T(t-s))}\), and the bracket is
\(\arctan c-\frac{T-s}{s}\frac{c}{1+c^2}\);
\(\arctan c=\arcsin\rho\) and \(c/(1+c^2)=\rho\sqrt{1-\rho^2}\).

For \(s,t\ge T/2\), both logit coordinates are nonnegative. Let \(v(r)=e^{-r/2}\), so \(e^{-\min(r,r')}\rho=v(r)v(r')\). The power series are
\(\arcsin\rho=\rho+\sum_{j\ge1} a_j\rho^{2j+1}\) and
\(\sqrt{1-\rho^2}=1-\sum_{j\ge1} b_j\rho^{2j}\), with \(a_j,b_j>0\) and finite sums of coefficients. Thus (8) is a positive combination of positive semidefinite kernels: powers of the stationary OU covariance \(\rho=e^{-|r-r'|/2}\), powers multiplied by \(v(r)v(r')\), and
\[
 \rho-v(r)v(r')=\int_0^{\min(r,r')}e^{-(r+r'-2w)/2}\,dw,
\]
the covariance of OU from zero. The last term is strictly positive as a quadratic form on any nonzero absolutely continuous finite signed measure on the logit half-line: by Fubini its form is the integral of
\(\big(\int_{[w,\infty)}e^{-(r-w)/2}\mu(dr)\big)^2\);
if zero, the continuous weighted tail is identically zero and hence \(\mu=0\). Apply this to the image of \(u(s)\,ds\) under \(s\mapsto r_s\), which is absolutely continuous and nonzero. The series and quadratic-form integration interchange by absolute summability. This proves (4) from (7).

## 3. Cameron–Martin reversal for every shared cutoff

Choose \(T\in(50,100)\) for which \(F'\) is not identically zero on \([0,T]\); one exists since \(F(50)=0<F(100)\), by continuity. The derivative is supported in \([50,T]\) up to \(T\), inside \([T/2,T]\). Write \(Z=\int_0^T F'(v)dB_v\), a continuous linear path functional by integration by parts (the derivative vanishes until 50). Under ordinary Wiener measure its second moment is \(\int_0^T(F')^2\). By (4) and the conditional meander limit and sign observation, for all sufficiently small \(x>0\),
\[
 \mathbb E[Z^2\mid\mathcal A_x]<\mathbb E Z^2 .
 \tag{9}
\]
Now write \(F_x(a)=\mathbb P\{L_T(aF)\le x\}\). The Cameron–Martin formula gives
\[
 F_x(a)=\mathbb E[\mathbf1_{\mathcal A_x}
        \exp(-aZ-a^2\mathbb E Z^2/2)] .
\]
It is analytic near zero because \(Z\) is Gaussian, with first derivative zero by sign reflection. By (9) its second derivative at zero is strictly negative. Hence \(F_x\) is strictly decreasing on some interval of positive amplitudes, proving (1) for this arbitrary shared cutoff.

Separately, if “all concave curves” is read literally without any restrictions, choose a smooth nonnegative derivative \(u\) increasing from zero after \(T/2\) and positive up through \(T\). Its integral \(G\) from 0 is nonnegative convex. The same proof reverses the comparison between zero and a small positive multiple of \(G\). Brownian sign symmetry makes this a reversal against zero for the smooth concave **nonpositive, nonincreasing** curve \(-aG\). This does not contradict the positive theorem, nor does it assert failure for concave nonnegative curves without monotonicity. An exact flat cutoff followed by an increase cannot itself belong to the nondecreasing concave class.
