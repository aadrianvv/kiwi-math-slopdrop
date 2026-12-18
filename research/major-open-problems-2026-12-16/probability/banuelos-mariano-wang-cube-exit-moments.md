# The Brownian cube conjecture fails, while its full box inequality holds

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

Write \(\tau_D\) for the first exit of standard Brownian motion (generator \(\Delta/2\)), \(\lambda(D)\) for the first eigenvalue of \(-\Delta\), and
\[
 F_{p,d}(D)=\lambda(D)^p\sup_{x\in D}\mathbb E_x\tau_D^p.
\]
Let \(B_d\) be the unit Euclidean ball, \(Q_d=(-1,1)^d\), and \(R_a=\prod_{i=1}^d(-a_i,a_i)\). Bañuelos–Mariano–Wang [arXiv:2003.06867v4, PDF p.19, Conjecture 5.4 and Remark 5.5](https://arxiv.org/pdf/2003.06867v4#page=19) propose the cube as the maximizer in the class of bounded convex domains symmetric under each coordinate reflection, and explicitly leave (5.22) unresolved even for planar rectangles at \(p=1\). Already [June 2020 v2, PDF p.21, Conjectures 6.7 and 6.8](https://arxiv.org/pdf/2003.06867v2#page=21) states the two all-dimensional questions separately. [March v1](https://arxiv.org/abs/2003.06867v1) has a planar unconditional conjecture (6.2) and already states its separate box conjecture (6.3); the counterexample here does not settle the planar unconditional class. The published 2023 paper is Trans. AMS 376, 5409–5432.

**Theorem.** The published full-dimensional conjecture is false. For every fixed \(p>0\),
\[
 F_{p,d}(B_d)\sim (d/4)^p,\qquad F_{p,d}(Q_d)\sim(\pi^2 d/(8\log d))^p.
 \tag{1}
\]
On the other hand, in *every* dimension, for all \(t>0\), \(\lambda(R_a)\tau_{R_a}\) from the center is stochastically bounded above at time \(t\) by \(\lambda(Q_d)\tau_{Q_d}\), with strict survival inequality unless \(R_a\) is a dilation of \(Q_d\). Thus (5.22) holds for all real \(p>0\), with precisely the expected equality after fixing scale.

There is also a sharp joint-dimension comparison. If \(p_d/d\to c\in(0,\infty)\), then
\[
 \frac1d\log\frac{F_{p_d,d}(B_d)}{F_{p_d,d}(Q_d)}
 \ \longrightarrow\ H_B(c)-H_Q(c).
 \tag{2}
\]
The two functions are explicit in Sections 3–4. Their difference changes sign exactly once, from positive to negative, at a constant \(c_*\in(0,\infty)\). This compares only the ball and cube, not the unknown maximizers in each regime. The ball wins eventually for *every* sequence \(p_d>0\) with \(p_d/d\to0\); the cube wins against the ball if \(p_d/d\to\infty\). No finite-\(d\) crossing uniqueness or sign on the critical window \(p_d/d\to c_*\) is claimed.

## 1. The box inequality and centered starting points

For a bounded centrally symmetric convex domain, the survival probability at each time is maximized at the center. For finitely many time checks, restrict Brownian positions to the product of copies of a compact centrally symmetric homothetic inner domain. Gaussian measure of that product as a function of the translated starting vector is even and log-concave by Prékopa, hence maximal at zero. Let the check grids increase to a dense set, then enlarge the inner homothetic domains to \(D\). Each trajectory remaining in \(D\) through the check horizon lies in one of these inner domains by compactness of its path image; this avoids any closed-versus-open first-hit issue.

Let \(Z=(\pi^2/8)\tau_{(-1,1)}\) from zero, \(S(x)=\Pr(Z>x)\), and \(E_k\) be independent mean-one exponentials. The centered interval exit solves the one-dimensional Laplace boundary-value problem and has transform \(\operatorname{sech}\sqrt{2s}\). The cosh product gives
\[
 Z\ \stackrel{\mathrm{law}}=\ \sum_{k\ge0}\frac{E_k}{(2k+1)^2},\qquad
 S(x)=\frac4\pi\sum_{k\ge0}\frac{(-1)^k}{2k+1}e^{-(2k+1)^2x}\quad(x>0).
 \tag{3}
\]
The second identity is the elementary cosine expansion for the Dirichlet heat equation on the interval. The first series is a.s. finite. Finite sums of independent exponentials have log-concave densities by convolution and log-concave survival by Prékopa. Their tails tend pointwise to \(S\), so \(S\) is log-concave.

In fact, with \(h=-(\log S)'\), \(0<h(x)<1\) for every \(x>0\). Write \(Z=E_0+T\) independently: the density at \(x\) is \(\mathbb E[e^{T-x};T<x]\), strictly positive because a finite block of the terms can all be small and the remaining tail has arbitrarily small mean; the survival adds \(\Pr(T\ge x)>0\). Also \(h(x)\to1\) as \(x\to\infty\) by (3). Log-concavity and real analyticity for \(x>0\) now give strict log-concavity: any affine interval would imply a constant hazard everywhere, contradicting \(h<1\) and \(h(\infty)=1\).

Scaling and coordinate independence, with \(w_i=a_i^{-2}/\sum_j a_j^{-2}\), give
\[
 \Pr\big(\lambda(R_a)\tau_{R_a}/2>t\big)
 =\prod_i S(w_i t)\le S(t/d)^d
 =\Pr\big(\lambda(Q_d)\tau_{Q_d}/2>t\big).
 \tag{4}
\]
Strictness is exactly Jensen strictness on nonconstant \(w_i\); integration gives the assertion about moments. Literal equality \(R_a=Q_d\) in the source evidently requires the scale normalization, since the functional is dilation invariant.

## 2. Fixed moment order

For one interval exit in unscaled Brownian time, the reflection principle bounds \(\Pr(\tau_{(-1,1)}\le t)\) between \(2\overline\Phi(t^{-1/2})\) and \(4\overline\Phi(t^{-1/2})\). At \(t=u/(2\log d)\), \(d\) times this probability is between constant multiples (depending on fixed \(u\)) of \(d^{1-1/u}/\sqrt{\log d}\). Thus \(2\log d\,\tau_{Q_d}\to1\) in probability. Log-concavity with \(S(0)=1\) gives \(S(s+t)\le S(s)S(t)\) for \(s,t\ge0\). Choosing any \(u_0>1\), the survival of \(2\log d\,\tau_{Q_d}\) at \(u_0\) is at most \(1/2\) for all large \(d\). Submultiplicativity from (4) gives uniformly exponential tails at the multiples of \(u_0\), hence convergence of every fixed positive moment.

The ball moments have \(\mathbb E_x\tau_{B_d}=(1-|x|^2)/d\) and \(\mathbb E_0\tau_{B_d}^2=(d+4)/(d^2(d+2))\). The second expression follows by solving \(\Delta m_2=-4m_1\) with a quadratic polynomial in \(|x|^2\) vanishing at radius one. Thus \(d\tau_{B_d}\to1\) in \(L^2\). Markov's inequality at time \(2/d\), uniformly over all starts, and the Markov property then give uniform exponential tails for \(d\tau_{B_d}\), hence convergence of every fixed positive moment.

Here \(\lambda(Q_d)=\pi^2 d/4\) and \(\lambda(B_d)=j_{\nu,1}^2\sim d^2/4\), with \(\nu=d/2-1\). For the leading Bessel zero asymptotic alone, the positive ball ground state is radial and the unweighted radial Dirichlet operator is \(-\partial_r^2+(\nu^2-\tfrac14)/r^2\). At large \(\nu\) its first eigenvalue is at least \(\nu^2-\tfrac14\), and testing the first sine on \((1-\nu^{-2/3},1)\), zero extended, gives the upper equivalent \(\nu^2(1+o(1))\). This proves (1). The source's sharp universal upper asymptotic for \(p\ge1\) already uses balls for its lower half; the comparison new to this argument is the logarithmic loss of the conjectured cube.

## 3. Large deviations for the normalized ball time

Put \(X_{B,d}=\lambda(B_d)\tau_{B_d}/2\), \(X_{Q,d}=\lambda(Q_d)\tau_{Q_d}/2\), and \(z_0=j_{\nu,1}^2\). The classical Ciesielski–Taylor exponential representation, extended by Kent, is
\[
 X_{B,d}\stackrel{\rm law}=\sum_{k\ge1} a_k E_k,\qquad
 a_k=\frac{z_0}{j_{\nu,k}^2}.
 \tag{5}
\]
See the references and exact hypotheses in [Clark, arXiv:2610.19233, (1)–(4)](https://arxiv.org/html/2610.19233v1#S1). Alternatively, the radial Laplace ODE gives \(\mathbb E_0e^{-s\tau_{B_d}}=1/f_\nu(-2s)\), where \(f_\nu(u)=\prod_{k\ge1}(1-u/j_{\nu,k}^2)\), and [the classical Bessel product](https://dlmf.nist.gov/10.21.E15) gives (5). Here \(f_\nu(0)=1\) and \(u f_\nu''+(\nu+1)f_\nu'+f_\nu/4=0\). These distribution formulas and their coefficient recurrences are classical ingredients, not claimed as new.

For \(\sigma_m=\sum_k j_{\nu,k}^{-2m}\), substitution of \(-f_\nu'/f_\nu=\sum_{m\ge1}\sigma_m u^{m-1}\) into this ODE gives
\[
 \sigma_1=\frac{1}{4(\nu+1)},\qquad
 (\nu+m)\sigma_m=\sum_{i=1}^{m-1}\sigma_i\sigma_{m-i}\quad(m\ge2).
\]
Induction with the Catalan recurrence gives \(\nu^{2m-1}\sigma_m\to C_{m-1}/4^m\) at each fixed \(m\), where \(C_j\) is the \(j\)-th Catalan number. Since \(a_1=1\), \(a_k\le1\), and \(\sum a_k/d\) is bounded, expanding the log mgf and its first two derivatives gives compact-uniform convergence on \(0\le\theta<1\):
\[
 \kappa_d(\theta):=\frac1d\log\mathbb E e^{\theta X_{B,d}}\ \longrightarrow\
 \kappa(\theta)=\frac{1-\sqrt{1-\theta}+\log((1+\sqrt{1-\theta})/2)}2.
 \tag{6}
\]
Indeed \(\kappa'(\theta)=\frac18\sum_{j\ge0} C_j(\theta/4)^j=1/[4(1+\sqrt{1-\theta})]\). The derivatives are dominated by the corresponding differentiated geometric series on each compact subinterval. In particular \(\kappa'(0)=1/8,\ \kappa'(1-)=1/4\), and put \(b=\kappa(1-)=(1-\log2)/2\).

The endpoint must not be inferred simply from (6), because \(X_{B,d}\) has an actual rate-one exponential factor. Set \(Y_d=\sum_{k\ge2} a_k E_k\), and \(g_\nu(u)=f_\nu(u)/(1-u/z_0)\). Both \(g_\nu(z_0)\) and \(\mathbb E e^{Y_d}=1/g_\nu(z_0)\) are finite positive: for each fixed \(d\), \(a_2<1\) and \(\sum a_k<\infty\). Let \(d\widehat{\Pr}=e^{Y_d}d\Pr/\mathbb E e^{Y_d}\). Evaluating the equation of \(f_\nu\) and its first derivative at \(z_0\) gives
\[
 -z_0g_\nu'(z_0)/g_\nu(z_0)=(\nu+1)/2,\qquad
 z_0^2 g_\nu''(z_0)/g_\nu(z_0)=(\nu+1)(\nu+2)/3-z_0/12.
\]
Consequently \(\widehat{\mathbb E}Y_d=d/4\) and
\[
 \widehat{\operatorname{Var}}(Y_d)=\big(z_0-(\nu+1)(\nu+5)\big)/12=o(d^2).
\]
By convexity, \(d^{-1}\log\mathbb E e^{\theta Y_d}\) is \(1/4\)-Lipschitz on \([0,1]\), and agrees asymptotically with (6) on \([0,1)\). Hence
\[
 B_d^{\rm tail}:=\mathbb E e^{Y_d}=\exp(db+o(d)).
 \tag{7}
\]
The decomposition \(X_{B,d}=E_1+Y_d\) gives, for every \(t>0\),
\[
 e^{-t} B_d^{\rm tail}\,\widehat{\Pr}(Y_d\le t)
 \ \le\ \Pr(X_{B,d}>t)\ \le\ e^{-t}B_d^{\rm tail}.
 \tag{8}
\]
For fixed \(x>1/4\), the two bounds are equivalent at \(t=dx\) by the tilted variance estimate.

For \(x\in(1/8,1/4)\), exponential Chebyshev from (6) gives the upper large-deviation bound with Legendre parameter \(\theta(x)\) determined by \(\kappa'(\theta)=x\). For the lower bound tilt \(X_{B,d}\) by any \(\theta(y)\) with \(x<y<1/4\). On \(|X_{B,d}/d-y|<\eta<y-x\), the change-of-measure factor is at least \(\exp\{d(\kappa_d(\theta(y))-\theta(y)(y+\eta))\}\), and the tilted probability tends to one by the first two derivative limits. Let \(\eta\downarrow0\) and \(y\downarrow x\). For \(0<x<1/8\), the tail tends to one by Section 2; the endpoints follow from monotonicity and continuity of the neighboring rate formulas. Thus at every \(x>0\),
\[
 \frac1d\log\Pr(X_{B,d}>dx)\longrightarrow -I_B(x),\qquad
 I_B(x)=
 \begin{cases}
 0&0<x\le1/8,\\
 -1/2+1/(16x)+\tfrac12\log(8x)&1/8\le x\le1/4,\\
 x-b&x\ge1/4.
 \end{cases}
 \tag{9}
\]
The cube rate is exact at finite \(d\): \(\Pr(X_{Q,d}>dx)=S(x)^d\).

## 4. Moment rate and one sign change

For \(c>0\), define
\[
 H_B(c)=\max_{x>0}\{c\log x-I_B(x)\},\qquad
 H_Q(c)=\max_{x>0}\{c\log x+\log S(x)\}.
 \tag{10}
\]
For \(p_d/d\to c\), each \(H_D(c)\) is the limit of \(d^{-1}\log\mathbb E (X_{D,d}/d)^{p_d}\). To verify directly, write the moment as \(p_d\int_0^\infty x^{p_d-1}\Pr(X_{D,d}>dx)\,dx\). A small closed interval to the right of any \(x>0\), taking its left endpoint for \(x^{p_d-1}\) and right endpoint for the tail, yields the lower bound. For the upper bound, partition a compact interval into finite small cells, using the other endpoint bounds, and let the mesh go to zero. The integral from zero to \(a\) is at most \(a^{p_d}\). For large \(x\), the ball tail is bounded by \(\exp\{d(C-x)\}\) from (7)–(8); the cube has the same bound by the alternating series \(S(x)\le(4/\pi)e^{-x}\). For \(p_d/d\) bounded, \(x^{p_d-1}e^{-dx}\le e^{-dx/2}\) beyond a sufficiently large fixed cutoff. These control the two discarded ends. The factors \((2d)^{p_d}\) cancel in the ratio, proving (2).

By (9), the unique ball maximizing \(x\) is
\[
 x_B(c)=\begin{cases} 1/[8(1-2c)]&0<c\le1/4,\\ c&c\ge1/4.\end{cases}
\]
The unique cube maximizing \(x\) solves \(x_Q(c)h(x_Q(c))=c\), since \(h>0\) is increasing and tends to one. Thus \((H_B-H_Q)'=\log(x_B/x_Q)\). For \(c\ge1/4\), this is negative because \(h<1\). For \(0<c<1/4\), its sign is the sign of
\[
 R(x)=xh(x)-\frac12+\frac{1}{16x},\qquad x=x_B(c).
\]
Here \(R(1/8)>0\). We verify \(R\) crosses through zero exactly once on \([1/8,1/4]\); the following rational bounds avoid any numerical assumption.

Let \(G(x)=\pi e^x S(x)/4\). By (3), \(G(x)=\sum_{k\ge0}(-1)^k e^{-4k(k+1)x}/(2k+1)\). For \(x\ge1/8\), term magnitudes decrease for the original series and for the first two derivative series after the constant. For the second derivative, the consecutive ratio from \(k\) to \(k+1\) is \(((k+2)/k)^2 (2k+1)/(2k+3)e^{-8(k+1)x}\); it is less than one for \(k=1\) using \(5.4e^{-2}<1\), and for \(k\ge2\) using \(4e^{-3}<1\). The first derivative ratio is smaller. Therefore
\[
 7/8<G\le1,\quad 0<G'\le8/(3e)<1,\quad -G''\le64/(3e)<8,\quad
 h'= (G'/G)^2-G''/G<11.
\]
In particular \(R'(x)<1+11x-1/(16x^2)<0\) on \([1/8,7/50]\). On the remaining three intervals with endpoints \(7/50,4/25,1/5,1/4\), use the increasing functions \(h(x)\) and \(\theta_B(x)=(8x-1)/(16x^2)\). The alternating-series bound
\[
 h(x)=1-G'/G\le 1-(8/3)e^{-8x}+(24/5)e^{-24x}
\]
at the successive right endpoints is respectively less than \(3/8,\ 3/5,\ 3/4\), each below \(\theta_B\) at its corresponding left endpoint. For explicit coarse exponential bounds it suffices to use \(e^{-32/25}>277/1000,\ e^{-96/25}<22/1000,\ e^{-8/5}>1/5,\ e^{-24/5}<9/1000,\ e^{-2}>135/1000,\ e^{-6}<3/1000\); these follow from the degree-30 Taylor sum for \(e^u\) and its geometric positive remainder bound. Thus \(R(x)=x(h-\theta_B)<0\) on \([7/50,1/4]\), as asserted.

Both \(H_D(c)\to0\) as \(c\downarrow0\): for the cube \(x_Q\to0,\ c=x_Q h(x_Q)\le x_Q\), so \(c\log x_Q\to0\) and \(\log S(x_Q)\to0\). For \(c\to\infty\), \(H_B(c)=c\log c-c+b\), whereas
\[
 H_Q(c)=c\log c-c+\log(4/\pi)+o(1)
\]
by \(S(x)\le (4/\pi)e^{-x}\) and evaluation at \(x=c\). Since \(\log(4/\pi)>b\) (equivalently \(\pi^2e<32\)), \(H_B-H_Q\) starts at zero, increases strictly for an initial interval, then decreases strictly to a negative limit. It has exactly one positive zero \(c_*\). The test equation in (10) defines it without numerical approximation.

## 5. Both outside aspect regimes

If \(p_d=o(d)\), monotonicity of positive power means gives
\[
 \limsup_d\big(\mathbb E(X_{Q,d}/d)^{p_d}\big)^{1/p_d}
 \le e^{H_Q(\delta)/\delta}\quad(\delta>0),
\]
which tends to zero as \(\delta\downarrow0\), since \(H_Q(\delta)/\delta\le\log x_Q(\delta)\). For the ball, all positive power means are at least its geometric mean, tending to \(1/8\) after division by \(d\). For the only needed logarithmic-integrability check, \(e^{|B_s|^2/(4t)}\) is a positive submartingale on \([0,t]\). Taking \(t=u/d\) gives
\[
 \Pr(d\tau_{B_d}\le u)\le 2^{d/2}e^{-d/(4u)}\le e^{-d/(8u)}\quad(0<u\le1/4).
\]
Combined with the exponential upper tails of Section 2 this and convergence in probability imply \(\mathbb E\log(d\tau_{B_d})\to0\). This proves the eventual strict comparison even when \(p_d\downarrow0\).

If \(p_d/d\to\infty\), (8) and \(\widehat{\mathbb E}Y_d=d/4\) show that the ball tail is \(B_d^{\rm tail}e^{-t}(1-o(1))\) uniformly for \(t\ge p_d/2\), with the same upper bound globally. For the cube, from (3), \(S(t/d)^d=(4/\pi)^d e^{-t}G(t/d)^d\), where \(G\le1\) always and \(G(t/d)\ge1-e^{-4p_d/d}/3\) on \(t\ge p_d/2\). Integrating tails, the normalized weight \(t^{p_d-1}e^{-t}/\Gamma(p_d)\) is the gamma density with mean and variance \(p_d\), whose mass on this range tends to one. It follows that
\[
 \frac1d\log\frac{F_{p_d,d}(B_d)}{F_{p_d,d}(Q_d)}\ \longrightarrow\
 b-\log(4/\pi)<0 .
\]

**Priority/scope.** The primary 2020 v2/2023 question, the classical Ciesielski–Taylor/Kent transform, known sharp fixed-\(p\) all-domain upper order for \(p\ge1\), and the different modern Bessel exit paper by Clark (fixed-index quadrature approximations, not the present comparison or large-dimension crossover) are distinct. The 2024 Bañuelos–Mariano paper [arXiv:2406.01778](https://arxiv.org/abs/2406.01778) treats the integral torsion functional, not the supremum or the present moments. Targeted searches for Conjectures 6.7/6.8 or 5.4, (5.22)/(5.23), the cube/ball counterexample and joint moment asymptotic found no previous statement of this refutation, box theorem, or crossover. No conclusion about the true maximizing unconditional bodies or the original planar subclass is implicit.
