# Gaussian persistence with a polynomial spectral zero and polynomial high frequencies

Research draft, 18 December 2026. Proposed proof, independently checked internally; not externally refereed. This is separate from the exponential prefactor for finite-memory Brownian windows.

## 1. A sharp two-scale phase

Let \(X\) be a real centered stationary Gaussian field on \(\mathbb R^d\), with covariance \(\int e^{it\cdot\xi}\,\rho(d\xi)\) for a finite symmetric spectral measure. Assume that for some \(\alpha>0\), \(H>0\), \(0<r<R<\infty\), \(\rho\) has densities satisfying
\[
 w(\xi)\asymp |\xi|^\alpha\quad (|\xi|<r),
 \qquad w(\xi)\asymp |\xi|^{-d-2H}\quad (|\xi|>R).
 \tag{1}
\]
In particular there is no atom at zero. In between, arbitrary finite measure is allowed. Two-sided comparisons are a.e. with positive constants. A continuous version exists by Gaussian moment bounds on small increments, using a finite spectral moment of any order less than \(\min(2,2H)\). Let
\[
 p_T(u)=\mathbb P\{X(t)>u\text{ for all }t\in[0,T]^d\},\qquad
 \delta_T=T^{-\alpha/(d+2H)},\quad \epsilon_T=\delta_T^H,\quad
 \kappa=d+\frac{d\alpha}{d+2H}.
\]

**Theorem.** For some \(u_0>0\) and all sufficiently large \(T\),
\[
 -\log p_T(u)\asymp
 \begin{cases}
 T^\kappa+u^2T^{d+\alpha}, &u\ge0,\\[2mm]
 T^d(\epsilon_T+|u|)^{-d/H}, &-u_0\le u\le0 .
 \end{cases}
 \tag{2}
\]
The comparison constants are uniform over the indicated \(T,u\). In particular the centered persistence has exactly the power \(T^\kappa\) in its logarithm, with no logarithmic loss. The conclusion also holds if all inequalities defining \(p_T\) are weak (the upper bound uses weak inequalities and the lower event is strictly above the barrier). The two spectra in (1), not just the order at zero, determine the power. No leading numerical constant is asserted.

This addresses a continuous polynomial-zero regime of the broad [Slepian 1962 one-sided barrier question](https://onlinelibrary.wiley.com/doi/10.1002/j.1538-7305.1962.tb02419.x). In [Feldheim–Feldheim–Nitzan's February 2017 slides, slide 43](https://u.cs.biu.ac.il/~feldhen/Papers/FFN%20slides.pdf#page=43), the continuous lower bound for spectra vanishing at zero is explicitly asked about. Their [published spectral method, arXiv:1709.00204v2](https://arxiv.org/pdf/1709.00204), Proposition 1 and §§2.1–2.2, give matching \(T\log T\) order on the lattice for polynomial zeros and note its failure in continuous time; Proposition 5 gives particularly fast continuous upper bounds under a spectral gap or sufficiently rapid vanishing and polynomial high-frequency lower tail. The present result gives matching continuous bounds for all pairs of polynomial orders in (1); it does not cover general vanishing spectra or gaps. The later [Feldheim–Feldheim–Mukherjee exponent theory](https://doi.org/10.1002/cpa.22255) and [Feldheim–Feldheim–Muirhead 2026 singularity asymptotics](https://arxiv.org/abs/2605.20587) have different targets (ordinary exponential exponents, and spectral divergence rather than a zero, respectively).

## 2. Upper bound on survival: dense lattice, smooth mean, simplex

Take a nonnegative \(C_c^\infty((0,1)^d)\) function \(\psi\ge1\) on \([1/3,2/3]^d\), and a mesh \(\delta\in(0,\delta_0]\), with \(\delta_0\) small and fixed. Define
\[
 A=\left(\frac{\delta}{T}\right)^d\sum_{j\in\mathbb Z^d}\psi(\delta j/T)X(\delta j),
 \qquad B=\left(\frac{\delta}{T}\right)^d\sum_j\psi(\delta j/T)\le C_\psi .
\]
Only sample points in the observation cube occur. Write \(C_\delta=[-\pi/\delta,\pi/\delta)^d\). The spectral measure of these samples is \(\rho\) folded onto \(C_\delta\), since the trigonometric polynomials of the samples are periodic in frequency with periods \(2\pi/\delta\). For \(\xi\in C_\delta\), the sum of the densities of the noncentral copies of this measure is bounded by
\[
 \sum_{k\ne0}w(\xi+2\pi k/\delta)
 \le C\delta^{d+2H}\sum_{k\ne0}|k|^{-d-2H}
 \le C'\delta^{d+2H}.
\]
Here \(|\xi+2\pi k/\delta|\ge c_d |k|/\delta\) for \(k\ne0\), and \(\delta_0\) ensures that these copies are entirely outside the radius \(R\). Using just \(k=(1,0,\dots,0)\) and the lower tail of (1) shows that the folded measure dominates \(c\delta^{d+2H}\,d\xi\) over the whole cell. Consequently the covariance matrix of any \(n\) distinct sampled points has smallest eigenvalue at least \(c'\delta^{2H}\), by orthogonality of \(e^{i\delta j\cdot\xi}\) on \(C_\delta\). Its Gaussian density is thus bounded by \((C\delta^{-H})^n\), uniform in the finite subset.

For the variance of \(A\), Poisson summation gives its Fourier multiplier
\[
 \left(\frac{\delta}{T}\right)^d\sum_j\psi(\delta j/T)e^{i\delta j\cdot\xi}
  =\sum_{k\in\mathbb Z^d}\widehat\psi\bigl(T(2\pi k/\delta-\xi)\bigr),
\]
with transform \(\widehat\psi(\zeta)=\int e^{-i\zeta\cdot x}\psi(x)\,dx\). On \(C_\delta\), for every fixed \(M>d\), its absolute value is at most \(C_{M,d}(1+T|\xi|)^{-M}\): the central term has that bound and the sum of the remaining terms is \(O((\delta/T)^M)\), which is no larger there up to a fixed constant. Integrate its square against the folded measure. For the central term of the measure, the local density bound near zero gives \(C T^{-d-\alpha}\) by rescaling; the finite mass away from zero contributes \(O(T^{-2M})\) and \(M\) can be large. For all noncentral copies use the displayed density upper bound and integral \(O(T^{-d})\). We obtain
\[
 \operatorname{Var} A\le C\bigl(T^{-d-\alpha}+T^{-d}\delta^{d+2H}\bigr).
 \tag{3}
\]

Now let \(b\in[0,u_0]\) and take
\[
 \delta=\max\{\delta_T,(C_0 b)^{1/H}\}
\]
where \(C_0\) is a large fixed constant; choose \(u_0\) sufficiently small so that \(\delta\le\delta_0\) once \(T\) is large. For a small fixed \(a>0\), split persistence above \(-b\) by whether \(A>a\delta^H\). The Gaussian tail and (3), since \(\delta\ge\delta_T\), bound this piece by \(e^{-c(T/\delta)^d}\). On the other piece, \(x_j=X(\delta j)+b\ge0\) on the full support of the weights and
\[
 \sum_{\delta j/T\in[1/3,2/3]^d}x_j
 \le (T/\delta)^d (a\delta^H+bB)
 \le C a n\delta^H ,
\]
where \(n\asymp(T/\delta)^d\) is the number of middle points. The last inequality holds by choosing \(C_0\ge C_\psi/a\). The translated simplex of these \(n\) coordinates has volume \((C a n\delta^H)^n/n!\). With the joint density bound and \(n!\ge(n/e)^n\), its probability is at most \((C'a)^n\). Choose \(a\) first so that \(C'a<1\), then \(C_0\). The sum of the two errors is bounded by \(e^{-c'(T/\delta)^d}\) for large \(T\), and \(\delta^H\asymp\epsilon_T+b\). This is the required upper bound on \(p_T(-b)\).

For \(u\ge0\), the centered upper bound applies by monotonicity. In addition the continuous mean \(T^{-d}\int \psi(t/T)X(t)\,dt\) has variance bounded by \(C T^{-d-\alpha}\), by the same Fourier integration without any folded copies. On survival it is at least \(u\int\psi\), so the Gaussian tail gives the upper bound \(p_T(u)\le e^{-c u^2T^{d+\alpha}}\). Taking the stronger of the two bounds gives the sum in (2) up to a constant.

## 3. Lower bound on survival: small balls and a low-frequency positive shift

First, the upper high-frequency bound in (1) alone gives, for \(0<e\le1\) and \(T\ge1\),
\[
 \mathbb P\{\sup_{[0,T]^d}|X|\le e\}\ \ge\ \exp(-C T^d e^{-d/H}).
 \tag{4}
\]
Here is a multiscale proof that also works at large or integer \(H\). Fix an integer \(k>H\). In \([0,\lceil T\rceil]^d\) use the nested dyadic cubes of side \(2^{-j}\), \(j\ge0\). On each cube let \(I_jX\) be the tensor interpolation polynomial at a fixed \(k^d\) grid of interior nodes (each coordinate corresponds to \(k\) distinct chosen nodes in \((0,1)\)). The interpolation maps have a uniform sup-norm bound \(L_{k,d}\) and reproduce every polynomial of degree at most \(k-1\) in each coordinate. For a child cube at level \(j\ge1\), the difference between its interpolation polynomial and the restriction of its parent's polynomial has sup norm at most \(L_{k,d}\) times the maximum of the residuals at its nodes. Each residual is the original node value minus the parent interpolant there. This is a Gaussian linear form with bounded coefficients, supported within diameter \(C_d2^{-j}\), annihilating all polynomials of total degree less than \(k\). Its spectral multiplier is bounded by \(C\min(1,(2^{-j}|\xi|)^k)\), by expanding each exponential about a fixed point of the parent cube. The residual's variance is at most \(C2^{-2jH}\): on compact frequencies this follows because \(k>H\); outside a fixed ball integrate \(s^{-1-2H}\min(1,(2^{-j}s)^{2k})\) and split at \(2^j\). The level-zero node values have uniformly bounded variance. There are at most \(C \lceil T\rceil^d 2^{jd}\) variables of level \(j\).

Choose \(J\ge0\) with \(2^{-JH}\asymp e\) and fix \(0<\beta<H\). Require every variable of level \(j\) in absolute value to be at most \(e_j=c_*e\,2^{-\beta|j-J|}\), with \(c_*\) small enough that \(L_{k,d}\sum e_j\le e\). This implies the event in (4). Indeed, initial interpolation and every increment on child cubes are bounded by \(L_{k,d}e_j\); telescope along the nested cube chain, and use uniform convergence of the interpolants to \(X\) on the compact cube by path continuity and uniform interpolation bounds. Values on mesh faces may use either consistent nested chain, as each polynomial estimate holds on the closed subcube.

Apply Šidák's Gaussian rectangle inequality (centered Gaussian linear forms with arbitrary dependence, each constrained symmetrically) to any finite number of these variables. For a level \(j\le J\) variable the standardized threshold is at least \(c2^{-(H+\beta)(J-j)}\), so the negative log of the individual probability is bounded by \(C(1+J-j)\). For \(j>J\) the standardized threshold is at least \(c2^{(H-\beta)(j-J)}\), so the negative log is bounded by \(C\exp(-c'2^{2(H-\beta)(j-J)})\). Zero-variance constraints are automatic. Multiplying by the respective counts and summing gives total negative log at most \(C T^d2^{Jd}\le C' T^d e^{-d/H}\); the coarse side uses geometrically decreasing counts and the fine side supergeometrically decreasing individual costs. Letting the number of levels tend to infinity proves (4) by continuity of probability from above.

For a positive shift, choose an even nonnegative \(\chi\in C_c^\infty(\mathbb R^d)\) supported in a fixed small annulus \(0<r_1<|\xi|<r_2\), with \(r_2\sqrt d<1/3\). Choose its integral large enough that
\[
 g_T(t)=\int e^{it\cdot\xi} T^d\chi(T\xi)\,d\xi\ge 1
 \quad (t\in[0,T]^d)
\]
by the cosine bound on the annulus. For large \(T\) this is a Cameron–Martin shift for \(X\), of squared norm at most \(C T^{d+\alpha}\). In fact, put \(a_T(\xi)=T^d\chi(T\xi)/w(\xi)\) on the small band and zero elsewhere. With the Gaussian spectral realization \(X(t)=G(e^{it\cdot\xi})\) on the conjugate-symmetric real subspace of \(L^2(\rho)\), the variable \(G(a_T)\) has covariance \(g_T(t)\) with \(X(t)\) and variance \(\int T^{2d}\chi(T\xi)^2/w(\xi)\,d\xi\le C T^{d+\alpha}\), by the lower density in (1) and the annulus away from zero. For completeness, exponential tilting by \(\exp(-vG(a_T)-v^2\|a_T\|_2^2/2)\) shifts the field mean by \(-v g_T\). Hence if \(D=-D\) is a measurable symmetric event in path space, joint symmetry of \(X,G(a_T)\) gives
\[
 \mathbb P(X\in D+v g_T)
 \ge \exp(-v^2\|a_T\|_2^2/2)\,\mathbb P(X\in D),
\]
by averaging the two exponential signs, whose average is a hyperbolic cosine at least one. This identity for continuous path events follows from the Gaussian tilt on finite-dimensional marginals and the countable determination of the continuous path law.

Take \(D=\{\sup|X|\le\epsilon_T\}\) and \(v=u+2\epsilon_T\), \(u\ge0\); the shifted event is strictly above \(u\). Equations (4) and the shift bound give negative log at most
\[
 C\bigl(T^d\epsilon_T^{-d/H}+(u+2\epsilon_T)^2 T^{d+\alpha}\bigr)
 \le C'(T^\kappa+u^2T^{d+\alpha}),
\]
because \(T^d\epsilon_T^{-d/H}=\epsilon_T^2T^{d+\alpha}=T^\kappa\). For \(u=-b\), if \(b\le\epsilon_T\) use monotonicity from zero; if \(b>\epsilon_T\) use (4) with \(e=b/2\) and no shift. This proves the remaining inequality in (2). In particular the lower argument needs only a lower spectral density on the low band and an upper envelope on the high tail.

## 4. Fractional Brownian unit increments: oscillatory high-frequency holes

Let \(Z_t=B_H(t+1)-B_H(t)\), with standard fractional Brownian motion and \(0<H<1/2\). Then (2) holds with \(d=1\) and \(\alpha=1-2H\), so in particular
\[
 -\log\mathbb P\{Z_t>0\ \forall t\in[0,T]\}\asymp T^{\,2/(1+2H)}.
 \tag{5}
\]
This is not a direct application of (1): the spectral density \(c_H|e^{i\xi}-1|^2|\xi|^{-1-2H}\) has recurring high-frequency zeros. The density formula follows from the spectral increment representation of fractional Brownian motion, or directly by plugging \(|t|^{2H}=c'_H\int(1-\cos(t\xi))|\xi|^{-1-2H}\,d\xi\) into the increment covariance. It obeys the lower assumptions of §3. For the upper bound, choose mesh \(\delta=1/m\) with \(m\) a positive integer so that \(\delta\) is within a factor two above \(\max\{T^{-\alpha/(1+2H)},(C_0 b)^{1/H}\}\) (for large \(T\) and sufficiently small \(b\) this maximum is below \(1/2\)). Put \(n=\lfloor T\rfloor\); all \(nm\) samples from \(i=0\) to \(nm-1\) lie in \([0,T]\). Their mean is
\[
 \frac1{nm}\sum_{i=0}^{nm-1}Z_{i/m}
 =\frac1{nm}\sum_{r=0}^{m-1}
             \bigl(B_H(n+r/m)-B_H(r/m)\bigr),
\]
by telescoping along each residue. Its variance is at most \(n^{2H-2}\), by the triangle inequality for the \(L^2\) norm and stationary increments. Thus the Gaussian tail at \(a\delta^H\) is at most \(e^{-c n/\delta}\), since \(\delta^{1+2H}\ge T^{-\alpha}\). For \(u\ge0\) the same mean also yields the bound \(e^{-c u^2 T^{2-2H}}\).

The joint density bound for these samples follows from the following elementary prediction fact. For a stationary Gaussian sequence with spectral density \(f\) against normalized Fourier measure on \([-\pi,\pi]\), with \(\log f\) integrable, every finite prediction variance against earlier times is at least \(\exp\int\log f\). For a monic polynomial \(P\) representing the prediction residual, Jensen's formula gives \(\int\log|P|\ge0\); applying the arithmetic–geometric mean inequality to \(\int |P|^2 f\) gives the bound. Taking the product of successive conditional variances bounds the covariance determinant below by \(\exp(N\int\log f)\) for \(N\) samples. Each mesh-\(\delta\) elementary fractional increment is scaled by \(\delta^H\) from unit fractional Gaussian noise, whose density
\[
 f_H(\theta)=c''_H |e^{i\theta}-1|^2
       \sum_{k\in\mathbb Z}|\theta+2\pi k|^{-1-2H}
\]
is positive and bounded away from zero off zero, and comparable to \(|\theta|^{1-2H}\) near zero, so its logarithm is integrable. This is the folding of the unit increment density above. Each \(Z_{i/m}\) is the sum of \(m\) successive elementary increments. Its sequence density is therefore \(\delta^{2H} f_H(\theta)|1+e^{i\theta}+\cdots+e^{i(m-1)\theta}|^2\); the polynomial factor has logarithmic mean zero by its unit-circle roots. The prediction bound gives a joint density at most \((C\delta^{-H})^{nm}\), uniformly in \(m,n\). On the event that the mean is at most \(a\delta^H\), survival above \(-b\) places the nonnegative shifted coordinates in the same small simplex as in §2, using all \(nm\) indices. This finishes the fractional-increment extension with all the barrier orders in (2).

## 5. Discrete exact leading coefficient

Let \(X_j\), \(j\in\mathbb Z\), instead be a centered stationary Gaussian sequence with finite spectral measure on \([-\pi,\pi]\), whose density is comparable to \(|\theta|^\alpha\) near zero, with no singular part there, and whose spectral measure dominates \(c\,d\theta\) outside that neighborhood for a constant \(c>0\). Then
\[
 -\log\mathbb P(X_1>0,\ldots,X_n>0)
   = \frac{\alpha}{2}n\log n+O(n).
 \tag{6}
\]
This strengthens the \(n\log n\) order of [FFN, Theorem 1.1 and Propositions 1, 3](https://arxiv.org/pdf/1709.00204#page=2) in this full-spectrum class. It includes ordinary discrete fractional Gaussian noise at \(0<H<1/2\), with coefficient \((1-2H)/2\), and is distinct from the continuum powers even in that example.

Let \(\Sigma_n\) be the covariance matrix. The same prediction argument as in §4 works with additional singular measure, since the norm is bounded below by its integral against the density alone. Thus \(\det\Sigma_n\ge e^{-Cn}\). For any coefficient vector \(a\), Bernstein's elementary bound \(\sup_\theta|\sum_{j=1}^n a_j e^{ij\theta}|^2\le n\sum |a_j|^2\) shows that a sufficiently short arc \(|\theta|<c_1/n\) holds at most half the full \(L^2\) Fourier mass. On its complement the density is at least \(c' n^{-\alpha}\). Hence \(\lambda_{\min}(\Sigma_n)\ge c'' n^{-\alpha}\). For the lower probability estimate, integrate the density over the positive box \([n^{-\alpha/2},2n^{-\alpha/2}]^n\); there \(x^\top\Sigma_n^{-1}x\le Cn\), and Hadamard bounds the determinant above by \(\operatorname{Var}(X_0)^n\). This is at least \(e^{-Cn}n^{-\alpha n/2}\).

For the upper estimate let \(b_j=\psi_0(j/(n+1))\), where \(\psi_0(s)=[s(1-s)]^m\) on \([0,1]\) and zero outside and \(m\) is an integer with \(m>1\), \(2m>1+\alpha\). Then \(\prod_{j=1}^n b_j=[n!/(n+1)^n]^{2m}\ge e^{-Cn}\). Also \(v=b^\top\Sigma_n b\le C n^{1-\alpha}\): the integration-by-parts Fourier bound \(|\widehat{\psi_0}(\xi)|\le C(1+|\xi|)^{-m}\) and the one-dimensional Poisson sum at mesh \(1/(n+1)\) give \(|\sum b_j e^{ij\theta}|\le C n(1+n|\theta|)^{-m}\) on the Fourier circle, as in §2. Integrate the square near zero against the local upper density, and bound the rest against the finite spectral mass. Cauchy–Schwarz in the covariance norm gives \(x^\top\Sigma_n^{-1}x\ge (b\cdot x)^2/v\). The density integral over the positive orthant is therefore at most
\[
 \frac{(2\pi)^{-n/2}(\det\Sigma_n)^{-1/2}}{\prod b_j}\,
 \frac{1}{(n-1)!}\int_0^\infty e^{-s^2/(2v)}s^{n-1}\,ds
 \ \le\ e^{Cn}n^{-\alpha n/2}.
\]
Here \(y_j=b_jx_j\) gives the simplex slices \(\sum y_j=s\); the radial integral is \(2^{n/2-1}v^{n/2}\Gamma(n/2)\), and \(\Gamma(n/2)/\Gamma(n)\le e^{Cn}n^{-n/2}\). This proves (6).
