# The two Wiener local-time LIL constants of Csörgő, Shi and Yor

Write \(L_t(x)\) for the occupation-density local time of standard real Brownian motion \(B\) from 0, and set \(H_p(t)=\int_{\mathbb R}L_t(x)^p\,dx\). For every fixed \(p>1\) define
\[
 a_p=\min\operatorname{spec}_{L^2(\mathbb R^2)}
       (-2\Delta+|x|^{p-1}),\qquad
 \alpha=\frac{2}{p+1},\qquad
 b_p=(1-\alpha)a_p^{1/(1-\alpha)}
                    \alpha^{\alpha/(1-\alpha)}.
 \tag{1}
\]
The Schrödinger realization is the usual confining Friedrichs form. Then
\[
 \log\mathbb P\{H_p(1)\le u\}
       \sim -b_p u^{-2/(p-1)}\quad(u\downarrow0),\qquad
 \liminf_{t\to\infty}\frac{(\log\log t)^{(p-1)/2}}{t^{(p+1)/2}}H_p(t)
       =b_p^{(p-1)/2}\quad\text{a.s.}
 \tag{2}
\]
For \(p=2\) this gives the lower constant in [Csörgő–Shi–Yor (1999), Remark 1.2, p. 1036](https://doi.org/10.2307/3318559) (also see the [author-uploaded full text](https://www.researchgate.net/publication/38322457_Some_Asymptotic_Properties_of_the_Local_Time_of_the_Uniform_Empirical_Process)). In their normalization the two constants are
\[
 \limsup_{t\to\infty}\frac{H_2(t)}{\sqrt{2t^3\log\log t}}
       =\frac1{\sqrt3},\qquad
 \liminf_{t\to\infty}\frac{\sqrt{\log\log t}}{t^{3/2}}H_2(t)
       =2(a_2/3)^{3/2}\quad\text{a.s.}
 \tag{3}
\]
The upper constant in (3) is a direct consequence of the **known** Mansmann upper-tail rate, as restated in [Chen's 2008 survey, §4, p. 16](https://web.math.utk.edu/~xchen3/ChenXia.pdf#page=16); no fresh upper-tail theorem is claimed. The \(p=2\) partition-function free energy below is also known, from [van der Hofstad–den Hollander–König (1997)](https://pure.tue.nl/ws/portalfiles/portal/2346398/Metis187798.pdf) ([their 2003 Theorem 1.1(ii)](https://arxiv.org/pdf/math/0203214#page=2) restates it and gives \(a_2\approx2.19\)). [Chen–Song (2025), equation (1.3), p. 3](https://web.math.utk.edu/~xchen3/small-ball.pdf#page=3) already note the corresponding quadratic small-deviation rate with an unspecified constant, citing the 2003 free energy. The exact lower LIL is the passage from that spectral constant to the old Wiener question; for general real \(p>1\) we provide the free-energy argument as well. In particular \(a_3=2\sqrt2\) is the two-dimensional oscillator ground energy, so the lower LIL constant for \(\int L_t^3\) is exactly \(2\). This is Wiener motion, not their empirical process (whose cubic lower constant was already \(9/2\)). Targeted searches did not locate the exact Wiener lower LIL or the general-real-power spectral identification stated together here.

## 1. The partition-function exponent from the two Ray–Knight sides

Let \(Z_p(t)=\mathbb E e^{-H_p(t)}\). Additivity of the local-time profile on successive time intervals, the inequality \((s+r)^p\ge s^p+r^p\) for nonnegative \(s,r\), and the independence of the translated fresh Brownian segment give \(Z_p(t+s)\le Z_p(t)Z_p(s)\). Thus \(-t^{-1}\log Z_p(t)\) has a limit in \((0,\infty]\): use superadditivity at integers and the monotonicity of \(Z_p(t)\) to interpolate real times. It is positive because \(Z_p(1)<1\). Its value is the convergence abscissa in \(a\) of
\[
 I_p(a)=\int_0^\infty e^{at} Z_p(t)\,dt .
 \tag{4}
\]

Let \(\tau_y(v)=\inf\{t\ge0:L_t(y)>v\}\). Use \(dt=\int_{\mathbb R}d_t L_t(y)\,dy\) pathwise and the Stieltjes change of variable to \(\tau_y(v)\); both statements follow respectively by comparing the measure of all rational time intervals and by inversion of the continuous nondecreasing local time. The null choices at inverse jumps do not affect \(dv\). Positivity and Tonelli allow this even when (4) is infinite. At \(\tau_y(v)\), \(t=\int L_t(x)dx\), so the integrand is the exponential of \(\int(a L_t(x)-L_t(x)^p)dx\). For \(y\ge0\), the two spatial sides starting at \(L_t(y)=v\) are independent by the generalized Ray–Knight theorem, in the exact normalization of [vdH–dH–K (1997), §1.1, p. 577](https://pure.tue.nl/ws/portalfiles/portal/2346398/Metis187798.pdf#page=6): to the right there is a squared Bessel process of dimension zero; to the left there is dimension two up to spatial length \(y\), then dimension zero from the reached value. Negative \(y\) gives the same contribution by reflection. Define the dimension-zero side weight, with absorption at zero,
\[
 w_a(v)=\mathbb E^{(0)}_v\exp\!\left(\int_0^{T_0}(a X_s-X_s^p)\,ds\right).
\]
The dimension-two Feynman–Kac semigroup is \(e^{yK_a}\), where
\[
 K_a f(z)=2(z f'(z))'+(az-z^p)f(z).
\]
The conditional independence and spatial Markov property give the integrated Ray–Knight formula
\[
 I_p(a)=2\int_0^\infty\langle w_a,e^{yK_a}w_a\rangle_{L^2(dz)}\,dy,
 \tag{5}
\]
initially as a nonnegative integral. This is the integrated form of the three-factor endpoint decomposition used for the square in [vdH–dH–K Lemma 2, p. 582](https://pure.tue.nl/ws/portalfiles/portal/2346398/Metis187798.pdf#page=11). No three-factor density asymptotics are required here.

## 2. Exact spectral switch, including the boundary factors

Let \(d_p\) be the lowest Dirichlet energy of \(-2d^2/dz^2+z^{p-1}\) on \((0,\infty)\). Both \(a_p,d_p\) are finite positive and attained, by compactness of the confining forms. Rotation invariance and positivity/simplicity of the full-plane ground state make it radial. Its variational formula is
\[
 a_p=\inf_f
 \frac{\int_0^\infty[2z|f'(z)|^2+z^pf(z)^2]\,dz}
 {\int_0^\infty z f(z)^2\,dz}.
 \tag{6}
\]
In fact \(a_p<d_p\). If \(g\) is the positive Dirichlet ground state defining \(d_p\), test (6) with \(f=g/\sqrt z\), first using smooth compactly supported approximations of \(g\) away from 0. For each approximation, integration by parts gives
\[
 2\int z|(g/\sqrt z)'|^2
   =2\int |g'|^2-\tfrac12\int g^2/z^2 .
\]
The Dirichlet form convergence and the half-line Hardy inequality justify taking limits, and the strictly positive last integral yields a strict gap.

For every \(a<d_p\), \(0<w_a\in L^2(dz)\). Indeed under its clock \(\int_0^s X_v\,dv\), the dimension-zero process until extinction is a Brownian motion \(Y\) of generator \(2d^2/dz^2\), from \(v\) to its first hit on 0 (this follows by applying quadratic-variation time change to \(dX=2\sqrt X\,dW\)). Its weight becomes \(\exp(-\int_0^{T_0(Y)}[Y_u^{p-1}-a]du)\). Define \(J_a=-2d^2/dz^2+z^{p-1}-a\) with Dirichlet form; \(J_a\ge(d_p-a)I>0\). Take a smooth compactly supported cutoff \(\chi\) equal to 1 near 0 and take
\[
 w=\chi-J_a^{-1}((-2d^2/dz^2+z^{p-1}-a)\chi).
\]
This is in \(L^2\), has finite form energy and trace 1, and has zero interior differential expression. Testing against its negative part, which has trace zero, shows \(w\ge0\) by strict positivity of \(J_a\). On any bounded interval its interior ODE is classical, with derivative extending to 0 (potential continuous and trace finite). Itô/Feynman–Kac on \([0,R]\) stopped also at finite time, keeping just the first hit of 0, gives \(w(v)\ge w_a(v)\) after increasing \(R\) and the time. The finite hitting payoff is always strictly positive, so this bounds precisely the required positive side weight in \(L^2\).

On \(L^2(dz)\), \(-K_a\) is the self-adjoint operator of the form \(\int[2z|f'|^2+(z^p-az)|f|^2]dz\). Under \(z=r^2\) this is the radial realization of \(-\Delta/2+r^{2p}-ar^2\) in \(\mathbb R^2\), since its radial speed measure \(r\,dr\) is a constant multiple of \(dz\). Thus it has compact resolvent and a strictly positive ground state, also following from its strictly positive Feynman–Kac kernel. The radial smooth compactly supported core in the \(r\) variable is admissible in (6) after setting \(z=r^2\) (the resulting function of \(z\) is smooth up to 0); then form continuity extends its inequality to the full \(K_a\) form domain. Conversely smooth compactly supported radial tests for (6) are admissible in the \(K_a\) form, in the \(z\) variable. Consequently the top eigenvalue of \(K_a\) is strictly negative if \(a<a_p\), by applying (6) to its bottom-form ground vector, and strictly positive if \(a>a_p\), by testing (6) within the infimum. For \(a<a_p\), (5) is finite by exponential operator-norm decay and \(w_a\in L^2\). For \(a_p<a<d_p\), its integrand is at least \(e^{y\lambda_{\max}}|\langle w_a,h\rangle|^2\) by the spectral expansion, where \(h>0\) is the normalized top eigenvector. This coefficient is strictly positive. The integral is therefore infinite. Since \(a_p<d_p\), (4) identifies
\[
 -\lim_{t\to\infty}t^{-1}\log Z_p(t)=a_p .
 \tag{7}
\]

## 3. Tail and LIL extraction

Brownian scaling gives \(H_p(t)\stackrel d=t^\gamma H_p(1)\) with \(\gamma=(p+1)/2\). By (7), for \(Y=H_p(1)\),
\(\log\mathbb E e^{-\lambda Y}=-a_p\lambda^\alpha+o(\lambda^\alpha)\). For clarity, exponential Tauberian extraction here is elementary. Markov's inequality for \(e^{-\lambda Y}\), optimized at \(\lambda=(a_p\alpha/u)^{1/(1-\alpha)}\), gives the upper bound with the constant \(b_p\) in (1). Under the tilted law proportional to \(e^{-\lambda Y}\), the log moment generating function of \(\lambda^{1-\alpha}Y\), at argument \(\delta\lambda^\alpha\) and divided by \(\lambda^\alpha\), tends to \(a_p[1-(1-\delta)^\alpha]\) for \(|\delta|<1\). Its derivative at 0 is \(a_p\alpha\). Chernoff in both signs therefore gives concentration of this scaled variable within every fixed neighborhood of \(a_p\alpha\). With \(\lambda=((a_p\alpha+\varepsilon)/u)^{1/(1-\alpha)}\), restrict to that \(\varepsilon\)-neighborhood when undoing the tilt, and let \(\varepsilon\downarrow0\). This supplies the matching lower bound, proving the first part of (2).

Put \(q=(p-1)/2\), \(c_p=b_p^q\). For \(c<c_p\), the probability that \(H_p(t)\le c\,t^\gamma/(\log\log t)^q\) at \(t_j=r^j\) (\(r>1\)) is \(j^{-b_p c^{-1/q}+o(1)}\), summable. As \(H_p(t)\) is nondecreasing, interpolation on this grid loses at most the factor \(r^\gamma\). Let \(r\downarrow1\), \(c\uparrow c_p\) along countable choices. For \(c>c_p\), choose \(c'\in(c_p,c)\) and \(\zeta>1\) with \(\zeta b_p(c')^{-1/q}<1\); \(t_j=\exp(j^\zeta)\) has \((t_j-t_{j-1})/t_j\to1\). The translation-invariant \(H_p\)'s of the fresh Brownian increments on these intervals are independent. Each is \(\le c't_j^\gamma/(\log\log t_j)^q\) with probability \(j^{-\zeta b_p(c')^{-1/q}+o(1)}\), so this occurs infinitely often. The old profile is negligible compared with the target in \(L^p\): \(H_p(t_{j-1})\le j^2 t_{j-1}^\gamma\) eventually almost surely by Markov and \(\mathbb E H_p(1)<\infty\). For that finiteness, the time-space occupation identity gives \(H_p(1)=p\int_0^1 L_s(B_s)^{p-1}ds\), and time reversal at \(s\) gives \(L_s(B_s)\stackrel d=L_s(0)\), half-normal with scale \(\sqrt{s}\). Minkowski's inequality for the old and new nonnegative profiles completes the upper bound on the liminf, giving (2).

Finally the known square upper-tail rate is \(\log\mathbb P(H_2(1)>u)\sim-3u^2/2\). The same two grid arguments, now with thresholds \(c\,t^{3/2}\sqrt{\log\log t}\), give a limsup of \(\sqrt{2/3}\) in this normalization: for \(c>\sqrt{2/3}\) the geometric probabilities are summable and monotonicity interpolates; for \(c<\sqrt{2/3}\) choose \(1<\zeta<(3c^2/2)^{-1}\) for the independent fresh blocks, and \(H_2\) is at least each block contribution. The factor \(\sqrt2\) in the posed normalization gives \(1/\sqrt3\). For the cubic lower example, completion of the square in the 2D harmonic oscillator gives \(a_3=2\sqrt2\), with a Gaussian attaining equality; \(\alpha=1/2\) then gives \(b_3=a_3^2/4=2\).
