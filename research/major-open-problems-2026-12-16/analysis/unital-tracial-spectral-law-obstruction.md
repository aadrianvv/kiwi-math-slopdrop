# Local spectral rigidity under a unital embedding into commutative \(L_p\)

Research companion, 17 December 2026. Independent proof audit passed; final priority checking remains separate. Same package as the finite-matrix scalar isometry theorem and its Chebyshev sharpness. No complete-isometry assumption is used.

Let \(M\) be a von Neumann algebra with a faithful normal tracial probability state \(\tau\). Let \(V\subseteq M_{\rm sa}\) be any real linear space of **bounded** self-adjoint elements containing \(1\), and assume a real-linear isometry from \(V\), with \(\|D\|_p^p=\tau|D|^p\), to commutative \(L_p\). For \(p<1\) this means its usual quasi-norm. Write \(\rho_C(S)=\tau(1_S(C))\) for the tracial spectral law.

**Theorem.**
1. If \(p>0\) is not an even integer, every \(C\in V\) with \(\rho_C\) singular with respect to Lebesgue measure commutes with every member of \(V\). More quantitatively, for \(C,B\in V\), let \(D_C=\sup\sigma(C)-\inf\sigma(C)\). If \(D_C\|B\|_\infty>0\), then
\[
  \rho_C^{\mathrm{ac}}(\mathbb R)\ \ge\
  \frac{\|[C,B]\|_{2,\tau}^2}{D_C^2\|B\|_\infty^2}.                 \tag{1}
\]
2. At \(p=2k\), every \(C\in V\) with at most \(k\) spectral points commutes with every \(B\in V\), even if the other elements have arbitrary spectra.

Purely atomic \(C\) is a special case of the first assertion. In particular a singular-spectral spanning family suffices for the noneven commutativity conclusion. The ordinary finite-matrix noneven theorem follows without using property L. The even theorem is local in \(C\); the split Pauli-block Chebyshev examples already sharp at order \(k+1\) also make the point-count threshold sharp.

## 1. Scalar laws and the ambient polynomial comparison

The argument only uses \(\operatorname{span}_{\mathbb R}\{1,C,B\}\). A complex commutative target may be made real-valued by adding an independent circle phase, taking its real part and dividing by the \(p\)-norm of cosine. Write \(g_D\) for the real images of elements, use \(d\nu=|g_1|^p\,d\mu\) on \(\{g_1\ne0\}\), and put \(Y_D=g_D/g_1\). This is one probability space and the ratios are linear, with finite \(p\)-moments. For any \(D\) the isometry of \(t1+D\) reads
\[
  \mathbb E_\nu |t+Y_D|^p+c_D=\int |t+u|^p\,d\rho_D(u),
  \qquad c_D=\int_{\{g_1=0\}} |g_D|^p\,d\mu.                     \tag{2}
\]
At noneven \(p\), equality of these translated powers modulo a constant forces \(\operatorname{Law}(Y_D)=\rho_D\): off zero the distributional Fourier transform of \(|t|^p\) is \(2\Gamma(p+1)\cos((p+1)\pi/2)|\xi|^{-1-p}\), nonvanishing there. Pair with a smooth compactly supported frequency test away from zero and use Fubini, justified by the finite absolute \(p\)-moments and its Schwartz inverse transform. The Fourier transform of the difference of the two laws vanishes off zero, hence everywhere by continuity. The multiplier follows by first damping with \(e^{-\varepsilon |t|}\). In particular \(|Y_D|\le\|D\|_\infty\) almost surely for each \(D\), including \(D=C,B\).

At \(p=2k\), comparison in (2), or expansion in the original functions, gives homogeneous moments \(\int g_1^{2k-j}g_D^j=\tau(D^j)\) for \(0\le j\le 2k\). If \(C\) has distinct spectral values \(\lambda_1,\ldots,\lambda_s\) with \(s\le k\), the nonnegative test \(g_1^{2k-2s}\prod_{i=1}^s(g_C-\lambda_i g_1)^2\) has integral zero by these moments, so \(Y_C\) is supported on those points. Here the prefactor is literally \(1\) when \(k=s\). The first \(s\) moments (\(0\le j<s\), all below \(2k\)) determine the weights by Vandermonde, giving \(\operatorname{Law}(Y_C)=\rho_C\) and consequently \(c_C=0\) by (2). Thus \(g_C=0\) almost everywhere on \(\{g_1=0\}\). For every real polynomial \(\varphi\) of degree at most \(2k\), with coefficient \(a_{2k}\) in degree \(2k\), the same moment comparison gives
\[
  \tau\varphi(C+zB)=\mathbb E_\nu\varphi(Y_C+zY_B)+a_{2k}\,z^{2k}c_B.
                                                                    \tag{3}
\]
Indeed all coefficients below the top ignore the zero set of \(g_1\), and on that zero set \(g_{C+zB}=z g_B\). For \(k\ge2\) its contribution in (3) has zero second derivative at \(z=0\).

## 2. Positive interval kernel for the trace second derivative

On \(L_2(M,\tau)\) the bounded self-adjoint operators of left and right multiplication by \(C\) commute. Let \(\kappa\) be their joint spectral measure in the vector \(B\); thus it is a finite **positive** measure on \(\sigma(C)^2\), with
\[
  \kappa(S\times T)=\|1_S(C)B1_T(C)\|_{2,\tau}^2,\qquad
  \|[C,B]\|_{2,\tau}^2=\int |s-t|^2\,d\kappa(s,t).
\]
For a real polynomial \(\varphi\), ordinary expansion using cyclicity gives
\[
  \left.\frac{d^2}{dz^2}\tau\varphi(C+zB)\right|_{z=0}
     =\int \varphi'^{[1]}(s,t)\,d\kappa(s,t).                        \tag{4}
\]
For \(\varphi(u)=u^n\) the left side is \(n\sum_{j=0}^{n-2}\tau(C^jBC^{n-2-j}B)\), exactly the integral of the corresponding divided difference; degrees 0 and 1 are zero. The divided difference at all pairs, including the diagonal, satisfies
\[
   \varphi'^{[1]}(s,t)=\int_0^1\varphi''\big((1-a)s+at\big)\,da .
\]
Thus (4) integrates \(\varphi''\) against the positive measure \(\sigma=\int {\rm Unif}[s,t]\,d\kappa(s,t)\), with a point mass for \(s=t\). The off-diagonal part of this mixture is absolutely continuous, of total mass \(\kappa(\{s\ne t\})\).

At a noneven exponent all exact scalar laws from (2) give \(\tau\varphi(C+zB)=\mathbb E_\nu\varphi(Y_C+zY_B)\). Differentiate for polynomials and compare with (4):
\[
 \sigma = \mathbb E_\nu\!\big[Y_B^2\,\delta_{Y_C}\big]
       \ \le\ \|B\|_\infty^2\,\rho_C .                              \tag{5}
\]
This is measure equality because the measures are compactly supported and the tests \(\varphi''\) range over all polynomials. There is no need to differentiate a nonpolynomial test. If \(\rho_C\) is singular, (5) kills the off-diagonal contribution, and faithfulness with the commutator identity proves commutation. More generally the mass bound from (5), combined with \(|s-t|\le D_C\), gives (1).

At \(p=2k\), if \(s=1\) then \(C\) is scalar. Otherwise order \(\lambda_1<\cdots<\lambda_s\), and choose \(\varphi\) with second derivative
\[
  - (u-\lambda_1)(u-\lambda_s)
       \prod_{i=2}^{s-1}(u-\lambda_i)^2 .
\]
It has degree \(2s-2\), so \(\deg\varphi=2s\le 2k\). This second derivative vanishes at every spectral value, but is positive between the endpoints except for the finitely many spectral points. By (3) the second derivative in (4) is zero, since \(Y_C\) lies on those points and \(2k\ge4\). On the right side, the integral of this test along each nontrivial interval with spectral endpoints is strictly positive and the diagonal values are zero. Positivity again forces \(\kappa(\{s\ne t\})=0\).

## 3. Extra scope checks and prior

If \(\rho_C\) has no absolutely continuous mass on an open interval, each interior spectral cut projection \(1_{(-\infty,c)}(C)\) for non-atom \(c\) in that interval commutes with \(V\). Otherwise there is \(B\in V\) and some \(\delta>0\) with \(\kappa((-\infty,c-\delta]\times[c+\delta,\infty))>0\) (use the non-atom condition and symmetry of \(\kappa\)). The interval uniform mixture then dominates a positive Lebesgue density on \((c-\delta,c+\delta)\), contradicting (5). In particular, if \(W^*(V)\) is a factor, every nonscalar \(C\) has full interval spectrum and its law dominates positive Lebesgue density in some neighborhood of each non-atom interior point. For such a point a proper spectral cut is not central and hence fails to commute with some \(B\in V\), giving the same argument. These statements use the noneven embedding assumption, not its converse.

Unital alone does not force commuting in a diffuse algebra, even at *all* exponents simultaneously. In \(L_\infty(\mathbb T)\overline\otimes M_2(\mathbb C)\) take Pauli pairs \(A(\theta)=|\cos\theta|\,\sigma_z\), \(B(\theta)=|\cos\theta|\,\sigma_x\) with Haar times normalized matrix trace. The law of \(xA+yB\) equals that of \(x\cos\theta+y\sin\theta\), as both are the arcsine law scaled by \(\sqrt{x^2+y^2}\). Thus the span of \(1,A,B\) embeds by these circle functions and fails to commute almost everywhere. Factor examples are also possible: two standard free semicirculars generate the free group factor and their linear-combination laws are the projections of uniform measure on a disk of radius 2.

Schwonnek–Werner, [*The Wigner distribution of n arbitrary observables*, Proposition 2](https://arxiv.org/html/1802.08342#S3.SS2) (JMP 2020), proved the finite-dimensional exact-marginal positivity criterion for any full-rank density state. That criterion is earlier than the normalized-trace finite-matrix implication here. Formula (4) is the polynomial trace case of the classical Daletskii–Krein divided-difference calculus; see [Peller, survey §2.3](https://arxiv.org/abs/1509.02803) and [Dykema–Skripka, *Higher order spectral shift*](https://doi.org/10.1016/j.jfa.2009.02.019) for more general derivative and semifinite spectral-shift methods. Formula (4) is proved here directly, without those stronger analytical hypotheses. Heinävaara's [tracial joint spectral measure](https://arxiv.org/abs/2310.03227) uses a regularized scalar functional on a two-dimensional span, not the exact directional marginal identities with the identity present. Targeted searches did not locate the local finite-spectrum even criterion or the noneven absolute-continuity obstruction (5) as stated; priority remains provisional.
