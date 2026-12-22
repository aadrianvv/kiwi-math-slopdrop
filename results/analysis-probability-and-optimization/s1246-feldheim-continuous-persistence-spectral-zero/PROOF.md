# Exact continuous persistence coefficient for a full band-limited Gaussian spectrum with a zero

Research draft, 18 December 2026. Proposed proof, independently checked internally. Companion to the polynomial-tail regimes, but with a different scale and an exact leading coefficient.

Let \(X\) be a real centered stationary Gaussian field on \(\mathbb R^d\), with covariance \(\int e^{it\cdot\xi}\,\rho(d\xi)\). Suppose the finite symmetric spectral measure is supported on the box \(S=\prod_{i=1}^d[-A_i,A_i]\), all \(A_i>0\), and in a neighborhood of zero is absolutely continuous with density \(w(\xi)\asymp|\xi|^\alpha\) for some \(\alpha>0\). Elsewhere in the box allow arbitrary additional singular measure, but require the density \(w\) of the absolutely continuous part to have \(\int_S\log w(\xi)\,d\xi>-\infty\). In particular the full frequency box is filled a.e.; no statement here concerns band gaps. Use the continuous version of \(X\) (compact spectral support gives Gaussian increment moment bounds).

**Theorem.** For \(p_T=\mathbb P(X(t)>0\ \forall t\in[0,T]^d)\),
\[
 \lim_{T\to\infty}\frac{-\log p_T}{T^d\log T}
   =\frac{\alpha}{2}\prod_{i=1}^d\frac{A_i}{\pi}.
 \tag{1}
\]
The same limit holds for the nonstrict event. In dimension one the coefficient is \(\alpha A/(2\pi)\), with angular frequency band \([-A,A]\); the exact number is half the order of the spectral zero times the Nyquist sampling density.

This is a full-box band-limited case of the continuous lower-bound question visibly stated in [Feldheim–Feldheim–Nitzan's February 2017 slides, slide 43](https://u.cs.biu.ac.il/~feldhen/Papers/FFN%20slides.pdf#page=43). Their [published treatment, arXiv:1709.00204v2, Propositions 1, 3 and 5](https://arxiv.org/pdf/1709.00204#page=4) gives the \(T\log T\) order on \(\mathbb Z\) and the appropriate fixed-constant upper bound over \(\mathbb R\) in the vanishing case, but neither the continuous lower estimate nor the coefficient in this full-band case. Their compact-support discussion in §2.3 does not compute this constant (the example Proposition 6 instead concerns ordinary exponential order). The [continuous spectral gap theorem](https://arxiv.org/abs/1801.10392) treats no mass near zero and a different logarithmic scale. The [2025 dense-sampling result](https://doi.org/10.1002/cpa.22255) concerns ordinary persistence/ball exponents, not this joint vanishing-level / superlinear scale. This theorem does not claim a coefficient for general support shapes or for the polynomial high-tail regime.

## 1. Matching upper bound on the persistence probability

Sample the field at the tensor Nyquist spacing \(h_i=\pi/A_i\). Use points \((h_1 j_1,\ldots,h_d j_d)\) with \(1\le j_i\le n_i=\lfloor T/h_i\rfloor\); their number \(N=\prod_i n_i\) satisfies \(N=T^d\prod_i h_i^{-1}+O(T^{d-1})\). Under \(\theta_i=h_i\xi_i\) the sampled spectral density \(f\) relative to normalized Fourier measure on \([-\pi,\pi]^d\) has integrable logarithm, as its value is a fixed rescaling of \(w\) in this box. The singular part, including possible boundary folding, can only increase the variances in the lower bound below. Let \(\Sigma\) be the covariance matrix of these \(N\) samples.

**Prediction determinant.** Order the indices lexicographically. For each one the linear prediction residual against the earlier points is given by a multivariate polynomial \(P(e^{i\theta_1},\ldots,e^{i\theta_d})\) whose highest lexicographic monomial has coefficient one. Integrated over the normalized torus, \(\int\log |P|\ge0\). Indeed regard the polynomial as a one-variable polynomial in \(z_1\) whose leading coefficient is a polynomial in the other variables. The highest lex monomial in that coefficient still has coefficient one. Use Jensen's formula in \(z_1\) and repeat on the leading coefficient with its next variable. Nonzero leading coefficient polynomials vanish only on Haar-null sets of the torus, by the same induction and the finiteness of a nonzero univariate polynomial's zeros. The logarithmic integrations are legitimate: \(\log^+|P|\) is bounded above on the compact torus, and the successive Jensen lower bounds by integrable logarithms of leading coefficients bound \(\log^-\) in \(L^1\) inductively. Thus the prediction error variance is at least
\(\int |P|^2 f\ge \exp(\int\log f)>0\), by arithmetic–geometric means. Multiplying the successive prediction variances, or using Gram–Schmidt on the covariance matrix, gives \(\det\Sigma\ge e^{-CN}\). This proof does not need any regularity of \(w\) away from zero.

For a large integer \(m\), use the positive weights
\[
 b_j=\prod_{i=1}^d \psi_0(j_i/(n_i+1)),\qquad
 \psi_0(s)=
 \begin{cases}
 [s(1-s)]^m,&0\le s\le1,\\
 0,&\text{otherwise}.
 \end{cases}
\]
Their product over all grid indices is at least \(e^{-CN}\), using
\(\prod_{l=1}^n\psi_0(l/(n+1))=[n!/(n+1)^n]^{2m}\ge e^{-C_m n}\) independently in each coordinate. Their variance \(v=b^\top\Sigma b\) satisfies \(v\le C T^{d-\alpha}\). To see this, \(\widehat\psi_0(\zeta)=O((1+|\zeta|)^{-m})\) by \(m\) integrations by parts (the weak derivative of order \(m\) is integrable). On the full frequency box the product Fourier sum for the weights is at most
\[
 C N\prod_{i=1}^d (1+T|\xi_i|)^{-m}.
\]
This follows from the one-dimensional Poisson formula in each normalized coordinate \(\theta_i\), with aliases at \(2\pi\). Near zero, square this bound, integrate with \(w(\xi)\lesssim|\xi|^\alpha\), and rescale to get \(C N^2 T^{-d-\alpha}\) provided \(2m>1+\alpha\). Away from zero at least one coordinate stays separated from zero, so its squared contribution gives \(C N^2 T^{-2m}\) times the finite spectral mass. Choose \(2m>d+\alpha\). With \(N\asymp T^d\) this proves the stated bound on \(v\).

Cauchy–Schwarz gives \(x^\top\Sigma^{-1}x\ge (b\cdot x)^2/v\). Integrating the joint Gaussian density on the positive orthant and substituting \(y_j=b_jx_j\) therefore gives
\[
 p_T
 \le \frac{(2\pi)^{-N/2}(\det\Sigma)^{-1/2}}{\prod_j b_j}
       \frac{1}{(N-1)!}\int_0^\infty e^{-s^2/(2v)} s^{N-1}\,ds
 \le e^{CN}(v/N)^{N/2}
 \le e^{CN}T^{-\alpha N/2}.
\]
The slice integral uses \(s=\sum_j y_j\), and the last estimates use \(2^{N/2-1}v^{N/2}\Gamma(N/2)\) for the radial integral and Stirling's bounds. This proves the lower limit in (1), equally for the nonstrict event since the Nyquist vector is nondegenerate.

## 2. Lower bound by stable oversampling

Fix spacings \(0<\delta_i<h_i=\pi/A_i\). For each \(i\) choose a real even Schwartz function \(\varphi_i\) with Fourier transform equal to \(\delta_i\) on \([-A_i,A_i]\) and smoothly supported inside \((-\pi/\delta_i,\pi/\delta_i)\). For \(|\xi_i|\le A_i\), Poisson summation gives
\[
 \sum_{j\in\mathbb Z}\varphi_i(t_i-j\delta_i)e^{ij\delta_i\xi_i}=e^{it_i\xi_i}.
\]
Equivalently, periodize \(s\mapsto\varphi_i(s)e^{-is\xi_i}\) at period \(\delta_i\); the only nonzero coefficient is the zero coefficient \(1\). With \(j\delta=(j_1\delta_1,\ldots,j_d\delta_d)\) and \(\varphi(t)=\prod_i\varphi_i(t_i)\), this yields the path reconstruction
\[
 X(t)=\sum_{j\in\mathbb Z^d}\varphi(t-j\delta)\,X(j\delta).
 \tag{2}
\]
For fixed \(t\), first use the tensor identity on the support of the spectral measure; absolute summability of the deterministic coefficients gives the identity in \(L^2\) of the Gaussian law. To realize it simultaneously, all the samples have the same Gaussian variance and the union bound with Borel–Cantelli gives \(|X(j\delta)|\le (1+|j|)\) for all but finitely many \(j\) almost surely. The Schwartz kernels then give uniform absolute convergence on each compact; the identity holds on a countable dense set by the \(L^2\) identity and everywhere by continuity. No independence of the oversamples is used.

Let \(D_T=[0,T]^d\), use sup-norm distances, and fix \(q>\alpha/2\). For \(0<e\le1\), require
\[
 |X(j\delta)|\le c e\bigl(1+\operatorname{dist}(j\delta,D_T)\bigr)^q\qquad(j\in\mathbb Z^d).
 \tag{3}
\]
This implies \(\sup_{D_T}|X|\le e\). In fact for \(t\in D_T\), \(\operatorname{dist}(j\delta,D_T)\le |t-j\delta|_\infty\), and the sum of \(|\varphi(t-j\delta)|(1+|t-j\delta|_\infty)^q\) is uniformly bounded in \(t\), by Schwartz decay and a translate of the fixed grid. Choose \(c\) the reciprocal of that bound or smaller.

By Šidák's symmetric rectangle inequality, the probability of (3) is at least the product of the individual probabilities, first for finite sets and then by monotone limits. For the \(N_\delta(T)=T^d\prod_i\delta_i^{-1}+O_\delta(T^{d-1})\) samples inside \(D_T\), the negative log of the product is at most \(N_\delta(T)(\log(1/e)+C)\), by the positive Gaussian marginal density at zero. For the outside samples, put \(L=e^{-1/q}\). The number at distance in \([k,k+1)\) is at most \(C_\delta(T+k+1)^{d-1}\) for each integer \(k\ge0\): they are the difference of two expanding grid boxes, including the outside unit layer when \(k=0\). For \(k\le L\) each negative log is at most \(C[1+\log_+(L/(1+k))]\), by the elementary one-variable Gaussian lower bound near zero. For \(k>L\) it is at most \(C\exp(-c'((1+k)/L)^{2q})\) by the Gaussian tail. The sum of coarse layer costs is at most \(C(T+L)^{d-1}L\) (the log sum is \(O(L)\), for instance by a factorial bound). The tail layer costs similarly sum to \(C(T^{d-1}L+L^d)\), by scaling the one-dimensional shell integral. Thus
\[
 -\log\mathbb P\!\left(\sup_{D_T}|X|\le e\right)
 \le N_\delta(T)(\log(1/e)+C)+C_\delta(T^{d-1}L+L^d).
 \tag{4}
\]

Finally take \(e=T^{-\alpha/2}\), so \(L=o(T)\). Add a deterministic Cameron–Martin shift at least \(2e\) on the whole cube, with squared norm \(O(e^2 T^{d+\alpha})=O(T^d)\): explicitly choose a nonnegative even smooth \(\chi\) supported on a fixed annulus \(0<r_1<|\xi|<r_2<1/(3\sqrt d)\) with sufficiently large integral. The function \(g_T(t)=\int e^{it\cdot\xi}T^d\chi(T\xi)\,d\xi\) is at least one on the cube by the cosine bound. Its spectral Cameron–Martin representative \(T^d\chi(T\xi)/w(\xi)\) is supported in the low band for large \(T\) and has squared \(L^2(\rho)\) norm \(O(T^{d+\alpha})\). Take shift \(2e g_T\). For the symmetric centered sup-norm ball, Gaussian tilting and symmetry show that translation by this shift costs at most the factor \(\exp[-\|2e g_T\|_{\mathrm{CM}}^2/2]\) in probability: average the two signs of the Gaussian linear tilt over the symmetric ball and use \(\cosh\ge1\). The shifted ball is strictly above zero at every point of the cube. From (4),
\[
 \limsup_{T\to\infty}\frac{-\log p_T}{T^d\log T}
 \le \frac{\alpha}{2}\prod_i\delta_i^{-1}.
\]
Let each fixed \(\delta_i\) increase to \(h_i\). This matches §1 and proves (1) without requiring a bounded interpolation kernel at exact Nyquist spacing.
