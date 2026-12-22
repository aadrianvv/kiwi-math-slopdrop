# Sharp persistence for the Slepian process and nonnegative Brownian moving averages

Research draft, 18 December 2026. Proposed proof, independently checked internally; not externally refereed. The known existence of Shepp's logarithmic exponent is not a novelty claim.

## 1. Statement and precise literature scope

Let \(f\) be a nonzero real nonnegative bounded-variation function on \([0,1]\), understood up to a.e. equality, such that
\[
 \int_0^\epsilon f(u)\,du>0,\qquad
 \int_{1-\epsilon}^1 f(u)\,du>0
 \quad (0<\epsilon<1).
\]
Set \(Y_t=\int_0^1 f(u)\,dB_{t+u}\) for standard Brownian motion \(B\), and use its continuous version. Write \(F_T(h)=\mathbb P(\max_{0\le t\le T}Y_t<h)\).

**Theorem.** There are \(r(h)\in(0,1)\), \(c(h)>0\), and \(\eta(h)>0\) such that, for arbitrary real \(T\to\infty\),
\[
 F_T(h)=c(h)r(h)^T\bigl(1+O_h(e^{-\eta(h)T})\bigr).
 \tag{1}
\]
The normalized prefactor really converges; it has no periodic dependence on the fractional part of \(T\). Formula (5) below gives \(c(h)\) and a compact, explicitly specified integral operator gives \(r(h)\). In particular \(F_{n+1}(h)/F_n(h)=r(h)+O_h(e^{-\eta(h)n})\). Both \(c\) and \(r\) are real analytic on all of \(\mathbb R\). The positive logarithmic exponent \(\Lambda(h)=-\log r(h)\) is strictly convex, with \(\Lambda'(h)<0\) everywhere, tending to \(+\infty\) at the left endpoint and to \(0\) at the right endpoint. The killed Brownian-window process also has a unique quasi-stationary law, approached exponentially in total variation when conditioned on survival from each fixed initial probability law on its safe state space.

The choice \(f=1\) is the standard Slepian process, which has the same law as the sign-reversed convention in [Shepp 1971, (1.2)](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/First-passage-time_.pdf#page=2). Shepp's (3.7), [printed p.951](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/First-passage-time_.pdf#page=7), asks about the logarithmic asymptotic and its bounds. [Li–Shao 2004, §3, (3.5)](https://projecteuclid.org/journals/annals-of-probability/volume-32/issue-1A/Lower-tail-probabilities-for-Gaussian-processes/10.1214/aop/1078415834.pdf#page=9) proved existence and two-sided bounds for that limit. [Noonan–Zhigljavsky 2019](https://arxiv.org/pdf/1812.11101), (1.5) and §2.1, use the constant-times-exponential form as the setting for approximation. Here (1) gives the genuine equivalent with exact spectral amplitude and spectral-gap error, not a new proof of a previously open existence question alone. The nearest published operator approach, [Aurzada–Bothe–Druet–Kettner–Profeta, Studia Math. 283 (2025), §3](https://www.impan.pl/shop/en/publication/transaction/download/product/115926#page=7), proposes reducing the continuous Slepian process to a scalar Gaussian MA(1) before applying a discrete operator theorem. Section 4 below shows precisely why its all-barrier reduction cannot be exact. The present operator preserves the full window and makes no such reduction. No closed-form numerical value of the Slepian exponent is claimed.

## 2. A positive compact operator on Brownian windows

Let \(E=C_0([0,1];\mathbb R)\), with the supremum norm and standard Wiener probability \(W\). The deterministic continuous linear functional
\[
 L(w)=f(1-)w(1)-\int_{(0,1)}w\,df
\]
agrees with the Wiener integral on Brownian paths, by deterministic integration by parts (the traces of a BV representative can be used at the endpoints). In particular \(L(u\mapsto a u)=a m_f\), where \(m_f=\int_0^1 f>0\). Write \(X_t(u)=B_{t+u}-B_t\). The process \(L(X_t)\) is continuous, agrees with each prescribed Wiener integral at fixed time, and supplies the claimed version. The moving window \(X_t\) is Markov: from \(w\in E\), concatenate this path with an independent Brownian future starting at \(w(1)\), then look at the shifted segment and subtract its first value. Its unrestricted invariant law is \(W\), by independent Brownian increments.

Put \(D_h=\{w:L(w)<h\}\). For each \(t\ge0\), let \(Q_t^h\) be the sub-Markov operator with the same window evolution stopped upon first leaving \(D_h\); survival up to and including \(t\) means strict inequality throughout \([0,t]\). These are contractions on \(L^2(D_h,W)\): Jensen bounds the square of the killed expectation by the unrestricted expectation of the squared zero extension, and integration uses invariance. They are a strongly continuous semigroup under this restriction. Indeed deterministic initial \(w\in D_h\) and each continuous appended path have shifted windows converging to \(w\) as \(t\downarrow0\), so no immediate exit. Apply bounded convergence first on bounded continuous tests restricted to \(D_h\), then use their \(L^2\)-density and the contraction. We have
\[
 F_T(h)=\int_{D_h}Q_T^h\mathbf 1\,dW.
 \tag{2}
\]

For \(w,v\in E\), let \(z=w\star v\) be the stitched path on \([0,2]\): \(z(s)=w(s)\) on \([0,1]\), and \(z(1+s)=w(1)+v(s)\) on \([0,1]\). Write \(z_s(u)=z(s+u)-z(s)\), \(0\le s,u\le1\). At time one the new path is an independent \(v\) with law \(W\) before killing. Thus \(K_h=Q_1^h\) is the Hilbert–Schmidt integral operator with kernel
\[
 k_h(w,v)=\mathbf 1\!\left\{\max_{0\le s\le1}L((w\star v)_s)<h\right\},\qquad w,v\in D_h.
 \tag{3}
\]

**Strict two-step positivity.** For arbitrary \(w,v\in D_h\) put \(c_A(u)=-Au\), with \(A>0\). Relative to the zero middle path, in the stitching \(w\star c_A\) the change in \(L\) at shift \(s\) is exactly \(-A\int_{1-s}^1 f\): the added window function is absolutely continuous with derivative \(-A\) on \(u>1-s\) and zero before. The base value is below \(h\) at \(s=0\) and hence on a small initial interval by continuity. For \(s\) bounded away from zero, the added change is bounded above by a negative constant times \(A\), by the right endpoint hypothesis. As the base function is bounded, taking \(A\) large enforces strict inequality everywhere. For \(c_A\star v\) the corresponding change is \(-A\int_0^{1-s}f\); the added derivative is \(-A\) before \(u=1-s\) and zero after. The base is below \(h\) near \(s=1\), and the left endpoint hypothesis gives the remaining uniform decrease. Increasing \(A\) also ensures \(c_A\in D_h\). By continuity in the stitching and the uniform norm, both strict conditions persist in an open neighborhood of \(c_A\), because the maxima are strictly below \(h\) on the compact shift interval. Wiener measure has full support in \(E\); hence \(\int k_h(w,c)k_h(c,v)\,dW(c)>0\) for every such pair.

Also \(r(K_h)>0\) directly: take a linear path \(w_0(u)=-A u\) with \(-A m_f<h\). Two identical copies have all shifted values exactly \(-A m_f\). Some open neighborhood \(U\subset D_h\) then has \(k_h=1\) on \(U\times U\). Thus \(K_h^n\mathbf 1_U\ge W(U)^n\mathbf 1_U\) and \(r(K_h)\ge W(U)>0\).

Jentzsch's theorem for compact positive integral operators with strictly positive kernel applies to \(K_h^2\) on this finite measured space: its radius \(r^2>0\) is algebraically simple and strictly dominates the moduli of the other spectral values, and its right and left eigenfunctions are strictly positive a.e. Since \(K_h\) commutes with its square and is positive, it acts by \(r\), not \(-r\), on that positive eigenline. Spectral mapping and simplicity for the square then give a simple, strictly dominant eigenvalue \(r=r(K_h)\) for \(K_h\) itself. Write its right and left eigenfunctions as \(u,v>0\), respectively, with \(\int u v\,dW=1\). Thus \(P g=u\int v g\,dW\) is the rank-one spectral projection, and for some \(q<r\)
\[
 K_h^n = r^n P + O_{\mathrm{op}}(q^n).
 \tag{4}
\]
For example take \(q\) strictly between the spectral radius of the complementary block and \(r\), and use the spectral-radius formula on that block. Since \(Y_j\), \(j=0,\ldots,n\), are independent \(N(0,\|f\|_2^2)\), we have \(F_n(h)\le \Phi(h/\|f\|_2)^{n+1}\). Combining with (2) and (4), whose leading coefficient is positive, proves \(r\le\Phi(h/\|f\|_2)<1\).

The commuting \(Q_s^h\) preserve the right eigenline, so \(Q_s^h u=a_s u\) with \(a_s\ge0\), \(a_0=1\), \(a_1=r\), and \(a_{s+t}=a_sa_t\). Strong continuity and \(a_sa_{1-s}=r>0\) for \(0\le s\le1\) imply \(a_s=r^s\) for all \(s\ge0\). Also \(P\) commutes with \(Q_s^h\), by its spectral contour or (4), so \(Q_s^hP=P Q_s^h=r^sP\). For \(T=n+s,\ 0\le s<1\), use \(Q_s^h K_h^n\) and the contraction bound in (4). This proves (1) and
\[
 c(h)=\left(\int_{D_h} u\,dW\right)\!\left(\int_{D_h} v\,dW\right).
 \tag{5}
\]
In particular the asymptotic starts from the actual unrestricted stationary window, not the safe normalized stationary law (which would divide \(c(h)\) by \(W(D_h)\)).

For the conditional assertion, starting from any probability \(\mu\) on \(D_h\), its killed law at time one has density \(g(v)=\int k_h(w,v)\,\mu(dw)\le1\) against \(W\), which is not identically zero by the strict positivity of the two-step kernel. Apply the adjoint of (4) and the bounded fractional-time operator to this density. Its principal coefficient \(\int gu\,dW\) is positive. The relative error after dividing by survival is exponentially small in \(L^1(W)\), since the \(L^2\) error is so and the measure is finite. The limit is \(v\,dW/\int v\,dW\). This law is quasi-stationary by \(P Q_s^h=r^sP\), and the convergence from every initial law proves uniqueness.

## 3. Analyticity, strict convexity and monotonicity

Write \(a=h/m_f\) and \(w=b+a\,\mathrm{id}\), \(\mathrm{id}(u)=u\); then \(D_h=D_0+a\,\mathrm{id}\) and the stitched shift adds the same constant \(h\) to every \(L\) value. In these coordinates \(W(dw)=\rho_a(b)\,W(db)\), where \(\rho_a(b)=\exp(-a b(1)-a^2/2)\) by the constant-drift Cameron–Martin identity. Conjugating using \(g(w)\mapsto \sqrt{\rho_a(b)}\,g(b+a\,\mathrm{id})\), a real-parameter unitary from \(L^2(D_h,W)\) to \(L^2(D_0,W)\), gives the operator \(A_a\) with fixed-domain kernel
\[
 k_0(b,c)\exp\!\left(-\frac{a}{2}\,[b(1)+c(1)]-\frac{a^2}{2}\right).
 \tag{6}
\]
This expression extends to an entire Hilbert–Schmidt-valued function of complex \(a\): over a complex compact set the kernel and each derivative are bounded by a polynomial in the endpoints times an exponential in their absolute values, square-integrable under the Gaussian product measure. Difference quotients converge in \(L^2\) by this bound. At each real \(a\), the strict spectral gap and simplicity proved above permit a small fixed Riesz contour about the principal eigenvalue. Analytic perturbation on that contour gives the real-analytic principal eigenvalue and projection \(P_a\) locally, hence on the whole real line. To be precise about the leading branch: near a fixed real \(a_0\), upper semicontinuity of the spectrum and the isolation of the old leading eigenvalue keep all remaining spectrum uniformly below that branch in modulus. Now \(g_a=\exp(-a b(1)/2-a^2/4)\) is the analytic-vector transform of the constant \(1\). The analytic formula \(\int_{D_0} g_a(P_a g_a)\,dW\), with a bilinear pairing on the complexification, equals (5) for real \(a\).

A similar shift on the finite interval \([0,T+1]\) gives, for every finite \(T\),
\[
 F_T(h)=\mathbb E\!\left[
  \mathbf 1_{\{\max_{[0,T]}Y_t<0\}}\,
  e^{-a B_{T+1}-a^2(T+1)/2}
 \right].
\]
Thus \(F_T\) is continuous in \(h\), so the maximum has no level atoms. For a finite time grid, the probability of the weak inequalities \(Y_s\le h\) is log-concave in \(h\) by Prékopa's theorem for a finite-dimensional Gaussian, with covariance degeneracy handled by representing it as a linear image of a standard Gaussian. Increasing to a dense sequence of grids and using continuity of paths proves log-concavity for the closed-barrier probability, which equals \(F_T(h)\) by absence of atoms. Consequently \(\log r(h)=\lim_{n\to\infty}n^{-1}\log F_n(h)\) is concave and nondecreasing.

The integer bound gives \(r(h)\to0\) at \(-\infty\). At \(+\infty\), extend (3) to \(E\times E\) by the same indicator (it is zero if either argument is not safe). It tends pointwise to \(1\) and hence tends in Hilbert–Schmidt norm to the constant-one kernel by dominated convergence. The isolated eigenvalue \(1\) of that limit has a nearby spectral value of \(K_h\) for large \(h\), by norm-continuity of its Riesz projection. Extension by zero changes no nonzero eigenvalues, and the contraction implies \(r(h)\to1\). The analytic convex function \(\Lambda=-\log r\) cannot have any affine interval, since analytic continuation would make it affine everywhere and the endpoint limits contradict that. Thus it is strictly convex. Its derivative is nonpositive and nondecreasing; if it were zero at some finite \(h\), it would be zero on the entire ray to the right, contradicting those limits and positivity. This proves the strict derivative claim without asserting that the second derivative is positive at every point.

## 4. The fixed scalar Gaussian MA(1) reduction cannot hold

Here take \(f=1\), \(S_t=B_{t+1}-B_t\), and \(M_i=\max_{i\le s\le i+1}S_s\). Write \(F_i^\le(h)=\mathbb P(\max_{0\le s\le i}S_s\le h)\) in this section. The valid unit-block decomposition is \(F_N^\le(h)=\mathbb P(M_0\le h,\ldots,M_{N-1}\le h)\), with identically distributed, 1-dependent block maxima. It does not become a Gaussian vector by replacing each maximum by its normal quantile.

Indeed put \(b_h=\Phi^{-1}(F_1^\le(h))\). The [Slepian one-block formula](https://arxiv.org/pdf/1812.11101#page=3), (2.7), gives \(1-F_1^\le(h)\sim h\varphi(h)\) as \(h\to+\infty\), so the usual Gaussian tail bounds imply \(b_h/h\to1\). The shared endpoint of two adjacent blocks gives
\[
 \mathbb P(M_0>h,M_1>h)\;\ge\;\mathbb P(S_1>h)=1-\Phi(h).
\]
If the claimed [Proposition 3.1, pp.263–265](https://www.impan.pl/shop/en/publication/transaction/download/product/115926#page=7) held for all \(h\), its \(N=2\) identity and the common one-block marginals, by inclusion–exclusion, would give \(\mathbb P(M_0>h,M_1>h)=\mathbb P(G_0>b_h,G_1>b_h)\) for the standardized scalar Gaussian MA(1) pair. Its correlation \(\rho/(1+\rho^2)\) is at most \(1/2\). For any fixed Gaussian correlation \(s<1\) the latter probability is at most \(\mathbb P(G_0+G_1>2b_h)\le \exp[-b_h^2/(1+s)]\) by the normal exponential tail (for \(s=-1\) it is eventually zero). This is exponentially smaller than \(1-\Phi(h)\) on the \(h^2\) scale, a contradiction. This refutes the all-threshold reduction, and specifically the joint-Gaussian inference in its proof; it does not address a numerical coincidence at one threshold or the separate valid discrete MA(1) operator results in that paper.
