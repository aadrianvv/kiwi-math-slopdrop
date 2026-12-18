# The exact QED right tail for phase-type service in the positive-kernel range

Research draft, 18 December 2026. Proof draft, independently checked by a second internal reader.

## 1. The printed extension question and theorem

[Mukherjee–Li–Goldberg, *Large deviations analysis for the \(M/H_2/n+M\) queue in the Halfin–Whitt regime*](https://people.orie.cornell.edu/dag369/ftp/Large_Dev_H2_Services_HW_Regime_Abandonments_ARXIV.pdf#page=52), §7, item 1, explicitly ask to extend their exact right-tail result to \(M/PH/n+M\) under an analogous service-hazard assumption. Their Theorem 1 already computes it when the arrival process is Poisson and service is a mixture of two exponential rates above the abandonment rate. They separately ask in item 2 about removing the hazard hypothesis; we do not make that claim. The underlying earlier [Dai–He 2013 Conjecture 2(c)](https://cde.nus.edu.sg/isem/wp-content/uploads/sites/12/2019/04/SSY13.pdf#page=21) proposed a different, moment-only coefficient, already refuted in the \(H_2\) subcase by Mukherjee–Li–Goldberg.

Use the notation of [the left-tail companion](dai-he-phase-type-qed-exact-left-tail.md), §§1–2. In particular \(p\) is the initial phase probability column vector, \(R\) the negative transpose of the transient service generator, \(e\) the all-ones vector, \(S(t)=e^\mathsf{T}e^{-Rt}p\) the service survival function with mean \(1/\mu\), \(a=c_a^2\) the finite interarrival squared coefficient of variation, and \(\Sigma\) the QED covariance. Let \(\alpha>0\) and \(\beta\in\mathbb R\) be the abandonment slope and staffing parameter. The whole-space diffusion is Dai–He's (2.26), with drift
\[
 b(x)=-\beta\mu p-Rx+q(e^\mathsf{T}x)^+,\qquad q=(R-\alpha I)p .
\]
Assume \(-S'(u)\ge \alpha S(u)\) for all \(u\ge0\). Define
\[
 R_+=R-qe^\mathsf{T},\qquad
 C_+=\int_0^\infty e^{-R_+u}\Sigma e^{-R_+^\mathsf{T}u}\,du,\qquad
 V_+=e^\mathsf{T}C_+e .
\]
The matrix \(R_+\) has eigenvalues in the open right half-plane and \(0<V_+<\infty\). If \(N_\infty=e^\mathsf{T}X_\infty\) is the stationary projected diffusion, then
\[
 \boxed{\displaystyle
 \lim_{z\to\infty}z^{-2}\log\mathbb P(N_\infty>z)
 =-\frac{1}{2V_+}.}
 \tag{1}
\]
This yields the same iterated stationary tail limit for \(GI/PH/n+M\) under the hypotheses of the existing stationary-interchange theorem, as specified in §4 below. Thus in particular it answers §7 item 1 above, for Poisson arrivals, and also covers the specified renewal input. It does not claim a uniform two-parameter queue-size/deviation theorem.

## 2. A positive Volterra feedback lemma

Let \(G(t)\), \(t\in\mathbb R\), be a continuous stationary real Gaussian process with \(\mathbb E\sup_{t\in[0,1]}|G(t)|<\infty\) and nonnegative time covariance \(K(t)=\operatorname{Cov}(G(t),G(0))\ge0\). Let \(w\ge0\) be integrable on \([0,\infty)\) with mass \(\kappa<1\), and put \(\mathcal R=\sum_{j\ge0} w^{*j}\), where \(w^{*0}=\delta_0\) and convolutions are with respect to the time lag. Then there is a stationary continuous solution \(F\) to
\[
 F(t)=G(t)+\int_0^\infty w(u) F(t-u)^+\,du
 \tag{2}
\]
with \(\mathbb E\sup_{t\in[0,1]}|F(t)|<\infty\). Moreover, with
\[
 V=\int_{[0,\infty)^2}K(u-v)\,\mathcal R(du)\mathcal R(dv),
\]
if \(V>0\) then its right log-tail coefficient is \(-1/(2V)\).

**Construction.** Iterate (2) from \(F_0=G\). The increments are nonnegative and \(F_{j+1}(t)-F_j(t)\le(w^{*(j+1)}*|G|)(t)\), by monotonicity and the 1-Lipschitz property of the positive part. For each fixed compact time interval \(I\), stationarity and Fubini give
\[
 \mathbb E\sum_{j\ge0}\int \sup_{t\in I}|G(t-u)|\,w^{*j}(du)
 \le \frac{\mathbb E\sup_{t\in I}|G(t)|}{1-\kappa}.
\]
Thus the iterates converge locally uniformly almost surely and all are bounded in absolute value by \(A(t):=(\mathcal R*|G|)(t)\). Each convolution in the construction is continuous by dominated convergence over compact time windows; for terms involving an iterate, \(w*A\) has the same local supremum bound. These bounds give (2) for the limit at every \(t\), on the event obtained by taking countably many compact windows. Shift covariance of the construction gives stationarity.

**Deterministic selectors.** For deterministic measurable \(c:\mathbb R\to[0,1]\), write \(T_c f(t)=(w*(cf))(t)\), and set \(L_c=\sum_{j\ge0}(T_c^jG)(0)\). Each term is an integral in \(G(-u)\) against a nonnegative measure bounded by \(w^{*j}(du)\): expand the \(j\) successive lags and retain the factors \(c\) at their partial sums, all in \([0,1]\). Consequently
\[
 L_c=\int G(-u)\,\rho_c(du),\qquad 0\le\rho_c\le\mathcal R,
\]
with deterministic \(\rho_c\). The inequality \(F^+\ge cF\) gives \(F\ge G+T_cF\). On iteration the residual at 0 is bounded in absolute value by \((w^{*(j+1)}*A)(0)\to0\), a tail of the absolutely convergent series defining \(A(0)\). Thus \(F(0)\ge L_c\). The pathwise maximizing choice is \(c(t)=\mathbf1_{\{F(t)>0\}}\), for which the one-step inequality is equality, hence the series also gives equality.

For a deterministic countable class realizing the same supremum, take indicators of finite unions of bounded open intervals with rational endpoints, together with the constant 1. For every path the maximizing open set \(\{F>0\}\) is an increasing union of such finite unions. For each number of lags, dominated convergence gives convergence to the maximizing selector's integral; the common absolutely summable domination \(w^{*j}*|G|(0)\) then gives convergence of the series. It follows that \(F(0)=\sup_c L_c\) over this countable deterministic class.

**Gaussian extremes.** The family \(L_c\) is jointly Gaussian, as follows by \(L^2\) approximation of its deterministic integrals. Its variances are at most \(V\) because \(K\ge0\) and \(\rho_c\le\mathcal R\), with equality for the all-on selector \(c\equiv1\), where \(\rho_1=\mathcal R\). The means are uniformly bounded since \(\rho_c\) has total mass at most \((1-\kappa)^{-1}\). The expected supremum of the centered family is finite by \(A(0)\) and the mean bound. The Borell–Tsirelson–Ibragimov–Sudakov Gaussian supremum inequality therefore gives an upper bound of the form \(\mathbb P(F(0)>z)\le \exp[-(z-C_0)^2/(2V)]\) for \(z>C_0\). The all-on Gaussian \(L_1\le F(0)\) gives the matching lower log bound. No independence between feedback selectors and the input is assumed: the supremum is over deterministic functions.

## 3. Application to the QED diffusion and covariance calculation

Let \(Y(t)\) be the stationary linear OU on a two-sided Brownian driver with drift \(-\beta\mu p-RY\) and the same noise \(\sigma\,dW\), \(\sigma\sigma^\mathsf{T}=\Sigma\). Its scalar projection \(G(t)=e^\mathsf{T}Y(t)\) has positive time covariance \(K(u)=\mu\int_0^\infty S(|u|+s)[1+(a-1)S(s)]\,ds\), by the left-tail companion, equation (3). Its expected supremum on a compact interval is finite: use the OU integral equation and Grönwall from one endpoint, the Gaussian initial state, and the expected Brownian supremum. The projected feedback lag kernel is
\[
 w(u)=e^\mathsf{T}e^{-Ru}q=-S'(u)-\alpha S(u)\ge0,\qquad
 \kappa=\int_0^\infty w(u)\,du=1-\alpha/\mu<1 .
\]
For \(F\) constructed above, define
\[
 X(t)=Y(t)+\int_0^\infty e^{-Ru}q\,F(t-u)^+\,du.
\]
This is stationary and continuous, and adapted to the past Brownian noise. Indeed the vector kernel is exponentially integrable and the expected supremum of \(F\) on translated compact windows is uniformly finite. Absolute integration of these local supremum bounds justifies the claim on all compact windows. The projection is \(F\) by (2). Splitting the convolution at any earlier time gives exactly the mild integral equation for the source QED SDE. Hence, by the existing invariant-law uniqueness (Dieker–Gao, Theorem 3, with the hypotheses checked in the companion), \(F(0)\) has the law of \(N_\infty\).

For \(\operatorname{Re}\lambda\ge0\), matrix determinant factorization gives
\[
 \det(\lambda I+R_+)
 =\det(\lambda I+R)\left(1-\int_0^\infty e^{-\lambda u}w(u)\,du\right)\ne0,
\]
since the integral has modulus at most \(\kappa<1\). Thus \(R_+\) is stable. The all-on linear process \(F_{\rm lin}=\mathcal R*G\) solves \(F_{\rm lin}=G+w*F_{\rm lin}\). Lifting this time with \(F_{\rm lin}\) instead of \(F^+\) gives the stationary OU with drift \(-\beta\mu p-R_+x\). Therefore its projected variance is both \(V\) from §2 and \(e^\mathsf{T}C_+e\). This is strictly positive from the nonnegative covariance integral and the atom \(\delta_0\) in \(\mathcal R\). The feedback lemma proves (1).

As a normalization check, for \(H_2\) with mean service 1 and Poisson arrivals, let the rates be \(\mu_1,\mu_2\) and the first-phase weight be \(p_1\in(0,1)\). In the all-on linear dynamics, the total \(N=x_1+x_2\) and centered phase coordinate \(B=x_1-p_1N\) have centered drifts \(-\alpha N+(\mu_2-\mu_1)B\) and \(-\mu_1\mu_2 B\) respectively, using \(p_1/\mu_1+(1-p_1)/\mu_2=1\). Their noise variances per unit time are \(2\) and \(2p_1(1-p_1)\), with zero cross covariance. The elementary two-coordinate Lyapunov equations give
\[
 V_+=\frac1\alpha+
 \frac{(\mu_2-\mu_1)^2 p_1(1-p_1)}{\alpha\mu_1\mu_2(\alpha+\mu_1\mu_2)}
 =\frac{\alpha+\mu_1+\mu_2-1}{\alpha(\alpha+\mu_1\mu_2)},
\]
exactly the coefficient of their Theorem 1 after applying \(-1/(2V_+)\).

## 4. What is known about passage from actual queues

[Dai–Dieker–Gao, *Validity of heavy-traffic steady-state approximations in many-server queues with abandonment*](https://arxiv.org/pdf/1306.5346#page=8), Theorem 1 and Corollary 1, imply convergence of the diffusion-scaled stationary \(GI/PH/n+M\) distributions under their Assumptions 1–2 and scaling (2.3): interarrivals \(U/\lambda_n\) for a fixed i.i.d. mean-one law with finite second moment, positive Harris recurrence of each underlying Markov state, and \(\sqrt n(1-\lambda_n/(n\mu))\to\beta\), with fixed phase-type service and positive exponential abandonment rate. The recurrence hypothesis holds for the Poisson model (for example their Appendix A, Proposition 2). Their limiting stationary total coordinate is the projection in (2.26). It has no atoms: for each positive time, nondegenerate additive noise and locally bounded drift give an absolutely continuous transition law, by truncating the drift outside each ball, applying bounded-drift Girsanov, and then taking the union over balls containing the sample path. The order of limits is therefore literal: take queue size to infinity at each fixed \(z>0\) in the stationary exceedance probability of the waiting count divided by \(\sqrt n\), and then take \(z\to\infty\) after logarithm and normalization by \(z^2\). The result is (1). The stationary-interchange argument is imported, not a novelty claim, and no analogous interchange for arbitrary nonexponential patience is asserted here.

The \(H_2\) upper-bound proof of Mukherjee–Li–Goldberg already uses Gaussian-supremum estimates, and their §7 suggests generalizing its queue-level comparisons. This proof instead exploits an exact deterministic-selector representation directly at diffusion scale; the renewal measure bounds all selector variances simultaneously and gives a single sharp selector. A targeted search found no exact phase-type or non-Poisson result covering the stated extension.
