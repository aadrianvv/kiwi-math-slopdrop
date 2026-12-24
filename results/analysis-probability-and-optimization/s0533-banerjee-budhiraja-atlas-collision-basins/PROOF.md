# Atlas collision rates: a pathwise law and the failure of bare absolute continuity for expectations

Research proof, 19 December 2026. Independently checked within the project; not externally refereed. [Banerjee–Budhiraja, *Extremal Invariant Distributions of Infinite Brownian Particle Systems with Rank Dependent Drifts*, arXiv:2207.08331, Remarks 3.6 and 3.9 (printed pp. 9–10)](https://arxiv.org/pdf/2207.08331#page=10) pose a ranked-speed conjecture under the product equilibria, and then ask whether absolutely continuous initial gaps inherit the corresponding *expected* collision-local-time rate. The speed statement follows from their ergodicity by a stationary additive-functional argument. The expected-rate conjecture in the first part of Remark 3.9 is false, already for the original infinite Atlas model and the usual iid exponential equilibrium. The counterexample has finite moments of each fixed gap at time zero and each fixed-time, fixed-rank collision local time. We also give an integrable-density sufficient condition, in particular finite relative entropy. The separate strong-domain-of-attraction question in the second part of Remark 3.9 remains unaddressed. The stationary standard-Atlas speed was already known from [Tsai's 2018 stationary-distribution theorem](https://arxiv.org/abs/1702.02043), as the source explicitly credits.

### 1. Normalization and stationary estimates

Use the source's zero-based ranks \(Y_i(t)\) (\(i\ge0\)), positive-index gaps \(Z_i(t)=Y_i(t)-Y_{i-1}(t)\), and collision terms \(L_i(t)\) (\(L_0=0\)). The source's ranked SDE (2.2) is
\[
 dY_i=g_i\,dt+dB_i^*+\tfrac12\,dL_i-\tfrac12\,dL_{i+1}.
 \tag{1}
\]
The labelled particles, here denoted \(X_j(t)\) and numbered initially in increasing order, are driven by independent standard Brownian motions \(W_j\) with adapted drifts in \([-G,G]\), \(G=\sup_i|g_i|<\infty\). Initial gaps determine positions by \(Y_0(0)=0\), \(Y_i(0)=\sum_{j=1}^i Z_j(0)\). For \(g\in D=\ell^2\), the rankable-state weak construction and the Markov gap process are precisely the source's Theorem 2.1 and §2. Let
\[
 r_i=2\sum_{j=0}^{i-1}g_j+ai,\qquad
 \pi=\pi_a^g=\bigotimes_{i\ge1}{\rm Exp}(r_i).
\]
Use any parameter for which the source's Theorems 2.2 and 3.3 give this stationary ergodic law: \(a>-2\inf_i\bar g_i\) generally, also equality if \(g\in D_1\) as defined there. Thus all \(r_i>0\). These product-law and ergodicity results are inputs, not new invariant-measure claims.

Fix \(i\ge0\). For any \(j\ge1\) the initial \(j\)-th cumulative gap to the right of rank \(i\) is \(S_{i,j}=Y_{i+j}(0)-Y_i(0)\). Since \(r_{i+\ell}\le C_i\ell\) for \(\ell\ge1\), this sum stochastically dominates a sum of independent exponentials of rates \(C_i,2C_i,\ldots,jC_i\), which is the law of the maximum of \(j\) iid \({\rm Exp}(C_i)\)'s (reverse the standard exponential order-statistic spacing rates). In particular
\[
 \sum_{j\ge1}\mathbb P_\pi(S_{i,j}\le y)\le\sum_{j\ge1}(1-e^{-C_i y})^j=e^{C_i y}-1,
 \qquad
 \mathbb E_\pi\sum_{j\ge1}e^{-c S_{i,j}^2}<\infty\quad(c>0).
 \tag{2}
\]
The last assertion follows by integrating the preceding bound against \(2cy e^{-cy^2}\,dy\).

Rank \(i\) is at least the minimum over the names initially at ranks \(i,i+1,\ldots\): only \(i\) other names exist. Hence
\[
 Y_i(0)-Y_i(1)\le G+\sup_{j\ge0}(-W_{i+j}(1)-S_{i,j}),\qquad S_{i,0}=0.
\]
Gaussian tails, (2) and the union bound give \( \mathbb P_\pi(Y_i(0)-Y_i(1)>G+x)\le C_i'e^{-x^2/2}\) for \(x\ge0\). Conditional on the initial positions, the labelled Brownian motions have their original law. Summing (1) over ranks \(i=0,\ldots,k-1\) gives
\[
 L_k(t)=2\left(t\sum_{i<k}g_i+\sum_{i<k}B_i^*(t)
     +\sum_{i<k}(Y_i(0)-Y_i(t))\right).
 \tag{3}
\]
The fixed finitely many displacement and Brownian bounds above show \(\mathbb E_\pi e^{c_k L_k(1)^2}<\infty\) for some \(c_k>0\). No independence between the terms in (3) is used. In particular all collision means are finite.

For completeness the exact mean rate under \(\pi\) is \(\mathbb E_\pi L_k(1)=r_k\) throughout the stated parameters. This is the source's formula (3.3) when its Theorem 3.5 applies; (2) verifies its integrability condition there. One can also derive it directly. There are no triple collisions: for any three fixed labelled particles, remove their bounded adapted drifts by an equivalent finite-horizon Girsanov change, and their two independent linear differences form a nonsingular planar Brownian motion, which does not hit the origin; take a countable union. Thus \(Z_k>0\) on the support of either neighboring collision measure \(dL_{k-1},dL_{k+1}\) (with \(L_0=0\)). The noise in \(Z_k\) has bracket \(2\,dt\). Write \(h_k=g_k-g_{k-1}\), \(\ell_k=\mathbb E_\pi L_k(1)\). Taking the mean of the stationary gap equation gives \(0=h_k-\tfrac12(\ell_{k-1}+\ell_{k+1})+\ell_k\). Apply Itô instead to the differentiable convex function \(\phi_\epsilon\) with \(\phi_\epsilon(0)=0\), \(\phi'_\epsilon(z)=\min(z/\epsilon,1)\) for \(z\ge0\). The derivative is absolutely continuous, so ordinary generalized Itô applies. Its derivative is zero on \(dL_k\), tends to one on the neighboring measures by no triple collisions, and tends to one for Lebesgue-a.e. time by stationarity of the exponential gap. The second derivative term has expectation \(\epsilon^{-1}(1-e^{-r_k\epsilon})\to r_k\). Dominated convergence using finite collision means gives \(0=h_k-\tfrac12(\ell_{k-1}+\ell_{k+1})+r_k\). Subtracting the preceding two equations proves the identity.

### 2. Ranked speed, pathwise attraction, and a sufficient condition for expected attraction

Tanaka's formula for the nonnegative gap, using its bracket \(2\,dt\), zero Lebesgue time at zero, and no triple collisions, identifies its right local time at zero as \(2L_k\). Consequently \(L_k\) is an additive measurable functional of the gap path by occupation density (equivalently the limit of \(\epsilon^{-1}\int_0^t\mathbf 1_{\{Z_k(s)<\epsilon\}}\,ds\)). In particular \(L_k(s+1)-L_k(s)\) is the time shift by \(s\) of the measurable functional \(L_k(1)\): take a measurable occupation-density version, applying stationarity and Fubini to obtain the identity for almost every \(s\) on almost every path. The path of stationary gaps is ergodic for the continuous time shifts. Indeed for any shift-invariant event its conditional probability given the path through \(s\) equals \(u(Z(s))\) for the corresponding initial-state probability \(u\); by the Markov property \(u\) is semigroup invariant. Marginal ergodicity makes it a constant, and martingale convergence gives probability zero or one.

By the continuous-time pointwise ergodic theorem, \(t^{-1}\int_0^t(L_k(s+1)-L_k(s))\,ds\to r_k\) almost surely. The integral is \(\int_t^{t+1}L_k(s)\,ds-\int_0^1L_k(s)\,ds\); monotonicity of \(L_k\) bounds \(L_k(t)\) above by the first of these integrals and below by \(\int_{t-1}^t L_k(s)\,ds\). Thus \(L_k(t)/t\to r_k\) almost surely, simultaneously for all fixed \(k\). Equation (1) and the Brownian strong law give
\[
 \frac{Y_i(t)-Y_i(0)}{t}\longrightarrow g_i+\tfrac12(r_i-r_{i+1})=-a/2
 \quad\text{a.s.}
\]
Set \(r_0=0\). This verifies Remark 3.6, including the endpoint if present. Any initial law \(\gamma\ll\pi\) transfers the almost-sure statements by the common conditional law given the initial state, but it does not on its own transfer expectations.

A sufficient condition for the first claim of Remark 3.9 is, with \(f=d\gamma/d\pi\),
\[
 \int f\sqrt{\log(1+f)}\,d\pi<\infty .                    \tag{4}
\]
In particular, finite relative entropy suffices. Here are the uniform integrability details. Under the stationary law, unit increments of \(L_k\) have the same finite exponential-square moment as \(L_k(1)\). For \(t\ge1\), bound \(L_k(t)\) by the sum of \(\lceil t\rceil\le2t\) such nonnegative increments, and use convex Jensen on their average. This gives
\(\sup_{t\ge1}\mathbb E_\pi\exp(c (L_k(t)/t)^2)<\infty\) with \(c>0\) sufficiently small. Put \(U_t=L_k(t)/t\). For a sufficiently large constant \(A\), the elementary bound
\[
 f U_t\le A f\sqrt{\log(1+f)}+C_A e^{c U_t^2/2}
\]
follows by splitting at \(U_t=A\sqrt{\log(1+f)}\); above it \(f\le \exp(U_t^2/A^2)\). On \(\{U_t>M\}\), the expectation of the first term under the stationary *path* law tends uniformly to zero as \(M\to\infty\): the integrable factor in (4) depends only on the initial gap vector, and the stationary probabilities of the event go to zero uniformly by the exponential-square bound. The second term has uniformly vanishing tail by that same bound at exponent \(c\). Thus \(U_t\) is uniformly integrable under \(\gamma\), where the change of path law is exactly the density \(f(Z(0))\). The a.s. limit consequently yields \(\mathbb E_\gamma L_k(t)/(kt)-2\sum_{i<k}g_i/k\to a\).

### 3. Counterexample with all fixed-time moments finite

Use \(g=(1,0,\ldots)\), \(a=0\), \(\pi_0=\bigotimes_{i\ge1}{\rm Exp}(2)\). For each integer \(j\ge2\) take \(N_j=\lceil e^{j^8}\rceil\), \(R_j=\tfrac14\sqrt{j\log N_j}\), and the positive-probability event
\[
 E_j=\left\{Z_{j+1}(0)\in[R_j,R_j+1],\
       \sum_{i=j+2}^{j+N_j} Z_i(0)\le1\right\}.
\]
It leaves the first \(j\) gaps iid with their original law, puts a large empty interval after them, then puts \(N_j\) names in a unit interval, and leaves all gaps after that interval iid \({\rm Exp}(2)\). Take \(\gamma=\sum_{j\ge2} w_j\pi_0(\cdot\mid E_j)\) with \(w_j\) proportional to \(j^{-2}\). Then \(\gamma\ll\pi_0\) and it is supported on the original rankable state space. Every fixed gap initially has all finite power moments: for \(j\) at least its index it is unchanged, and there are only finitely many remaining mixture components, where it is bounded or unchanged.

We first verify integrability in this example. For every fixed \(t>0\), using the fact that the named Atlas drifts are nonnegative, the lower tail of \(Y_0(t)\) is bounded by the union of lower tails of \(X_i(0)+W_i(t)\). For the initial prefix, its expected sum of such tails is bounded by the sum over the full original rate-2 Poisson process on \((0,\infty)\) and the particle at 0. For the dense interval, all \(N_j\) positions are at least \(R_j\). After that interval the positions are a shifted independent rate-2 Poisson process, shifted by at least \(R_j\). The resulting bound is, for \(x\ge0\),
\[
 \mathbb P_{\pi_0(\cdot\mid E_j)}(Y_0(t)<-x)
 \le C_t e^{-x^2/(2t)}\big(1+N_j e^{-R_j^2/(2t)}\big).
 \tag{5}
\]
Indeed use \(\overline\Phi((x+y)/\sqrt t)\le e^{-(x+y)^2/(2t)}\), with the corresponding \(R_j+y\) on the last Poisson process, and integrate \(y\ge0\). Here \(N_j e^{-R_j^2/(2t)}=\exp((1-j/(32t))\log N_j)\), uniformly bounded in \(j\) at every fixed \(t\). Negative parts of all fixed ranks are bounded by that of \(Y_0(t)\). On the positive side, rank \(k\) is no larger than the maximum of the first \(k+1\) named particles; each has initial position bounded by \(Y_k(0)\) and drift at most one. Since \(Y_k(0)\) has all finite power moments, so do these positive parts. Formula (3) now gives all finite power moments of \(L_k(t)\) for every fixed \(k,t\) under \(\gamma\).

At the much later time \(t=j\), conditional on \(E_j\) the unconditioned prefix has \(Y_j(0)\le j\) with probability at least \(1/2\) by Markov's inequality. Then every position of the \(N_j\) dense names is at most \(j+R_j+2\) at time zero. Their labelled Brownian increments at time \(j\) are iid \(N(0,j)\), independent of the initial configuration. Their minimum is below \(-\sqrt{j\log N_j}\) with probability \(1-o(1)\), since \(N_j\overline\Phi(\sqrt{\log N_j})\to\infty\). The bounded Atlas drift adds at most \(j\). It follows that \(Y_0(j)\le-\tfrac12\sqrt{j\log N_j}\) with probability bounded away from zero under \(\pi_0(\cdot\mid E_j)\), for all large \(j\). The positive part is at most \((j+W_0(j))^+\) by considering the named particle initially at 0. Taking expectations in (3) at \(k=1\) gives \(\mathbb E_{\pi_0(\cdot\mid E_j)}L_1(j)\ge c\sqrt{j\log N_j}\). Nonnegativity lets us use just this component of the mixture, giving
\[
 \frac{\mathbb E_\gamma L_1(j)}{j}
   \ \ge\ c w_j\sqrt{\frac{\log N_j}{j}}\ \longrightarrow\ \infty.
\]
Since \(L_1\) is increasing, the full real-time ratio also tends to \(+\infty\), by bounding it on \([j,j+1]\) below by \(\mathbb E_\gamma L_1(j)/(j+1)\). This contradicts the finite expected-rate prediction of Remark 3.9, even as the a.s. rate remains the stationary one, and without an infinite moment at any fixed observation time.
