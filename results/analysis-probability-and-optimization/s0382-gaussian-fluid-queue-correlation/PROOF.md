# Workload correlation for Gaussian fluid queues

Proposed proof, independently checked; not externally refereed. We give an exact coefficient for Mandjes–Norros–Glynn's fractional Brownian conjecture and counterexamples to both literal regular-variation assertions of Dębicki–Mandjes. The counterexamples use integrated stationary Gaussian rates with smooth, everywhere positive covariance. Closely related covariance work was previously announced; the extent of overlap with the exact fractional Brownian coefficient is not verified.

Let \(X\) be a centered continuous Gaussian process on \(\mathbb R\) with stationary increments, \(X(0)=0\), and even variance function \(f(u)=\mathbb E X(u)^2\). For \(c>0\) put
\[
 Q(t)=\max_{u\ge0}\{X(t)-X(t-u)-cu\},\qquad
 \tau=\operatorname{argmax}_{u\ge0}\{X(u)-cu\}.
\]
Suppose \(f(u)>0\) for \(u>0\) and \(f(u)\le C(1+u)^a\) for some \(0<a<2\). Then the maximizers are almost surely unique and finite, and \(\tau,Q(0)\) have all positive moments. Set \(m=\mathbb E\tau>0\). If \(f\) is eventually \(C^2\), \(f''\) is eventually of constant nonzero sign, and \(\lvert f''\rvert\) is regularly varying at infinity, then
\[
 \boxed{\quad\frac{\operatorname{Cov}(Q(0),Q(t))}{f''(t)/2}\longrightarrow m^2.\quad} \tag{1}
\]
In particular for standard fractional Brownian input with \(H\ne 1/2\), at every fixed \(c>0\),
\[
 t^{2-2H}\operatorname{Cov}(Q(0),Q(t))
 \longrightarrow H(2H-1)(\mathbb E\tau)^2. \tag{2}
\]
This is positive for \(H>1/2\) and negative for \(H<1/2\); for Brownian input the rescaled limit is zero.

### Exact questions and closest prior

* [Mandjes–Norros–Glynn, Ann. Appl. Probab. 19 (2009), printed pp.1385, 1400](https://web.stanford.edu/~glynn/papers/2009/MandjesNorrosG09.pdf#page=16), DOI [10.1214/08-AAP578](https://doi.org/10.1214/08-AAP578), state Conjecture 7.1 for the ordinary workload covariance, asking for a positive limit after multiplication by \(t^{2-2H}\). Their surrounding discussion motivates the long-range dependent regime; their general introduction allows \(0<H<1\). Equation (2) establishes the positive conjecture for the long-range regime and gives the signed correction outside that regime. The drift in their model is \(c=1\).
* [Dębicki–Mandjes, Queueing Systems 68 (2011), printed pp.268–269, Conjecture 2.1](https://link.springer.com/content/pdf/10.1007/s11134-011-9237-y.pdf#page=3) set \(\rho(t)=\operatorname{Cov}(Q(0),Q(t))/\operatorname{Var}(Q(0))\); if \(f\in\mathrm{RV}_{\alpha_\infty}\), (i) asks that \(\log\rho(t)/t\) have a strictly negative finite limit for \(\alpha_\infty=1\), and (ii) that \(\rho(t)/(f(t)/t^2)\) have a strictly positive finite limit when \(1<\alpha_\infty<2\). Section 3 below disproves each under the stated variance condition. It preserves the predicted order in the example for (ii) but gives two different positive subsequential constants.
* [Es-Saghouani–Mandjes (2007), CWI report PNA-R0706](https://ir.cwi.nl/pub/12301/) derive the polynomial exponent for a different correlation metric in a many-sources limit, not the ordinary covariance of a fixed Gaussian workload process. The 2009 paper above proves busy-period and convergence-to-equilibrium log rates, not (2). The closest ordinary-covariance work is [Zhao–Jafari, *Open problems for Gaussian fluid queues*, CanQueue 2021 abstract](https://www.gerad.ca/colloques/CanQueue2021/CanQueue2021schedule_final.pdf#page=10), which announces a Malliavin/Mehler relationship and fBm/sub-fBm applications to two of the 2011 problems without stating the exact results, and [Rahimirshnani–Jafari, ICSEM 2024 abstract](https://publications.waset.org/abstracts/182769.pdf), which explicitly describes covariance upper bounds for fBm and sub-fBm. No fuller text of those two covariance presentations was located; we do not claim to originate the Gaussian interpolation approach or certify priority for the exact fBm asymptotic. The examples in §3 concern distinct integrated-rate inputs and both assertions as stated for general variance indices. Gaussian covariance differentiation is the classical Price identity (see [Voigtlaender, J. Theor. Probab.](https://doi.org/10.1007/s10959-020-01017-w)); the interpolation is derived below. The separate 2011 transient and Pickands-constant problems are not addressed.

## 1. Localization and Gaussian interpolation

Backward increment paths \(u\mapsto X(t)-X(t-u)\) have the law of \(X(u)\) on \(u\ge0\) (compute their covariance from \(f\)). Their joint laws are stationary in \(t\), so the displayed workload is stationary. Let \(M=\mathbb E\sup_{0\le u\le1}X(u)<\infty\) by Fernique. Stationary increments give the same expected supremum on each \([j,j+1]\) since \(X(j)\) has mean zero. Borell's inequality there, with the variance bound, gives constants \(C_1,b,\eta>0\), independent of \(R\) and \(t\), such that
\[
 \mathbb P\{\sup_{u\ge R}(X(u)-cu)\ge0\}\le C_1 e^{-b R^\eta}\quad(R\ge1),\qquad
 \mathbb P(Q(0)>y)\le C_1 e^{-b y^\eta}\quad(y\ge1).
 \tag{3}
\]
Indeed the bound on \([j,j+1]\) is \(\exp[-(y+cj-M)_+^2/(2C(j+2)^a)]\); for \(y+j\) sufficiently large this is at most \(\exp[-b_0(y+j)^{2-a}]\), and the sums in \(j\) give (3) with \(\eta=2-a\) and smaller \(b\). The same argument with slope \(c/2\) ensures that \(X(u)-cu\to-\infty\) almost surely. These estimates hold uniformly for a family with common \(c,a,C,M\).

Here is compact-interval uniqueness, even with deterministic drift. Given distinct possible maximizers \(u,v\), continuity and \(f(u-v)>0\) give rationally indexed \(r,s\) for which \(h(w)=\operatorname{Cov}(X(w),X(r)-X(s))/\operatorname{Var}(X(r)-X(s))\) has strictly separated ranges on small closed rational neighborhoods of \(u,v\) (intersect neighborhoods with the compact interval). Condition on the continuous residual after Gaussian regression on the nondegenerate scalar \(Z=X(r)-X(s)\). The difference of suprema on those neighborhoods is strictly monotone as a function of \(Z\): its increment is at least the gap between the \(h\)-ranges times the increment of \(Z\), after ordering the neighborhoods. It can vanish at most once, an event of conditional probability zero. Countably many neighborhoods and choices of \(r,s\) rule out all ties. Increasing integer intervals and (3) then give uniqueness globally. Moreover \(Q(0)\) has unbounded support and \(\mathbb P(\tau>0)>0\) by testing any single \(u>0\), so its variance and \(m\) are positive.

Let \(Q_R\) restrict the maximum to \([0,R]\). Since \(Q_R\ge0\), the first bound in (3) and the fourth moment of \(Q\) give \(\|Q(t)-Q_R(t)\|_2\le C_2 e^{-b_2R^\eta}\), uniformly in \(t\). Thus replacing the full workloads by \(Q_{\sqrt t}\) changes their covariance by less than any inverse power of \(t\).

For \(t>2R\), the cross-covariance of those two increment paths is
\[
 C_t(u,v)=\tfrac12[f(t+u)+f(t-v)-f(t)-f(t+u-v)].
 \tag{4}
\]
For \(x\in[0,1]\), retain the within-path covariances and scale the cross-covariance by \(x\). Such paths are obtained from the actual pair \(U,V\) by replacing \(V\) by \(xV+\sqrt{1-x^2}\,V'\), where \(V'\) is an independent copy. Let \(\tau_{1,R}^{(x)},\tau_{2,R}^{(x)}\) be their maximizing lags after subtracting drift. Then
\[
 \operatorname{Cov}(Q_R(0),Q_R(t))
 =\int_0^1 \mathbb E C_t(\tau_{1,R}^{(x)},\tau_{2,R}^{(x)})\,dx.
 \tag{5}
\]
To see this, discretize both intervals and replace each max by the log-sum-exp with inverse temperature \(b>0\). Differentiate the expected product in \(x\). The Gaussian covariance derivative gives the sum over cross-pairs \(C_t(u_i,v_j)\) times the expected product of the two corresponding softmax weights: the two symmetric entries cancel the \(1/2\) in the covariance derivative. One may first add independent Gaussian noises of variance \(\varepsilon>0\) to all coordinates to use a nonsingular density, integrate in \(x\), and send \(\varepsilon\downarrow0\) at fixed \(b\) by continuity and the bounded weights. The endpoint \(x=0\) gives the product of marginal expectations. At \(b\to\infty\) the weights select the maximizing mesh points, uniquely almost surely because each marginal difference at distinct points has nonzero variance. On increasingly dense meshes, the values converge in \(L^2\) by the supremum bound, and the maximizers converge by continuity and compact-interval uniqueness. The integrand is bounded by \(\sup_{[0,R]^2}|C_t|\) at every step for fixed \(t,R\), so dominated convergence proves (5).

Whenever \(C_t\to0\) on each fixed compact uniformly, the pair of maximizing lags for \(R=\sqrt{t}\) converges to independent copies \((\tau,\tau')\), in expectation against every continuous test of at most polynomial growth, uniformly in \(x\in[0,1]\). In fact for fixed \(S\) the joint paths on \([0,S]\) are tight by the identical fixed marginals; finite-dimensional Gaussian covariances converge to the independent block law even along any varying sequence \(x=x_t\). The argmax map on continuous paths is continuous at unique maximizers. Replacing \([0,R]\) by \([0,S]\) changes the selected lag only if the maximizing lag on \([0,R]\) exceeds \(S\); each such probability is bounded by (3) because \(u=0\) is available. The same tail controls every fixed power of every marginal lag uniformly in \(t,R,x\); Cauchy–Schwarz therefore gives uniform integrability of polynomial growth tests for the pair. Take \(S\to\infty\). This argument controls only a fixed compact path before expanding the horizon; it does not assume the whole expanding paths become independent in total variation.

## 2. The covariance derivative rule and fractional Brownian motion

By (4) and two integrations, on \(0\le u,v\le\sqrt t\),
\[
 C_t(u,v)=\tfrac12\int_0^u\!\int_0^v f''(t+r-s)\,ds\,dr
          =\tfrac12 f''(t)uv+o(|f''(t)|)uv, \tag{6}
\]
uniformly, using the uniform convergence theorem for regularly varying functions on the shrinking ratio window \(1\pm t^{-1/2}\). We also have \(f''(t)\to0\). Indeed, applying regular variation uniformity on \([t,2t]\), the second difference \(f(2t)-2f(3t/2)+f(t)\) has magnitude comparable to \(t^2|f''(t)|\), but is \(O(t^a)\), \(a<2\). Thus the compact independence conclusion after (5) applies. Insert (6) into (5), use convergence of the pair's product expectation to \(m^2\), and note that \(|f''(t)|\) is bounded below by some inverse power of \(t\) by regular variation. The truncation error is negligible relative to it, proving (1).

For \(f(u)=u^{2H}\) on \(u>0\), this gives (2). When \(H=1/2\), the two Brownian increment windows truncated at \(R=t/3\) are independent, and (3) gives exponential covariance decay in absolute value, sufficient for the stated zero rescaled limit.

## 3. Counterexamples: the variance index alone does not determine the correlation

Write \(q_\kappa(t)=(1+t^2)^{-\kappa/2}\) for \(\kappa>0\). This is a positive-definite covariance, since it is the Gamma mixture of \(e^{-st^2}\) over \(s>0\) with shape \(\kappa/2\) and rate one; \(q_\kappa(t)\cos(\omega t)\) is also positive definite by multiplication. Each covariance below is smooth and \(R(0)-R(h)=O(h^2)\) close to zero, so a stationary Gaussian \(Z\) with that covariance has a continuous modification by the Gaussian fourth-moment bound and Kolmogorov's theorem. In both examples the observations are driven by \(X(t)=\int_0^t Z(s)\,ds\), with the oriented integral for negative \(t\). Thus
\[
 f(t)=2\int_0^t(t-r)R(r)\,dr\quad(t>0).
\]
All these rates also have vanishing covariance at infinity: their stationary Gaussian time shifts are mixing in the ergodic-theoretic sense (first by cross-covariances for finite vectors, then approximate events by cylinder events).

**Conjecture 2.1(i).** Take \(R=q_\kappa\) for any \(\kappa>1\). Dominated convergence gives \(f(t)\sim 2 t\int_0^\infty q_\kappa(r)\,dr\); in particular the variance index is 1. But \(f''(t)/2=q_\kappa(t)\sim t^{-\kappa}\) and (1) gives \(\operatorname{Cov}(Q(0),Q(t))\sim m^2t^{-\kappa}\), so \(\log\rho(t)/t\to0\), not a strictly negative number.

**Conjecture 2.1(ii).** Given any index \(1<\alpha<2\), take \(\kappa=2-\alpha\), \(0<\varepsilon<1\), and
\[
 R(t)=q_\kappa(t)(1+\varepsilon\cos(\omega t)).
\]
Choose a fixed sufficiently small \(\omega>0\) as below. The oscillatory term contributes only \(O(t)\) to \(f(t)\), because integrals \(\int_0^s q_\kappa(r)\cos(\omega r)\,dr\) are bounded uniformly in \(s\) by Dirichlet's test. Scaling the nonoscillatory integral gives
\[
 f(t)\sim \frac{2 t^{2-\kappa}}{(1-\kappa)(2-\kappa)}.
\]
Indeed the substitution \(r=ty\) uses \(t^\kappa q_\kappa(ty)\le y^{-\kappa}\) for \(y>0\), an integrable envelope. Put \(J_\omega(u)=\int_0^u e^{i\omega r}\,dr\). On \(0\le u,v\le\sqrt t\), the exact cross-covariance is \(\int_0^u\int_0^v R(t+r-s)\,ds\,dr\). Since \(t^\kappa q_\kappa(t+r-s)=1+o(1)\) uniformly there, this is
\[
 C_t(u,v)=t^{-\kappa}\bigl(uv+\varepsilon\operatorname{Re}\{e^{i\omega t}J_\omega(u)\overline{J_\omega(v)}\}+o(1)uv\bigr).
\]
Apply (5) and compact independence plus uniform integrability to the product term and the continuous \(J_\omega\) term separately. The resulting exact asymptotic is
\[
 t^\kappa\operatorname{Cov}(Q(0),Q(t))
 =m^2+\varepsilon|\mathbb E J_\omega(\tau)|^2\cos(\omega t)+o(1). \tag{7}
\]

Finally the oscillation amplitude can be ensured nonzero. For \(0<\omega\le1\) the input variances are uniformly bounded by \(C(1+t)^{2-\kappa}\) using \(|R|\le(1+\varepsilon)q_\kappa\), and the expected local supremum is at most \(\mathbb E\int_0^1 |Z(s)|ds\), uniformly bounded. Also \(f(1)\) is bounded below by the positive variance of the \(q_\kappa\)-only input: the added covariance defines an independent Gaussian component. Thus \(\mathbb P(\tau>0)\ge\mathbb P(X(1)>c)\ge p_0>0\) uniformly. By (3), choose \(\omega\) small enough that \(\mathbb P(\tau\ge2\pi/\omega)<p_0\). Then \(\operatorname{Im}J_\omega(\tau)=(1-\cos(\omega\tau))/\omega\) is nonnegative always and positive with positive probability. Also \(|\mathbb E J_\omega(\tau)|\le m\), so (7) has two distinct strictly positive subsequential constants at phases 0 and \(\pi\). Dividing by the constant variance of \(Q(0)\) and by \(f(t)/t^2\) leaves two distinct positive subsequential limits. This disproves (ii) even for an integrated stationary input with a smooth strictly positive covariance function.

## Priority qualification

The abstracts by Zhao–Jafari (2021) and Rahimirshnani–Jafari (2024) report overlapping methods and covariance results. Their full texts could not be retrieved in this audit, so priority of the fractional-Brownian coefficient is not certified. The ranked claim rests on the explicit counterexamples to the regular-variation assertions, not on claiming the coefficient as first.
