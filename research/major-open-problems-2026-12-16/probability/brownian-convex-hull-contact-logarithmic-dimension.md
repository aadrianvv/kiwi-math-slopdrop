# The exposed set of a Brownian convex hull has logarithmic dimension \(d-1\)

Let \(B\) be standard Brownian motion, or the standard zero-to-zero Brownian bridge, on \([0,1]\) in \(\mathbb R^d\), \(d\ge2\). Put \(K=\operatorname{conv} B([0,1])\), \(E=\{t:B_t\in\partial K\}\), \(F=B(E)\), and let \(F_{\rm exp}\) be the exposed points of \(K\) (singleton maximizing faces). For \(s>0\) use the Hausdorff gauge \(g_s(r)=(1+\log_+(1/r))^{-s}\), \(g_s(0)=0\). Use covering sets of diameter at most \(r\) in the definition of \(N_r\).

**Theorem.** Almost surely, each of \(E,F,F_{\rm exp}\) has logarithmic Hausdorff dimension \(d-1\): its \(g_s\)-Hausdorff measure is infinite for \(0<s<d-1\), finite at \(s=d-1\), and zero for \(s>d-1\). The critical measure is not asserted to be positive. Each of the three sets also satisfies
\[
 \lim_{r\downarrow0}\frac{\log N_r}{\log\log(1/r)}=d-1.
 \tag{1}
\]
Moreover, normalized spherical measure pushed forward by \(u\mapsto T(u)\), the first maximizing time of \(u\cdot B\), or by \(u\mapsto B_{T(u)}\), has exact local logarithmic exponent \(d-1\) at almost every point for the corresponding pushforward, namely \(-\log \mu(B(x,r))/\log\log(1/r)\to d-1\).

**Prior/scope.** [Evans (1985)](https://doi.org/10.1017/S0305004100063519) gives ordinary dimension zero at the planar critical cone angle; [Cranston–Hsu–March (1989)](https://doi.org/10.1214/aop/1176991500) and [Alexander–Eldan (2019)](https://arxiv.org/abs/1805.01958) concern smoothness, not the logarithmic size. [Bertoin's Cauchy convex minorant, Corollary 4 and subsequent remark](https://projecteuclid.org/journals/electronic-communications-in-probability/volume-5/issue-none/The-Convex-Minorant-of-the-Cauchy-Process/10.1214/ECP.v5-1017.pdf#page=5) gives a related exact logarithmic dimension for a different random set (a one-dimensional Cauchy process's minorant contacts). [Randon-Furling (2014)](https://arxiv.org/abs/1402.1105) counts expected planar hull edges with a cutoff on separation of their endpoints; it does not count intervals meeting the exposed time set. [Kabluchko, arXiv:2611.00381v2](https://arxiv.org/html/2611.00381v2#S7.SS2) gives related continuous nonabsorption estimates, but here the discrete bound from 2017 suffices and there is no dependence on the 2026 result. Targeted searches did not locate the stated Hausdorff, covering or angular-pushforward conclusions.

## 1. A sharp covering upper bound via two artificial first steps

Initially use motion. For \(\delta=1/n\), \(n\ge3\), let \(N_\delta^{\rm grid}\) count the closed partition intervals of length \(\delta\) meeting \(E\). We prove
\[
 \mathbb E N_\delta^{\rm grid}\le C_d(\log(2/\delta))^{d-1}. \tag{2}
\]
For \(J=[a,a+\delta]\), take \(M=\sup_{s\in J}|B_s-B_a|\). The two increment paths
\[
 W_1(s)=B_{a-s}-B_a\ (0\le s\le L_1=a),\qquad
 W_2(s)=B_{a+\delta+s}-B_{a+\delta}\ (0\le s\le L_2=1-a-\delta)
\]
are independent Brownian motions, also independent of the local segment increments. When \(J\cap E\ne\varnothing\), some unit \(u\) satisfies \(u\cdot W_i(s)\le2M\) throughout both paths, by taking a supporting normal at a contact in \(J\). This event is measurable: \(J\cap E\ne\varnothing\) iff the continuous nonnegative function \(h_K(u)-\max_{s\in J}u\cdot B_s\) has minimum zero in \(u\).

On the bin \(j-1\le M/\sqrt\delta<j\), put \(h=j^2\delta\), \(j=1,2,\ldots\). For each \(i\), add an independent \(N(0,hI_d)\) vector \(G_i\) to all samples \(W_i(0),W_i(h),\ldots,W_i(\lfloor L_i/h\rfloor h)\). Each chain is the collection of partial sums of \(m_i=1+\lfloor L_i/h\rfloor\) independent \(N(0,hI_d)\) increments, the first being \(G_i\). The chains are mutually independent. Given original paths, on the specified bin and the contact event, the Gaussian probability of \(u\cdot G_i<-3\sqrt h\) for both \(i\) is a fixed positive constant, in which case zero is outside the joint hull of sampled points. The chain hull event is independent of the bin. Thus the contact probability on the bin is at most a constant times the bin probability times the discrete joint nonabsorption probability. The conditional inequality is pointwise for every witness \(u\).

[Kabluchko–Vysotsky–Zaporozhets, GAFA 2017, Theorem 2.9, (21)–(22)](https://d-nb.info/1142178838/34#page=11) bounds this nonabsorption probability by
\[
 C_d\,\frac{(1+\log(2+m_1+m_2))^{d-1}}{\sqrt{m_1m_2}}.
\]
Indeed their invariant increments and general position hypotheses hold: every list of distinct partial sums has nonsingular joint covariance, since selected cumulative sums in either chain have linearly independent coefficient rows in its increments. Their normalized coefficients for two type-\(B\) chains are \(b(m_1)b(m_2)e_k(A)\), where \(b(m)=4^{-m}\binom{2m}{m}\le C/\sqrt m\) and \(A\) is the multiset of \(1/(2i-1)\) for \(1\le i\le m_1\) and \(1\le i\le m_2\). The complementary sum has indices \(d-1,d-3,\ldots\), using the equal parity sums from evaluation at \(+1,-1\). Bound \(e_k(A)\le(\sum A)^k/k!\); finitely small \(m_1+m_2<d\) is absorbed in \(C_d\). Equivalently use [their proved product formula, Theorem 2.1 and (16)](https://arxiv.org/pdf/1612.00249#page=10).

Since \(m_i\ge (1+L_i/h)/2\), \(m_i\le 1+\delta^{-1}\), and \(h\ge\delta\), summing the bins gives
\[
 \mathbb P(J\cap E\ne\varnothing)
 \le C_d\, \frac{\delta(\log(2/\delta))^{d-1}}
                 {\sqrt{(a+\delta)(1-a)}} .
 \tag{3}
\]
Here the weighted bin sum of \(j^2\) is bounded, because \(M/\sqrt\delta\) has the law of the norm supremum of a unit-duration Brownian motion. The endpoint factors are retained: \(\sum_{k=0}^{n-1}[(k+1)(n-k)]^{-1/2}\le C\). Summation of (3) yields (2).

## 2. Two angular queries sharing a time block

For fixed directions \(u,v\) with angular separation \(\alpha\in[0,\pi]\), one-dimensional Brownian motion has a unique maximizer almost surely. We show, uniformly in the directions,
\[
 \mathbb P(|T(u)-T(v)|\le r)\le C_d\exp(-c\alpha\log(1/r))
 \qquad(0<r<1/4). \tag{4}
\]
Use a grid step \(\delta=1/n\) first, and the overlapping length-\(2\delta\) blocks \(J=[a,a+2\delta]\) with \(a=k\delta,\ 0\le k\le n-2\). Every pair at distance \(\le\delta\) lies in one such block. The analogues of \(M,W_i,L_i\) above apply. If both maximizing times are in \(J\), both one-dimensional projections of each outside increment path satisfy \(u\cdot W_i(s),v\cdot W_i(s)\le2M\).

Put \(\widetilde\alpha=\min(\alpha,\pi/3)\) and \(p=\pi/(\pi-\widetilde\alpha)\in[1,3/2]\). If \(\alpha>\pi/3\), replace the joint confinement probability for each outside motion, conditionally on \(M\), by that for two projections with separation \(\pi/3\). This increases it by Slepian's Gaussian comparison: on finite time grids the variances and within-direction covariances stay fixed, and each cross covariance \(\cos\alpha\min(s,t)\) increases. Then use continuity on dense grids. When \(\alpha=0\) the half-plane bound is immediate by reflection.

For \(0<\widetilde\alpha\le\pi/3\), the two constraints, enlarged strictly to thresholds \(3M\), form in their two-dimensional span a translated wedge of opening \(\gamma=\pi-\widetilde\alpha\) with apex \(3M(u'+v')/(1+u'\cdot v')\), where \(u',v'\) are the two effective unit normals. Their translated starting distance to the apex is \(\le C M\). A plane Brownian motion starting at distance \(\rho\) from the apex in such a wedge survives time \(L\) with probability at most \(C\min(1,(\rho/\sqrt L)^p)\), uniformly for \(\gamma\in[2\pi/3,\pi]\). For completeness, scale to \(L=1\) and \(\rho\le1\). The [Dirichlet wedge kernel, Bañuelos–Smits (1997), Lemma 1](https://link.springer.com/content/pdf/10.1007/s004400050111.pdf#page=5) has terms proportional to \(e^{-(\rho^2+s^2)/2}I_{kp}(\rho s)\sin(kp\theta)\sin(kp\phi)\), \(k\ge1\), integrated with \(s\,ds\,d\phi\). Use the power series bound \(I_\nu(z)\le (z/2)^\nu e^z/\Gamma(\nu+1)\) and \(e^{-s^2/2+s}\le e\,e^{-s^2/4}\). After radial integration the absolute sum is at most \(C\sum_{k\ge1}\rho^{kp}\Gamma(kp/2+1)/\Gamma(kp+1)\le C'\rho^p\) by Stirling, uniformly on this compact \(p\)-range. For \(\rho>1\) use the trivial probability bound.

Hence the conditional bound for one outside path is \(C(M+\sqrt\delta)^p/(L_i+\delta)^{p/2}\), also for \(L_i=0\). The outside motions are conditionally independent given local increments. A uniform moment bound for \(M/\sqrt\delta\) gives
\[
 \mathbb P(T(u),T(v)\in J)
 \le C_d\,\frac{\delta^p}{[(L_1+\delta)(L_2+\delta)]^{p/2}}.
\]
The sum of the denominators' reciprocals over the blocks is \(O(\delta^{-1})\), uniformly for \(p\le3/2\), by splitting the sum at \(n/2\) and summing \(k^{-p/2}\). Thus the total is \(O_d(\delta^{p-1})\); \(p-1\ge c\alpha\) on all of \([0,\pi]\). Larger grid steps comparable to \(r\) give (4).

## 3. The angular pushforward and the time set

Let \(\mu\) be the time pushforward of normalized spherical measure \(\sigma\) under \(T\). The map is jointly measurable in the path and \(u\): \(T(u)\le a\) iff the maximum on \([0,a]\) equals the full maximum. Almost surely for \(\sigma\)-a.e. \(u\) the maximizing time is unique, by Fubini. Integrating (4) over \(u,v\), the angular separation has density proportional to \((\sin\alpha)^{d-2}\) on \((0,\pi)\), so
\[
 \mathbb E\big[(\mu\otimes\mu)\{|t-s|\le r\}\big]
 \le C_d(\log(1/r))^{-(d-1)}. \tag{5}
\]
In fact the order matches from below: each half-open time bin (last bin including 1) contributes its squared \(\mu\)-mass to the left at \(r=\delta\). The sum is at least \(1/N_\delta^{\rm grid}\) by Cauchy–Schwarz, so Jensen and (2) give the matching lower order. Conversely (5) and the same Cauchy–Schwarz inequality give the matching lower bound for \(\mathbb E N_\delta^{\rm grid}\).

Write \(m=d-1\), and use a sequence of grid sizes \(r_j=1/\lceil \exp(2^j)\rceil\), with \(\ell_j=\log(1/r_j)\asymp2^j\). Consider the joint law of the path and a \(\mu\)-sampled \(t\). From (5) and Markov, \(\mu(B(t,r_j))>\ell_j^{-m+\epsilon}\) has probability at most \(C_d\ell_j^{-\epsilon}\). If \(\mu(B(t,r_j))<\ell_j^{-m-\epsilon}\), the half-open grid cell containing \(t\) also has mass at most this threshold, taking closed balls (changing conventions only rescales radii); the combined mass of such cells is at most \(N_{r_j}^{\rm grid}\ell_j^{-m-\epsilon}\). Its expectation has the same summable bound by (2). Borel–Cantelli, a countable sequence of positive \(\epsilon\) tending to zero, Fubini and monotonic interpolation (since \(\log\ell_{j+1}/\log\ell_j\to1\)) prove the exact local exponent for \(\mu\), almost surely. In particular \(\mu\) is nonatomic.

The local exponent gives infinite \(g_s\)-measure for every \(s<m\) on any set carrying \(\mu\): for \(s<p<m\), restrict to a positive-mass set of centers with \(\mu(B(t,r))\le g_p(r)\) for all sufficiently small \(r\) with a common cutoff. The restricted measure has the same bound for covering sets meeting that set, by enclosing each in a ball centered there. Thus \(g_p\)-Hausdorff measure is positive, and \(g_s/g_p\to\infty\). On the upper side, the grid cover and Fatou in (2) give finite \(g_m\)-Hausdorff measure of \(E\), and hence zero \(g_s\)-measure for \(s>m\). Markov and Borel–Cantelli in (2) give \(N_{r_j}\le\ell_j^{m+\epsilon}\) eventually almost surely; interpolation gives the upper bound in (1). The lower \(g_s\)-measure bound forces the lower limit in (1), because any subsequence with \(N_r\le (\log(1/r))^{s'}\), \(s'<s<m\), would give zero \(g_s\)-measure.

## 4. Spatial contact and exposed sets; bridge transfer

At a fixed deterministic direction \(u\) almost surely there is \(c(u)>0\) such that
\[
 u\cdot(B_{T(u)}-B_t)\ \ge\ c(u)|T(u)-t|\qquad(0\le t\le1). \tag{6}
\]
Indeed by Denisov's decomposition at the maximum (see [Pitman (1999), Denisov decomposition at the Brownian minimum](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/view/48.html)), the normalized gaps on the two sides are standard Brownian meanders. [Imhof's absolute continuity relation (1984)](https://doi.org/10.1017/S0021900200028709) transfers the following almost sure fact for a \(\mathrm{BES}(3)\) process \(R\) started at zero. The probability that \(R\) hits radius \(2^{-k}\) or lower after time \(2^{-k-1}\) is at most \(2^{-k}\mathbb E[1/R_{2^{-k-1}}]=O(2^{-k/2})\), by the three-dimensional ball-hitting probability and the Markov property, including the case it is already below that radius. Thus eventually \(R_s\ge 2^{-k}\ge s\) on \([2^{-k-1},2^{-k}]\). Scaling the two meander lengths and using the unique maximum and continuity on the remaining compact time intervals gives (6). Fubini now guarantees (6) at \(\sigma\)-almost every \(u\), almost surely.

Write \(\nu=B_*\mu\), the spatial angular pushforward. For \(\sigma\)-almost every \(u\), let \(t=T(u)\), \(x=B_t\). From (6), every \(B_s\) within \(r\) of \(x\) has \(|s-t|\le r/c(u)\), so \(\nu(B(x,r))\le\mu(B(t,r/c(u)))\). In the other direction Brownian paths are almost surely Hölder of any fixed exponent \(\kappa<1/2\); hence \(\nu(B(x,r))\ge \mu(B(t,(r/C)^{1/\kappa}))\) with a finite sample-dependent \(C>0\). Neither change of \(r\) changes the logarithmic exponent, so \(\nu\) has the asserted exact local exponent. This measure is carried by exposed points, since a unique maximizing time implies a singleton maximizing face of the convex hull. Conversely all exposed points lie in \(F\) because a linear functional maximizing uniquely on the hull attains that value on the compact path. The same mass argument as in §3 gives the lower bounds for both spatial sets. For upper bounds, the Hölder image of a cover of \(E\) has diameters bounded by \(C\) times the \(\kappa\)-powers of the original diameters; this preserves the logarithmic inequalities, including finiteness at \(s=m\). This proves the theorem for motion.

For the zero-to-zero bridge, on \([0,q]\), for each rational \(q<1\), its law is absolutely continuous with respect to Brownian motion restricted to that interval (density \(p_{1-q}(B_q,0)/p_1(0,0)\)). Scaling gives all almost sure motion assertions on each such restricted path. Almost surely zero lies in the interior of the hull of the bridge's first half: this holds for motion on every positive-duration interval starting from zero, since finitely many deterministic sample times have positive probability of forming a simplex containing zero strictly, scaling fixes that probability, and Blumenthal's zero-one law applied to the decreasing small-time events makes it one. Then transfer by absolute continuity. By continuity at the terminal point zero, the entire last portion of the bridge stays strictly inside the first-half hull. On that sample path there is a rational \(q<1\) with the full and truncated convex hulls identical, all supporting times before \(q\), and consequently the same contact, exposed and angular-pushforward sets or measures. The countable absolutely continuous transfer proves the bridge assertions.