# A two-sided space-time capacity for additive Lévy processes

[Khoshnevisan–Xiao (2004), *Additive Lévy Processes: Capacity and Hausdorff Dimension*, Problem 3.11](https://www.stt.msu.edu/~xiaoyimi/Germany.pdf#page=8) asks when \(X(E)\) hits \(F\) for additive Lévy \(X\) and deterministic time and spatial targets; it is posed as a special case of space-time polarity. We give a quantitative two-sided comparison between actual hitting mass and a time-unweighted capacity for arbitrary Borel time-space targets under Lebesgue initial translation. Qualitative polarity in this setting is already a consequence of the 2009 augmented-process theorem, as explained below. It applies to arbitrary Lévy components under translation, including singular increments, jumps, and nonsymmetry, and concerns actual hit points, not the closure of the range. Fixed-start problems with a singular anchor are not claimed here.

Prior work includes [Khoshnevisan–Xiao–Zhong, *Measuring the range of an additive Lévy process* (2003), Proposition 3.2 and Lemma 4.2](https://www.stt.msu.edu/~xiaoyimi/AOP03.pdf#page=15) for the Lebesgue-translation partial orders and their multiparameter maximal argument; [Khoshnevisan–Xiao, *Harmonic analysis of additive Lévy processes* (2009), Theorems 1.1 and 2.1](https://arxiv.org/pdf/0706.4164#page=8) for all Borel spatial targets with the whole time range, including the application to a time-augmented field below; and [Khoshnevisan–Xiao, *Brownian motion and thermal capacity*](https://arxiv.org/abs/1104.3768) for the one-parameter Brownian thermal theory, building on Watson. Our energy allows measures on arbitrary joint time-space targets. In particular its diagonal limit retains regularized contributions missed by merely inserting a pointwise increment density at zero (as in the companion counterexample to removing symmetry in Problem 3.10).

**What is already known after time augmentation.** Apply the cited 2009 Theorem 1.1 to the additive field \(t\mapsto(t,X(t))\) and its spatial target \(G\). For any time shift \(u\in\mathbb R^N\), the admissible target times are \(s\ge u^+\), where \(u^+\) is the coordinatewise positive part of \(u\). Independent stationary increments anchored at \(u^-\) for the shifted field and at \(u^+\) for the unshifted field identify the two hit masses on this restricted target after integrating the spatial offset. For \(u<0\) coordinatewise the restricted target is the whole \(G\). Thus the augmented translated hit mass is positive exactly when \(P_\lambda(H_G)>0\). Moreover the augmented resolvent's time Fourier inversion adds exactly the factor \(e^{-\lVert s-t\rVert_1}\) to the nonnegative spatially mollified pair kernel in (1), with the usual Fourier normalization. On bounded time sets the factor is bounded away from zero, so by restriction to bounded boxes the prior resolvent capacity already detects the same polar sets. The new claim here is the quantitative comparison (3) for the time-unweighted kernel, with constants independent of the time span, and the accompanying direct actual-hit proof.

## Statement

Let \(X(t)=\sum_{j=1}^N X_j(t_j)\) for independent Lévy processes in \(\mathbb R^d\) started at zero. Write \(X^z=z+X\) and \(P_\lambda=\int_{\mathbb R^d}P_z\,dz\). For Borel \(G\subset\mathbb R_+^N\times\mathbb R^d\), put \(H_G=\{\exists(t,x)\in G:X^z(t)=x\}\). For a probability \(\mu\) carried by \(G\), let
\[
 \begin{split}
 \mathcal E_\epsilon(\mu)
 &=\iint \mathbb E\big[\varphi_\epsilon(X(s)-X(t)+x-y)\big]\,
                   \mu(dt\,dx)\mu(ds\,dy),\\
 \mathcal E(\mu)&=\lim_{\epsilon\downarrow0}\mathcal E_\epsilon(\mu),
 \qquad
 {\rm Cap}(G)=\left[\inf_{\mu\in\mathcal P(G)}\mathcal E(\mu)\right]^{-1}.
 \end{split}
 \tag{1}
\]
Here \(\varphi_\epsilon\) is the centered Gaussian density with covariance \(\epsilon I_d\). The limit exists in \([0,\infty]\), and the convention for an infinite infimum is capacity zero. Actually the energy is the explicit Fourier integral
\[
 \mathcal E(\mu)=(2\pi)^{-d}\int_{\mathbb R^d}d\xi\
       \mathbb E\left|\int e^{\,i\xi\cdot(X(t)-x)}\mu(dt\,dx)\right|^2 .
 \tag{2}
\]
The expectation in its integrand is deterministic, given by expanding the absolute square and using the Lévy characteristic exponent of each independent signed increment: for \(s_j-t_j\ge0\), the increment has exponent \((s_j-t_j)\Psi_j(\xi)\), and a negative time difference replaces \(\xi\) by \(-\xi\) and the difference by its absolute size (up to the harmless overall conjugation according to Fourier convention).

**Theorem.** For every Borel \(G\),
\[
 {\rm Cap}(G)\ \le\ P_\lambda(H_G)\ \le\ 16^N {\rm Cap}(G).
 \tag{3}
\]
In particular \(G=E\times F\) gives the quantitative bound for rectangular targets in the stated initial-law scope. If all its times have \(t_j\ge a_j>0\) and \(X(a)\) has a Lebesgue density positive almost everywhere, then
\[
 P_0(H_G)>0\quad\Longleftrightarrow\quad {\rm Cap}(G)>0.
 \tag{4}
\]
On all strictly positive Borel time sets it suffices to have such an anchor below every bounded-away-from-zero box (for example if \(X(a)\) has a positive density for each \(a\in(0,\infty)^N\)). On a coordinate face one may drop the inactive coordinates and use the same condition for the active processes there. The zero-time point is handled directly.

The event \(H_G\) is interpreted in the completed measure: evaluation of càdlàg paths at each coordinate time is jointly Borel, so projection gives an analytic event and permits a universally measurable selection of a hit point. We use this only under finite restrictions of \(P_\lambda\).

## 1. Gaussian smoothing and commuting orthants

For a fixed \(\mu\), set \(Z_\epsilon=\int\varphi_\epsilon(X^z(t)-x)\mu(dt\,dx)\). Integrating the initial translation gives
\[
 E_\lambda Z_\epsilon=1,\qquad
 E_\lambda Z_\epsilon^2=\mathcal E_{2\epsilon}(\mu).
 \tag{5}
\]
The second identity follows by the convolution of the two centered Gaussian kernels in the common translation variable. Fourier inversion of one Gaussian gives (2) with the integrand multiplied by \(e^{-\epsilon|\xi|^2/2}\) in \(\mathcal E_\epsilon\). The integrand is nonnegative because it is an expected square; hence \(\mathcal E_{2\epsilon}\le\mathcal E_\epsilon\uparrow\mathcal E\).

Work first on a bounded time box with strictly larger upper endpoints than those of \(G\). For each sign vector \(\pi\in\{+,-\}^N\), choose the corner having coordinate 0 for \(+\) and upper endpoint \(b_j\) for \(-\). Shift the initial translation to \(\zeta_\pi=X^z(\text{corner})\). Under \(P_\lambda\) this is a Lebesgue variable independent of the complete original paths, because for each path realization the transformation of \(z\) is a translation. The forward processes in the new oriented clocks are \(X_j(v)-X_j(0)\) for \(+\), and \(X_j(b_j-v)-X_j(b_j)\) for \(-\). At deterministic times the latter have the independent increments of the dual Lévy process. The raw time reversal may be left-continuous at a jump: only deterministic-time conditioning is asserted here. For such times the histories use original increments on one side of the time and are independent of future oriented increments on the other side. This can be checked first for finitely many times by independent increments and then for the histories, which are generated by countable time coordinates and their endpoint.

Let \(\mathcal F^\pi_t\) contain \(\zeta_\pi\) and the \(N\) independent oriented histories through the oriented time corresponding to \(t\), and put \(M^\pi(t)=E_\lambda[Z_\epsilon\mid\mathcal F^\pi_t]\). It is nonnegative. For deterministic \(t\), keeping in \(Z_\epsilon\) just terms with \(s\) in the forward orthant of \(\pi\) from \(t\) gives
\[
 M^\pi(t)\ \ge\int_{s\succeq_\pi t}
         \mathbb E[\varphi_\epsilon(X(s)-X(t)+X^z(t)-y)]
                     \,\mu(ds\,dy).
 \tag{6}
\]
The expectation acts on the increment law only; the observed \(X^z(t)\) is held fixed. This is the oriented Markov property from the independent increments just described, with no spatial symmetry required.

For any finite deterministic coordinate grids,
\(\|\sup_t M^\pi(t)\|_{L^2(P_\lambda)}\le 2^N\|Z_\epsilon\|_{L^2(P_\lambda)}\).
Indeed condition separately in each oriented coordinate, retaining the entire trajectories of the other coordinates and \(\zeta_\pi\); these projections commute by product independence and their product is expectation onto \(\mathcal F^\pi_t\). Positivity bounds the multivariable maximum by the iterated one-coordinate maxima, each of norm at most two by ordinary Doob. The \(\sigma\)-finite measure causes no issue: condition on \(\zeta_\pi\), apply the probability-space bounds, and integrate its Lebesgue variable. Take monotone limits of finite grids for a rational-grid supremum. This is the usual Cairoli/orthant device, here with an occupation measure jointly in time and space.

## 2. Upper bound with all equality faces retained

For the bounded box let \(H=H_G\cap\{|z|\le A\}\) have mass \(p\in(0,\infty)\), and let \(\mu\) be the conditional law of one measurable selected hit \((T,X^z(T))\) on \(H\). Use this deterministic probability in \(Z_\epsilon\). Choose rational vectors \(t_m\) coordinatewise **strictly above** \(T\) and tending to it. Then \(X^z(t_m)\to X^z(T)\) by the actual right-continuous versions. For every fixed \(s\), assign the sign \(+\) in coordinate \(j\) exactly when \(s_j>T_j\), and \(-\) when \(s_j\le T_j\). With this convention, including equality faces, \(s\succeq_\pi t_m\) for all large \(m\) in its assigned orthant. The smoothed law in (6) is continuous in the time differences and the spatial argument (independent stationary and stochastically continuous increments, tested against a bounded smooth Gaussian). Therefore Fatou on the assigned sets and then summing over the \(2^N\) orthants gives, on \(H\),
\[
 \int \mathbb E[\varphi_\epsilon(X(s)-X(T)+X^z(T)-y)]\,\mu(ds\,dy)
 \ \le\ \sum_\pi\sup_{t\ {\rm rational}}M^\pi(t),
\]
again using the increment law in the left integrand. This proof never evaluates a reversed-clock martingale at a random jump; all the estimates (6) were at deterministic rationals, and approaching from the right preserves actual values.

Integrating over \(H\) and using (5) and the maximal bound now yields
\[
 p\mathcal E_\epsilon(\mu)\le
     4^N\sqrt{p\,\mathcal E_{2\epsilon}(\mu)}
 \le 4^N\sqrt{p\,\mathcal E_\epsilon(\mu)} .
\]
Thus \(\mathcal E(\mu)\le16^N/p\). Let \(A\to\infty\), and for unbounded \(G\) first exhaust it by bounded time-space boxes, to obtain the right side of (3). These restrictions keep selected-hit laws finite and avoid assuming any moment bound on a random path's diameter.

## 3. Lower bound: restrict to one actual continuity compact

Suppose first \(G\) is compact and \(\mathcal E(\mu)<\infty\). Fix \(\eta>0\) small. In each coordinate, within a deterministic larger compact clock interval, delete open time strips of width \(\delta_{jk}\) on each side of every jump of magnitude \(>2^{-k}\) of \(X_j\), for each \(k\ge1\). Choose deterministic positive \(\delta_{jk}\) so that
\(\sum_{j,k}2\delta_{jk}\nu_j(\{|v|>2^{-k}\})<\eta\), where \(\nu_j\) is the Lévy measure. Let \(G_{\rm good}(\omega)\) be the subset of \(G\) whose coordinate times avoid all these strips. This is a random **compact** subset of \(G\), defined from the Lévy paths but not from \(z\), and every component path is continuous at the corresponding coordinate of every point in it. Indeed every nonzero jump is removed by one of the positive widths; at a time-zero endpoint right continuity relative to the nonnegative axis suffices. Consequently \(X^z(t)-x\) is continuous restricted to this same compact, for every \(z\); the distance
\[
 D(z,\omega)=\min_{(t,x)\in G_{\rm good}(\omega)}
                 |X^z(t)-x|
\]
is attained, with value \(+\infty\) when the compact is empty.

For each fixed deterministic \(t\) the probability of being deleted is at most \(\eta\) by the compound Poisson count of jumps above each threshold and the union bound. Integration in the initial translation yields **the same loss bound for the weighted occupation**, uniformly in \(\epsilon\):
\[
 E_\lambda\!\int_{G\setminus G_{\rm good}}\!\!
      \varphi_\epsilon(X^z(t)-x)\mu(dt\,dx)
  =\int \mathbb P(t\text{ deleted})\mu(dt\,dx)\le\eta .
 \tag{7}
\]
Thus excluding all jump locations entails no smoothing-dependent loss, regardless of \(\mu\) or any spatial singularity. For clarity all the sets are measurable: the above-threshold jumps have a measurable countable enumeration, the good set has closed sections in the compact \(G\), and events of the form \(D\le a\) are analytic (use attainment and projection), sufficient under the completed finite restrictions below.

Choose \(A<\infty\) such that the expected occupation loss from \(|z|>A\) is \(<\eta\) for all \(0<\epsilon\le1\). For fixed paths use that the unshifted field is bounded on this compact box almost surely and that spatial marks \(x\) are bounded; outside the large-radius event for the path supremum, the Gaussian shift integral over \(|z|>A\) is uniformly small as \(A\to\infty\). Next on \(D>\delta\), every good occupation summand has \(|X^z(t)-x|>\delta\), so its expected integral is bounded by the Gaussian mass outside radius \(\delta\), tending to zero as \(\epsilon\downarrow0\). Combining (5), (7) and these truncations, Cauchy–Schwarz gives
\[
 P_\lambda(|z|\le A,\ D\le\delta)
     \ge \frac{(1-2\eta-o_\epsilon(1))^2}{\mathcal E_{2\epsilon}(\mu)} .
\]
Let \(\epsilon\downarrow0\) at fixed \(\delta\), then \(\delta\downarrow0\) in that set of finite initial mass. The retained good compact was fixed before smoothing and the distance is attained there. Thus the limit event \(D=0\) is an actual hit, not the occurrence of some left-limit hit. Letting \(\eta\downarrow0\) gives \(P_\lambda(H_G)\ge 1/\mathcal E(\mu)\). Finally for general Borel \(G\), tightness gives compact subsets of \(G\) carrying arbitrarily nearly all of any such \(\mu\); normalized restriction increases each nonnegative-kernel energy by at most the reciprocal square of the retained mass. Taking these restrictions and then the energy infimum proves the left side of (3).

## 4. Fixed initial start and scope

If \(G\) has all time coordinates at least \(a_j>0\), subtract the coordinate times \(a_j\) from the parameter coordinates and use the future increments past the anchor \(X(a)\). Those increments are an independent fresh additive field; their pair-difference laws are unchanged from those in (1). Thus the shifted time-space target has the same energy. Under initial Lebesgue translation its starting translation still has Lebesgue law because integrating \(z+X(a)\) preserves Lebesgue measure. Under start zero that translation has the law of \(X(a)\). If its density is positive almost everywhere, the two hitting probabilities are positive for exactly the same targets, proving (4). A bounded-away-from-zero exhaustion handles Borel times with every coordinate positive, and the same argument applies after omitting identically zero coordinates on a face. No claim is made for singular fixed-start anchors, for which a Lebesgue-translation criterion need not detect deterministic support restrictions.

