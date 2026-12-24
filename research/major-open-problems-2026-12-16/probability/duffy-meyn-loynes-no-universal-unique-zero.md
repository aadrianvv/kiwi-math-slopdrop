# A sharp information limit for estimating Loynes’ exponent

Proposed proof, 18 December 2026; independently checked by a second internal reader. [Duffy–Meyn (2011), Conjecture 1](https://mural.maynoothuniversity.ie/id/eprint/6216/1/KD-loynes-exponent.pdf#page=2) asks for a law-independent estimator with a speed-\(n\) LDP whose rate vanishes only at the true Loynes exponent. The stated broad extension to unbounded i.i.d. increments cannot hold, even with smooth laws, a common support gap around zero, all ordinary exponential moments, and a nondegenerate tail exponent as in their Theorem 1. In fact the rate of the empirical-MGF root is pointwise largest among all universally consistent estimators in the i.i.d. model class below. A nonunique-zero LDP and ordinary consistency remain possible and are not contradicted.

## 1. Statement

Write \(\mathcal C\) for the class of i.i.d. increment laws \(\mu\) with finite negative mean, both signs of positive probability, and \(\delta_\mu=\sup\{x\ge0:M_\mu(x)\le1\}\in(0,\infty)\), where \(M_\mu(x)=\mathbb E_\mu e^{xX}\). One may also require that the ordinary MGF be finite on a neighborhood of zero. An estimator sequence \(T_n\) is a common measurable rule on the first \(n\) increments (and any independent randomization); suppose \(T_n\to\delta_\nu\) in probability for every \(\nu\in\mathcal C\). Let \(I_\mu\) denote the already existing LDP rate of the empirical-MGF root, with the scalar formulas proved in the [Duffy–Williamson companion](duffy-williamson-loynes-rate-jump-criterion.md). Set
\[
 \gamma_\mu=\sup\{x>0:\mathbb E_\mu e^{t e^{xX}}<\infty\text{ for some }t>0\}.
\]
As usual, the empty supremum is zero.

**Theorem.** If \(T_n\) under \(\mu\) has a speed-\(n\) LDP on \([0,\infty]\) with rate \(J_\mu\), then
\[
 J_\mu(x)\le I_\mu(x)\qquad(0\le x\le\infty).
 \tag{1}
\]
In particular, if \(\gamma_\mu<\delta_\mu\), no such LDP has a unique zero: its rate must vanish throughout \([\gamma_\mu,\delta_\mu]\). Even without assuming an LDP, every fixed error neighborhood of a point of \((\gamma_\mu,\delta_\mu)\) has exponential cost zero under \(\mu\). The empirical-MGF root is ordinarily consistent throughout \(\mathcal C\), and attains (1) with equality. Thus it has a unique-zero rate at precisely the laws at which this is possible for a universally consistent estimator in \(\mathcal C\).

## 2. Information upper bound and its exact value

For any alternative \(\nu\in\mathcal C\), with \(x=\delta_\nu\) and \(H(\nu\mid\mu)<\infty\), let \(F_\varepsilon\) be a closed neighborhood of \(x\) with \(x\) in its relative interior. Consistency under \(\nu\) says \(q_n=\mathbb P_\nu(T_n\in F_\varepsilon)\to1\). With \(p_n=\mathbb P_\mu(T_n\in F_\varepsilon)\), binary data processing gives the classical Bahadur bound in the form
\[
 nH(\nu\mid\mu)\ge q_n\log(1/p_n)-\log2 .
 \tag{2}
\]
The independent randomization does not increase the input relative entropy. Thus \(\liminf_n n^{-1}\log p_n\ge-H(\nu\mid\mu)\). If the LDP holds, its upper bound on \(F_\varepsilon\) gives \(\inf_{F_\varepsilon}J_\mu\le H(\nu\mid\mu)\). Shrink closed metric neighborhoods in the compact space \([0,\infty]\); lower semicontinuity gives \(J_\mu(x)\le H(\nu\mid\mu)\). The same probability bound works for an open error neighborhood of \(x\), with no LDP assumed.

We now choose alternatives attaining the scalar costs, writing \(\delta=\delta_\mu,\gamma=\gamma_\mu\). In every nontrivial choice below, \(\nu\) retains both signs, has finite first moment, and satisfies \(M_\nu(x)=1\) at the requested \(x>0\). This equality gives **exactly** \(\delta_\nu=x\): strict convexity between 0 and \(x\) gives \(M_\nu(y)<1\) for \(0<y<x\), and the positive secant from such a \(y\) to \(x\) makes \(M_\nu(z)>1\) for \(z>x\) (an infinite value is allowed). The right derivative at zero, equal to the finite mean, is strictly negative by the secant to \(y\).

* For \(0<x<\min(\gamma,\delta)\), tilt \(\mu\) by \(\exp(t e^{xX})\). A double-exponential moment at a strictly larger level gives all these normalizing constants and positive ordinary exponential moments under the tilt. The objective \(t-\log\mathbb E_\mu e^{t e^{xX}}\) has positive derivative at zero, tends to minus infinity as \(t\to\infty\) by positive mass of \(e^{xX}\) above one, and is differentiable for finite \(t>0\). A maximizing \(t>0\) gives \(M_\nu(x)=1\). Its entropy is exactly \(J_+(x)=I_\mu(x)\).
* For \(x>\delta\), tilt instead by \(\exp(-t e^{xX})\). The objective \(-t-\log\mathbb E_\mu e^{-t e^{xX}}\) has strictly positive right derivative at zero, possibly infinite, and tends to minus infinity by positive mass of \(e^{xX}\) below one. Its interior maximizer gives \(M_\nu(x)=1\) and entropy \(J_-(x)=I_\mu(x)\). The tilt imposes all positive ordinary exponential moments. In both bullet points integrability on the negative side is preserved, since that side's tilting factor is bounded.
* For \(\gamma<x<\delta\), \(Y=e^{xX}\) has no positive exponential moment. There are \(R_j\to\infty\) with \(\log(1/\mu(X>R_j))=o(e^{xR_j})\); otherwise an eventual exponential bound on the right tail of \(Y\) would give such a moment. Set \(\mu_j=\mu(\,\cdot\,\mid X>R_j)\), and mix \(\nu_j=(1-\varepsilon_j)\mu+\varepsilon_j\mu_j\) with
\[
 \varepsilon_j=\frac{1-M_\mu(x)}{M_{\mu_j}(x)-M_\mu(x)}
             =O(e^{-xR_j}).
\]
All moments here are finite because \(x<\delta\). The mix has a finite MGF on a neighborhood of \(x\) by taking a finite original MGF level strictly above \(x\) and below \(\delta\). Its entropy is at most \(\varepsilon_j\log(1/\mu(X>R_j))\to0\), by convexity of relative entropy. Equation (2), with each alternative fixed while \(n\to\infty\), gives exponential cost zero at every such error neighborhood. In particular \(J_\mu(x)\le0=I_\mu(x)\).

At \(x=\delta\) use consistency under \(\mu\) itself. If \(\gamma<\delta\), the endpoint \(x=\gamma\) follows by lower semicontinuity from the zero interval on its right, also when \(\gamma=0\). For the other case at 0 and for \(\infty\), approach from the positive finite points through their scalar rates, which converge to the endpoint values of \(I_\mu\). Lower semicontinuity of \(J_\mu\) gives (1) at both endpoints. This completes the pointwise optimality statement. Ordinary consistency of the empirical root follows by the strong law at fixed levels just below and above \(\delta_\mu\), truncating when the upper expectation is infinite.

## 3. Failure inside a smooth, all-moment class with a common support gap

Here is a family that is explicitly within the strong light-tail conditions of Duffy–Meyn's Theorem 1. Let \(q\) be the even probability density proportional to
\(e^{-x^2-(|x|-1)^{-2}}1_{\{|x|>1\}}\).
Take as base density \(e^{-x}q(x)/\mathbb E_q e^X\). It is smooth, shares the known gap \([-1,1]\), has Gaussian-order right tail, and has all ordinary exponential moments. By evenness and strict increase of the even MGF of \(q\) on positive arguments, the base's positive root is 2 and its mean is negative. Its double-exponential threshold is zero. Fix any \(x\in(0,2)\). Let \(\varphi\) be a nonnegative nonzero smooth bump bounded by one and supported in \((0,1)\). Replace \(\mu_j\) in the preceding mixture by the normalized smooth reweighting proportional to \(\varphi(X-R_j)\,d\mu\). Its normalizer is at least \(\exp(-C R_j^2)\) for large \(R_j\), by Gaussian-order density and positivity of the bump on a fixed compact subinterval. Its entropy is at most the log reciprocal normalizer. With the same exact-root mixing rule the entropy still tends to zero. All alternatives are smooth, keep the same gap and finite exponential moments of every order, and have strictly negative mean and simple positive root \(x\). In particular the log-MGF is differentiable with positive derivative at that root. Thus even if consistency is asked only throughout this smooth class, every \(x\in[0,2]\) must be a zero of any speed-\(n\) LDP rate at the base.

This refutes the **unique-zero** demand of the open-ended conjecture on an unbounded unknown-law class of increments. It does not refute the stated bounded-support and finite-state positive cases, which restrict what the estimator must be consistent over. Neither weak consistency nor the existence of a speed-\(n\) LDP with a nonunique zero is refuted.

## 4. The explicit obstruction also holds when observing stationary workloads

For the smooth base and its alternatives in §3, let \(\pi_\mu,\pi_\nu\) denote the stationary workload laws of the corresponding Lindley recursion. The stationary initial workload can be realized from the past and is independent of future increments. Under either law, the workload has an exponentially bounded tail: for \(0<s<\delta_\nu\), the union bound over random-walk partial sums gives \(\mathbb P_\nu(W>w)\le e^{-sw}\sum_{k\ge1}M_\nu(s)^k\), and likewise for \(\mu\).

The base has an atom of positive mass \(b_0\) at zero, because under stationarity the next increment has positive probability of being below \(-W\) at every finite \(W\). Its positive workload density is the convolution of its increment density with \(\pi_\mu\), restricted to the positive line. For \(w\ge2\), the atom at zero gives a lower bound \(b_0\) times the base increment density at \(w\), thus at least \(c e^{-C(1+w^2)}\). On \(0<w<2\), integrate over workloads in \([4,5]\), which have positive base probability by the atom at zero and a positive arrival increment in that interval. The negative base increment density has a positive minimum on \([-5,-2]\), giving a uniform lower bound there too. Each alternative positive workload density is bounded above by its bounded increment density's supremum. Combined with the atom bound and its finite second moment, these estimates give \(H(\pi_\nu\mid\pi_\mu)<\infty\) for each fixed alternative. Indeed the positive part of its log density ratio is bounded by a constant times \(1+w^2\) on the positive half-line, and the atom contributes a finite term.

The observed stationary workload path is a measurable function of the initial workload and subsequent increments. Its relative entropy under the alternative versus the base is therefore at most \(H(\pi_\nu\mid\pi_\mu)+nH(\nu\mid\mu)\) for \(n\) time steps. The same binary argument applies with only a finite initial entropy cost, and again forces zero exponential error cost at each fixed alternative root \(x\in(0,2)\) under the smooth base. We do not assert the sharp full rate characterization for workload-only estimators.

## 5. Prior

The testing inequality is the classical Bahadur information bound (see [Shen (2001), Proposition 1](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A11n26.pdf#page=2), crediting Bahadur–Gupta–Zabell). [Kontoyiannis–Meyn (2008), Theorem 2.1](https://doi.org/10.1214/00-AAP492) use entropy collapse for ordinary estimates of heavy-tailed expectations and obtain positive screened rates using additional known moment information. This does not give a universal estimator on the unknown-law class here. [Duffy–Williamson (2015/2017), Theorems 3.2 and 7.2](https://arxiv.org/pdf/1511.02295#page=19) provide the empirical-root LDP and identify its possible nonunique zeros. The new steps here are the exact-root entropy alternatives, sharp pointwise comparison for **every** consistent estimator, and the explicit no-unique-zero consequence in the original broad i.i.d. setting.
