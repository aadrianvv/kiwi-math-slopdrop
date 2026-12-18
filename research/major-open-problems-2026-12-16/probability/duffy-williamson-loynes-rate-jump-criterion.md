# The endpoint jump of the empirical Loynes-exponent rate function

Proposed proof, 18 December 2026; independently checked by a second internal reader. [Duffy–Williamson, *Estimating large deviation rate functions*, §7.2, following Theorem 7.2, p. 19](https://arxiv.org/pdf/1511.02295#page=19) (2015; revised 2017) leave open whether their empirical Loynes-exponent rate function can be discontinuous at its smallest zero. It can, even for a law with all ordinary exponential moments. The jump occurs exactly when a double-exponential integrability threshold is attained strictly below the true exponent. We use their existing estimator LDP and recover the positive-rate threshold of their Proposition 7.1. No new LDP or impossibility for other estimators is claimed here.

## 1. Statement

Let \(X\) have finite negative mean and both signs with positive probability. Put
\[
 M(x)=\mathbb E e^{xX},\qquad \delta=\sup\{x\ge0:M(x)\le1\}\in[0,\infty),\qquad
 \widehat\delta_n=\sup\{x\ge0:n^{-1}\sum_{i=1}^n e^{xX_i}\le1\},
\]
where \(X_i\) are i.i.d. Denote the Duffy–Williamson speed-\(n\) rate on \([0,\infty]\) by \(I\). Define
\[
 \gamma=\sup\{x>0:\mathbb E\exp(t e^{xX})<\infty\text{ for some }t>0\},\qquad
 \gamma_0=\min(\gamma,\delta),
\]
taking the empty supremum as zero. The set of positive levels in the supremum is downward closed. For \(x>0\), set
\[
 J_+(x)=\sup_{t\ge0}\{t-\log\mathbb E\exp(t e^{xX})\},\qquad
 J_-(x)=\sup_{t\ge0}\{-t-\log\mathbb E\exp(-t e^{xX})\}.
\]
Then \(\gamma_0\) is the smallest zero and, for positive finite \(x\),
\[
 I(x)=
 \begin{cases}
 J_+(x),&0<x<\gamma_0,\\
 0,&\gamma_0\le x\le\delta,\\
 J_-(x),&x>\delta .
 \end{cases} \tag{1}
\]
If \(\gamma_0>0\), the left limit at \(\gamma_0\) is exactly \(J_+(\gamma_0)\). In particular there is a discontinuity at the smallest zero if and only if
\[
 0<\gamma<\delta
 \quad\text{and}\quad
 \mathbb E\exp(t e^{\gamma X})<\infty\quad\text{for some }t>0.
 \tag{2}
\]
For completeness, \(I(0)=0\) when \(\gamma_0=0\); otherwise \(I(0)=\sup_{t\ge0}[-\log M(t)]\). Also \(I(\infty)=-\log\mathbb P(X\le0)\).

## 2. Extracting the scalar rates from the existing LDP

We use Duffy–Williamson Theorems 3.2 and 7.2(a): the estimator has the LDP on the extended half-line and \(I\) is nonincreasing below \(\delta\) and nondecreasing above it. For \(0<x<\delta\), \(M(x)<1\) by strict convexity on the finite interval to any larger admissible value. For \(x>\delta\), \(M(x)>1\) or is infinite by definition. The strong law at fixed bracketing levels (use lower bounded truncations when the positive expectation is infinite) gives \(\widehat\delta_n\to\delta\) almost surely (when \(\delta=0\), the lower bracketing side is vacuous). The LDP upper bound on closed neighborhoods then gives \(I(\delta)=0\) by lower semicontinuity.

Write \(Y_x=e^{xX}\) and \(\overline Y_{x,n}=n^{-1}\sum_i e^{xX_i}\). Convexity of each finite-sample MGF, with value one at zero, gives the two sandwiches
\[
 \{\overline Y_{x,n}>1\}\subseteq\{\widehat\delta_n\le x\}\subseteq\{\overline Y_{x,n}\ge1\},
 \qquad
 \{\overline Y_{x,n}<1\}\subseteq\{\widehat\delta_n\ge x\}\subseteq\{\overline Y_{x,n}\le1\}.
 \tag{3}
\]
The weak inequalities intentionally accommodate samples with equality, including all-zero observations.

For \(0<x<\gamma_0\), \(Y_x\) has an exponential moment and mean less than one. Its support has points below and above one, so the ordinary Cramér transform is finite and continuous at the interior location 1, even for a discrete law. The two upper-tail events in (3) have the same exponential cost \(J_+(x)\), by the open and closed Cramér bounds. To extract a **pointwise** estimator rate, the LDP upper bound on \([0,x]\) gives \(I(x)\le J_+(x)\), by monotonicity. The lower bound on the relatively open \([0,x+\varepsilon)\) and the tail estimate at \(x+\varepsilon\) give \(J_+(x+\varepsilon)\le I(x)\). Indeed the infimum on that open set is at most \(I(x)\), while the open-set probability is at most the closed lower-tail probability at \(x+\varepsilon\). For \(x<\gamma_0\), \(J_+\) is continuous in a neighborhood of \(x\): the optimizing \(t\)'s can be restricted to a common compact interval because \(\mathbb P(Y_{x'}\ge1+\eta)\ge p>0\) for \(x'\) in that neighborhood and suitable \(\eta,p\); the objective there is bounded above by \(-\eta t-\log p\). On bounded tilt intervals, continuity of the expectation follows by domination using a double-exponential moment at a strictly larger level \(y>x'\). The resulting squeeze proves the first line of (1) and its positivity.

For \(x>\delta\), \(J_-(x)\) is the cost of both lower-tail events for \(\overline Y_{x,n}\) in (3), even if \(\mathbb E Y_x=\infty\). The exponential Chebyshev bound gives the closed upper probability estimate. For the matching open lower estimate, tilt by \(\exp(-t Y_x)\) with \(t>0\); the tilted expectation of \(Y_x\) decreases continuously from its original expectation (possibly infinite) to its essential infimum, strictly below one. Hence a finite positive tilt realizes mean one, and slightly larger tilts realize means just below one. The law of large numbers in those tilted laws and the likelihood factor yield the cost \(J_-(x)\) by letting the tilted mean approach one. This argument needs neither a density nor a positive exponential moment for \(Y_x\). The optimizing negative tilts are again bounded locally in \(x\), this time by the uniform positive mass of \(Y_{x'}\le1-\eta\); their integrands are bounded by one. Thus \(J_-\) is continuous for \(x>\delta\). The LDP upper bound on \([x,\infty]\) and lower bound on \((x-\varepsilon,\infty]\), using the second sandwich, give the same pointwise squeeze, now \(J_-(x-\varepsilon)\le I(x)\le J_-(x)\).

If \(\gamma<x<\delta\), \(Y_x\) has no positive exponential moment. There are \(z_j\to\infty\) with \(-\log\mathbb P(Y_x>z_j)=o(z_j)\): a positive eventual linear lower bound on that logarithm would give an exponential moment. At \(n_j=\lfloor z_j/2\rfloor\), one such observation ensures \(\overline Y_{x,n_j}>1\), with probability \(\exp[-o(n_j)]\). The LDP upper bound on the closed \([0,x]\) forces \(\inf_{[0,x]}I=0\), hence \(I(x)=0\) by monotonicity. This length-subsequence argument does **not** assume a regular right tail or assert a pointwise tail limit at the critical count. Lower semicontinuity and nonnegativity give \(I(\gamma)=0\) when \(\gamma<\delta\), by approaching from \(x>\gamma\). Together with \(I(\delta)=0\) these give the middle line of (1).

For \(I(0)\) when \(\gamma_0>0\), substitute \(W_x=(e^{xX}-1)/x\) in the first rate formula. Then \(J_+(x)=\sup_{t\ge0}[-\log\mathbb E e^{tW_x}]\to\sup_{t\ge0}[-\log M(t)]\), since \(W_x\downarrow X\) as \(x\downarrow0\), with domination for each fixed tilt by a double-exponential moment at a larger positive level. For \(I(\infty)\), the second formula gives \(J_-(x)\le-\log\mathbb P(X\le0)\); for fixed \(t>0\) its objective tends to \(-t-\log[\mathbb P(X<0)+e^{-t}\mathbb P(X=0)]\). Let \(t\downarrow0\). In each case monotonicity together with lower semicontinuity identifies the endpoint rate with the indicated limit.

## 3. The jump and an explicit example

As \(x\uparrow\gamma_0>0\), the compact bound on maximizing positive tilts from §2 still holds, using a fixed positive mass of \(X\) above some positive value. For a fixed \(t\), \(\mathbb E e^{tY_x}\to \mathbb E e^{tY_{\gamma_0}}\) in the extended sense by monotone convergence on \(X\ge0\) and bounded convergence on \(X<0\). This gives \(\liminf_{x\uparrow\gamma_0} J_+(x)\ge J_+(\gamma_0)\). Conversely take a convergent subsequence of approximate optimizing tilts on the common compact interval; Fatou on the jointly varying integrand gives the opposite limsup inequality. Thus the jump size is precisely \(J_+(\gamma_0)\).

When \(\gamma_0=\delta>0\), some positive double-exponential moment below \(\delta\) implies all ordinary positive exponential moments of \(X\). Therefore \(M(\delta)=1\), and \(J_+(\delta)=0\) by Jensen. When \(\gamma_0=\gamma<\delta\), \(M(\gamma)<1\). If there is no positive exponential moment for \(Y_\gamma\), all nonzero tilt objectives are minus infinity, so \(J_+(\gamma)=0\); if there is a moment, the derivative of the objective at zero is \(1-M(\gamma)>0\), so \(J_+(\gamma)>0\). This proves (2).

Take \(X=-\log4\) with probability \(3/4\), and \(X=\log(1+E)\) otherwise, with \(E\) standard exponential. Then \(M(1)=11/16<1\), so the mean is negative (by Jensen) and the true exponent exceeds one. All ordinary positive moments are finite. The double-exponential threshold is \(\gamma=1\), attained, since \(e^X\) on the positive branch is \(1+E\), while \((1+E)^x\) has no exponential moment for \(x>1\). The rate has \(I(1)=0\) with strictly positive left limit
\[
 \sup_{0\le t<1}\left[t-\log\left(\frac34 e^{t/4}+\frac14\frac{e^t}{1-t}\right)\right]>0.
\]
This answers the question left after Theorem 7.2(d). The earlier [Duffy–Meyn (2011) conjecture](https://arxiv.org/abs/0910.5431) asks about existence of effective estimators under broad increment models. The zero interval and jump here concern only the empirical-MGF root estimator in the later paper; they do not exclude other methods.
