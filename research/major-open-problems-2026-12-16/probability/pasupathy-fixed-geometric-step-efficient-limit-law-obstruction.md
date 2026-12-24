# Fixed geometric step drops also preclude the efficient Gaussian limit law

Proposed proof, 18 December 2026; independently checked by a second internal reader. This is a distribution-only companion to the [raw anytime MSE obstruction](pasupathy-fixed-geometric-step-cramer-rao-obstruction.md) for [Pasupathy–Honnappa–Hunter (2019), Question 2, p. 309](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0046#page=3). It does not assume any uniform integrability of the errors. The same scalar Gaussian quadratic and the same adaptive schedule are used.

**Theorem.** Let \(Z_i\) be independent \(N(\theta,\sigma^2)\), \(\sigma>0\). From a fixed deterministic start, take the raw iterate \(X_{k+1}=(1-h_k)X_k+h_k Z_{k+1}\), where \(h_k\) is chosen from \(h_*\beta^{\mathbb Z_{\ge0}}\) using the first \(k\) observations and independent randomization, and \(h_{k+1}\le h_k\) almost surely. Here \(h_*>0\) and \(0<\beta<1\) are fixed. The set of parameters \(\theta\in\mathbb R\) at which
\[
 \sqrt k(X_k-\theta)\ \Longrightarrow\ N(0,\sigma^2)
 \tag{1}
\]
is meagre, in particular it contains no interval. We consider all deterministic sample counts, not a selected subsequence, stopping-time output, or averaged output.

## 1. A bounded energy on a grid hole

Give \(\Theta\) the uniform prior on an arbitrary nondegenerate compact interval \(I=[a,b]\), and include the independent random seed in the observation filtration. Let \(\overline Z_k\) be the sample mean, \(M_k=\mathbb E[\Theta\mid\mathcal F_k]\), and \(D_k=X_k-M_k\). The posterior is \(N(\overline Z_k,\sigma^2/k)\) truncated to \(I\). We prove that
\[
 \limsup_k\mathbb E\bigl[1-\exp(-kD_k^2)\bigr]\ge d_0>0
 \tag{2}
\]
for a constant depending on \(h_*,\beta,\sigma\) but not on \(I\) or the shrink rule.

Take \(m=(h_*\beta^j)^{-1}\to\infty\), \(\delta=(1-\beta)/8\), and the integer block
\([u,w]=[\lceil(1+\delta)m\rceil,\lfloor(1+2\delta)m\rfloor]\).
For every count \(k\) here and allowed step \(h\), either \(kh\ge1+\delta\) or \(kh\le(1+2\delta)\beta\le1-\delta\). With \(c_k=1/(k+1)\) and \(\kappa=\max(h,1/m)\), this gives
\[
 c_0\kappa \ \le\ s^2:=\sigma^2(1+1/k)(h-c_k)^2/\kappa\ \le C_0\kappa
 \tag{3}
\]
for positive constants and all sufficiently large \(m\). Indeed if \(h\le2/m\), then \(|h-c_k|\ge\delta/(2k)\ge\delta/(4m)\) and \(\kappa\le2/m\); otherwise \(\kappa=h\) and \(h-c_k\ge h/2\). The upper bound follows from \(h,c_k\le\kappa\).

Let \(f(x)=1-e^{-x^2}\), \(\kappa_k=\max(h_k,1/m)\) and
\[
 B_k=\frac{1}{m\kappa_k}\,f(D_k/\sqrt{\kappa_k}).
\]
This is bounded by one and nondecreasing as a function of \(1/\kappa_k\) for \(D_k\) fixed. Therefore the unknown next shrink can only increase the potential compared to using \(\kappa_k\) at time \(k+1\).

For a standard Gaussian \(G\), uniformly in \(k,h\) as above and all real \(x\),
\[
 \mathbb E f((1-h)x+sG)-f(x)\ge -C_1\kappa .
 \tag{4}
\]
In fact the effect of the centered Gaussian noise is bounded in absolute value by \(\tfrac12\|f''\|_\infty s^2\); the scaling change is \(O(h)\) uniformly on \(h\le1/2\) by differentiating \(f(ax)\) for \(1/2\le a\le1\), and bounded by one for \(h>1/2\). There are also constants \(x_0,b_0>0\) such that the left side of (4) is at least \(b_0\kappa\) when \(|x|\le x_0\). To see this, write \(\mu=(1-h)x\); the Gaussian expectation with variance \(v\) is \(1-(1+2v)^{-1/2}\exp(-\mu^2/(1+2v))\). Its variance derivative is bounded below by a positive constant for \(|\mu|\le1/2\) and \(0\le v\le C_0\max(h_*,1)\), since the derivative has the positive factor \(1-2\mu^2/(1+2v)\). The difference between \(f((1-h)x)\) and \(f(x)\) is bounded below by \(-2h x^2\) by the unit Lipschitz bound in \(x^2\). Use (3) and take \(x_0\) sufficiently small.

## 2. Conditional approximation and the stopped block

Call a sample mean good if \(\overline Z_k\in[a+m^{-1/4},b-m^{-1/4}]\). Stop at the first nongood index \(\tau\) in \([u,w+1]\), with \(\tau=\infty\) if none occurs. Since \(\Theta\) is in the interior almost surely and \(\overline Z_k\to\Theta\), \(\mathbb P(\tau\le w+1)\to0\). No independence between this event and the shrink decisions is used.

At a good index \(k\in[u,w]\), conditional on \(\mathcal F_k\), replacing the truncated posterior by the untruncated \(N(\overline Z_k,\sigma^2/k)\) changes the law of the next observation by total variation \(O(e^{-c\sqrt m})\), by the Gaussian tail bound and convolution with independent observation noise. In the untruncated model \(Z_{k+1}-\overline Z_k\) then has variance \(\sigma^2(1+1/k)\). Also \(|M_k-\overline Z_k|=O(e^{-c\sqrt m})\) at a good mean, by the normal first-moment tail estimate. On the conditional event \(|Z_{k+1}-\overline Z_k|\le m^{1/4}\), the next sample mean remains at distance at least \(\tfrac12m^{-1/4}\) inside \(I\), for all large \(m\). The same first-moment bound holds there at \(k+1\), and the complementary predictive event has probability \(O(e^{-c\sqrt m})\) under either conditional law.

In fact the exact update is
\[
 D_{k+1}=(1-h_k)D_k+(h_k-c_k)(Z_{k+1}-\overline Z_k)
    +(1-h_k)(M_k-\overline Z_k)-(M_{k+1}-\overline Z_{k+1}).
\]
Since \(f\) is bounded Lipschitz and \(1/\sqrt{\kappa_k}\le\sqrt m\), the preceding approximation shows that the conditional expected \(f(D_{k+1}/\sqrt{\kappa_k})\) differs from the Gaussian expectation in (4), at \(x=D_k/\sqrt{\kappa_k}\), by \(O(e^{-c'\sqrt m})\) uniformly at good states. This assertion includes transitions that stop the block at \(k+1\); their large-observation tail is already in the error bound. Divide by \(m\kappa_k\) and use the monotonicity at a shrink, (4), and its positive version on \(|x|\le x_0\). For a good state the resulting conditional drift of \(B_k\) is at least \(b_0/m-o(1/m)\) in that small region and at least \(-C_1/m-o(1/m)\) outside.

Write \(A_m=\max_{u\le k\le w+1}\mathbb E f(\sqrt k D_k)\). Since \(1/\sqrt{\kappa_k}\le\sqrt m\le\sqrt k\), the exceptional probability \(\mathbb P(|D_k|/\sqrt{\kappa_k}>x_0)\) is at most \(A_m/f(x_0)\). The stopped one-step increment of \(B_{k\wedge\tau}\) equals \(1_{\{\tau>k\}}(B_{k+1}-B_k)\). Summing its drift, using nonnegativity at the start, gives
\[
 \mathbb E B_{(w+1)\wedge\tau}\ge \frac{w-u+1}{m}
 \left[b_0-(b_0+C_1)\frac{A_m}{f(x_0)}-b_0\mathbb P(\tau\le w+1)-o(1)\right].
\]
On the other hand, the same expectation is at most \(A_m+\mathbb P(\tau\le w+1)\) by boundedness and the comparison to \(f(\sqrt kD_k)\) off the stopped event. Since the block length divided by \(m\) tends to \(\delta>0\), this proves (2). The error estimates can depend on \(I\) through how large an index is needed, but the positive lower constant does not.

## 3. Detecting the distributional gap

Conditional on the observations and seed, \(\sqrt k(\Theta-M_k)\) converges to \(N(0,\sigma^2)\) in total variation almost surely: standardize the truncated normal posterior and use that its standardized truncation endpoints diverge in both directions and its standardized mean adjustment vanishes. Dominated convergence followed by conditional characteristic functions then gives, uniformly in real \(t\),
\[
 \mathbb E e^{it\sqrt k(X_k-\Theta)}
   =e^{-\sigma^2t^2/2}\mathbb E e^{it\sqrt kD_k}+o(1).
\]
If the left side tended to the efficient Gaussian characteristic function, its nonvanishing would force \(\sqrt kD_k\to0\) in law, contradicting (2). A uniform local gap can be seen directly: \(f(z)=1-e^{-z^2}\) equals the integral of \(1-\cos(tz)\) against \(N(0,2)\) in \(t\). From (2), choose a fixed compact frequency window \([-T,T]\) whose omitted integral is less than \(d_0/4\). Along a subsequence, the characteristic function of \(\sqrt kD_k\) then has a real-part deficit bounded below at some frequency in that window. The displayed posterior identity transfers a positive deficit to the prior mixture of \(\sqrt k(X_k-\Theta)\), since the Gaussian factor is at least \(e^{-\sigma^2T^2/2}>0\) there. The resulting gap and window are independent of the choice of prior interval.

For each \(k\), the supremum over \([-T,T]\) of the absolute real characteristic-function discrepancy from \(N(0,\sigma^2)\) is a continuous function of \(\theta\). This follows from joint continuity in frequency and parameter by bounded convergence with the Gaussian observation density, then compactness of the window. For a tolerance smaller than the uniform mixture gap, the set on which all discrepancies from index \(\ell\) onward are at most that tolerance is closed with empty interior: any subinterval would give a contradictory uniform-prior mixture bound. A parameter satisfying (1) is in one of these closed sets, since weak convergence implies uniform characteristic-function convergence on compact windows by tightness. Their countable union is meagre. This completes the proof without any moment condition on the scaled errors. The related step-decay and adaptive convergence literature is distinguished in the [MSE companion](pasupathy-fixed-geometric-step-cramer-rao-obstruction.md).
