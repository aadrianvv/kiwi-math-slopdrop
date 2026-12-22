# Sharp Cramér tails for the refreshing walk on arbitrary time sets

For \(t\ge0\), let \(X_i(t)\) be independently rate-one refreshed copies of a real law \(\nu\) of mean zero and variance one, with \(\mathbb E e^{a|X_i(0)|}<\infty\) for some \(a>0\), and put \(S_n(t)=\sum_{i\le n}X_i(t)\). Write \(\psi(\lambda)=\log\mathbb E e^{\lambda X_i(0)}\), choose any \(0<\lambda_*<a\), and let \(y_*=\psi'(\lambda_*)>0\). For \(0<y\le y_*\), let \(\lambda(y)\) solve \(\psi'(\lambda)=y\) and \(I(y)=\lambda(y)y-\psi(\lambda(y))\). Then uniformly over nonempty deterministic \(E\subset[0,1]\), all sufficiently large \(n\), and \(1\le z\le y_*\sqrt n\),
\[
 \boxed{\quad
 \mathbb P\left\{\sup_{t\in E}S_n(t)\ge z\sqrt n\right\}
 \asymp_{\nu,\lambda_*}
 K_E(z^{-2})\,z^{-1}\exp[-nI(z/\sqrt n)] .
 \quad}                                                         \tag{1}
\]
Here \(K_E(r)\) is the maximum cardinality of an \(r\)-separated subset.

In particular the Gaussian-tail estimate of [Khoshnevisan–Levin–Méndez-Hernández, PTRF 134 (2006), Theorem 1.2, printed p. 386](https://link.springer.com/content/pdf/10.1007/s00440-005-0435-6.pdf#page=4) **holds asymptotically for Rademacher increments**, the specific example they mention in [Problem 9.1, printed p. 413](https://link.springer.com/content/pdf/10.1007/s00440-005-0435-6.pdf#page=31). More generally, among the exponential-moment laws above, their printed range \(z_n\to\infty,\ z_n=o(n^{1/4})\) admits the Gaussian-tail comparison for every such sequence exactly when the third moment vanishes. A nonzero third moment refutes the literal Gaussian estimate even for bounded two-point laws and a singleton time set. The asymptotic statement avoids immaterial finite initial thresholds outside the support of a bounded walk. Problem 9.1's distinct Hausdorff-dimension clause is answered by a strong coupling in the accompanying lower-envelope manuscript. The finite-variance recurrence question is not claimed here.

**Prior scope.** The 2006 Gaussian theorem and the earlier [KLM dynamical Gaussian paper](https://arxiv.org/abs/math/0307346) give the same time-entropy scale in their Gaussian regime. The single-time exponential tilting and prefactor below are classical; the new point is their uniform combination with the two-time tilt and a stopped occupation bound in the non-Gaussian refreshing model, even in a fixed positive range of linear deviations. Focused searches for the Rademacher/non-Gaussian dynamic theorem and Cramér-corrected packing bounds located no direct prior.

## 1. One and two times, with the prefactor

Put \(y=z/\sqrt n\), \(\lambda=\lambda(y)\), and \(p_n=z^{-1}e^{-nI(y)}\). Strict positivity and compactness of the tilted variance give \(\lambda\asymp y\) on this range, and the tilted third absolute moments are uniformly bounded. After a one-coordinate tilt by \(\lambda\), Berry–Esseen bounds the probability in every interval of length \(1/\lambda\) for the \(n\)-sum by \(C/(\lambda\sqrt n)\), uniformly over the interval's location. Strip the half-line \([ny,\infty)\) into intervals of this size and undo the tilt. A strip numbered \(j\) contributes at most \(C e^{-j} e^{-nI(y)}/(\lambda\sqrt n)\), giving the upper bound \(Cp_n\). For the lower bound use a strip \([ny,ny+B/\lambda]\) at the exact tilted mean. For sufficiently large fixed \(B\) and \(z\ge z_0(B)\), its normal probability is at least \(cB/(\lambda\sqrt n)\), dominating the Berry–Esseen error \(C/\sqrt n\) uniformly for \(\lambda\le\lambda_*\); the untilting factor inside the strip is at least \(e^{-B}\). For bounded \(z\ge1\), the ordinary central limit theorem gives both bounds after adjusting constants. Thus the one-time probability is comparable to \(p_n\).

For two times at separation \(s\in[0,1]\), let \(q=1-e^{-s}\). The average of an individual coordinate's two values has law \((1-q)\nu+q\,\operatorname{Law}((X+X')/2)\), for independent \(X,X'\sim\nu\); call its mgf \(M_q\). Writing \(M=e^\psi\), strict convexity and the variance at zero give, uniformly for \(0\le\lambda\le\lambda_*\),
\[
 M_q(\lambda)/M(\lambda)
 =1-q\,[1-e^{2\psi(\lambda/2)-\psi(\lambda)}]
 \le \exp[-c_1 q\lambda^2].
\]
The tilted variance of this mixture is bounded below uniformly in \(q\in[0,1]\) and \(\lambda\in[0,\lambda_*]\), and its third absolute moments are uniformly bounded. Use the same Berry–Esseen strip upper estimate, with the original \(\lambda\) and without needing the tilted mean to be at \(ny\). If both sums exceed \(ny\) then so does their average. This gives
\[
 \mathbb P(S_n(t),S_n(t+s)\ge ny) \le C p_n\exp[-c_2 z^2s].       \tag{2}
\]
On a maximal \(z^{-2}\)-separated subset of \(E\), the number of individual exceedances has mean comparable to \(K_E(z^{-2})p_n\) and second moment at most a constant times that mean by summing (2) by the index-distance. The second moment inequality proves the lower bound of (1).

## 2. First hit and the upper bound

Write \(h=z^{-2}\). Among all jump configurations on \([0,1]\), call one bad if it has both \(S_n\ge ny\) and \(\sum_iX_i^2>Dn\), where \(D\) is a sufficiently large fixed constant. Include the initial configuration. For each deterministic configuration of clock times, at each of these selected instants the coordinate vector under the mark law has product law \(\nu^{\otimes n}\). The probability of the bad event at one such sample is bounded by \(e^{-nI(y)}\) times its tilted product probability of \(\sum_i X_i^2>Dn\). Uniformly under the one-coordinate \(\lambda\)-tilt, \(\mathbb E_\lambda e^{b|X|}\le C\) for small fixed \(b>0\). Split off \(\max_i |X_i|>\sqrt n\), of probability at most \(Cn e^{-b\sqrt n}\). Set \(\theta=b/(2\sqrt n)\); the truncated one-coordinate \(\mathbb E_\lambda e^{\theta X^2\mathbf1_{\{|X|\le\sqrt n\}}}\le1+C\theta\), since \(\theta X^2\le (b/2)|X|\) on the truncation. Exponential Markov with \(D>C\) gives a further \(e^{-c_3\sqrt n}\) bound. Summing over the conditional jump instants and averaging the number of clocks shows that the probability of any bad high configuration on \([0,1]\) is at most
\[
 C(1+n)^2 e^{-c_4\sqrt n}e^{-nI(y)}=o(p_n)
\]
uniformly in the claimed range.

In a specified interval of length at most \(2h\) stop at the first time \(\sigma\) with \(S_n(\sigma)\ge ny\) and \(\sum_iX_i(\sigma)^2\le Dn\), if one exists. This is an ordinary stopping time of the finite-rate marked-clock process, and the first hit exists on that event since the process has finitely many right-continuous steps. For \(0\le u\le h\), conditional on the stopped configuration \(x\), the coordinates at \(\sigma+u\) are independent, each equal to its old value with probability \(e^{-u}\) and an independent equilibrium draw otherwise. Thus \(S_n(\sigma+u)\) has conditional mean at least \(ny-nyh=ny-\sqrt n/z\) and variance at most \(Cnh=Cn/z^2\). Chebyshev gives a conditional probability at least \(1/2\) of exceeding \(ny-D'\sqrt n/z\) at each such \(u\), for a fixed \(D'\). The expected occupation over \([\sigma,\sigma+h]\) conditional on a hit is therefore at least \(h/2\). This random interval is contained in the original interval stretched by \(h\), of total length at most \(3h\). At each deterministic time there, the one-time exceedance probability for the decreased threshold is at most \(Cp_n\): for large \(z\), the new normalized threshold is \(z-D'/z\) and
\[
 n[I(y)-I(y-D'/(z\sqrt n))]\le n\lambda D'/(z\sqrt n)\le C D'.
\]
Stationarity and the one-time bound therefore give probability at most \(Cp_n\) of a hit in the original interval. For bounded \(z\), \(p_n\) is bounded below and this assertion needs no stopping argument. A maximal separated set covers \(E\) by at most \(K_E(h)\) intervals of length \(2h\); add the bad-configuration bound to prove (1).

The argument may be read first for compact \(E\). For an arbitrary deterministic \(E\), taking its closure leaves the time supremum unchanged almost surely. A right-continuous finite-step path can acquire a new value on the closure only at a jump lying in the deterministic set of points of the closure that are isolated to the right, including endpoint 1. Those points are countable (associate a rational in the right gap), and the clocks have no jumps at a fixed time. The closure has packing numbers comparable to those of \(E\). This also supplies completed measurability without imposing a topological assumption on \(E\).

Finally \(I(y)=y^2/2-\mathbb E[X^3]y^3/6+O(y^4)\) by analytic inversion of \(\psi'\) near zero. If the third moment is zero then \(nI(y)=z^2/2+o(1)\) throughout the printed asymptotic range, so (1) gives the desired Gaussian-tail comparison. If it is nonzero, take \(z_n=n^{1/5}\) and \(E=\{0\}\); the discrepancy of exponents grows with the sign of the third moment, so one of the two comparisons fails. Centering and normalizing a Bernoulli variable of parameter \(1/3\) gives, for example, a bounded law for which the Gaussian upper estimate fails.