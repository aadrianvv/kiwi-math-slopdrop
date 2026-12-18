# The sharp asymptotic Kennedy–Kertz variance prophet constant

Research manuscript. Independently checked internally; not externally refereed.

## 1. Result and exact old scope

Let \(X_1,\ldots,X_n\) be independent real random variables with \(\operatorname{Var}(X_i)\le \sigma^2<\infty\). Define \(M_n=\mathbb E\max_{i\le n}X_i\) and \(V_n=\sup_{1\le\tau\le n}\mathbb E X_\tau\), where the observer knows the laws and sees \(X_i\) in order. Write \(c_n\) for the least constant such that \(M_n-V_n\le c_n\sigma\sqrt{n-1}\). Then
\[
\boxed{\displaystyle\lim_{n\to\infty}c_n=\sqrt{\log2-\tfrac12}.} \tag{1}
\]
The upper bound below holds uniformly for every finite array, with \(c_n\le\sqrt{\log2-\tfrac12}+O((n-1)^{-1/6})\). The lower constant is prior, but we also give a self-contained matching construction. Deterministic shifts of each whole finite construction allow all observations to be nonnegative if required; the upper proof allows arbitrary means.

[Kennedy–Kertz, J. Appl. Probab. 34 (1997), 945–958](https://doi.org/10.2307/3215009) defined \(c_n\), proved \(c_n\le1/2\), and gave the lower \(\liminf c_n\ge\sqrt{\log2-1/2}\). See also their [publisher abstract](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/prophet-inequality-for-independent-random-variables-with-finite-variances/3543404F74C48EC96FE39812DAFB64B3). [Goldenshluger–Malinovsky–Zeevi, arXiv:2404.12949, May 2026 version, §1.2 and §6.2](https://arxiv.org/pdf/2404.12949#page=4) explicitly gives the original normalization \(\sigma\sqrt{n-1}\), quotes these two constants, and describes sharp results for this unbounded-support setting as open. Their own variance computations at fixed \(n\) concern iid single-threshold rules, not all optimal stopping for generally nonidentical independent observations. Targeted searches on the original title and numerical constant did not locate a sharp asymptotic theorem. We do not identify every finite \(c_n\) or claim sharpness of the error estimate above.

## 2. An exact upper bound for drift-compensated Poisson maxima

Let \(\mu\) be a finite nonnegative measure on time and positive marks \((t,y)\), with nonatomic time marginal, \(I=\int y^2\,d\mu<\infty\) and deterministic drift \(A(t)=\int_{s<t}y\,\mu(ds,dy)\). A Poisson process of intensity \(\mu\) offers reward \(y-A(t)\) at each point. If no positive reward occurs, take payoff zero. The expected maximum is bounded by
\[
\mathbb E\max(0,\max_{\rm points}(y-A(t)))
   \le \sqrt{I}\,\sqrt{\log2-\tfrac12}. \tag{2}
\]

Discard nonpositive rewards, retaining the submeasure \(\mu_+\), and attach independent uniform \([0,1]\) marks to break reward ties. Keep the old ranking by \(x=y-A(t)>0\), with the independent mark as tie breaker. Let \(L=\mu_+(\text{all})\). For a retained marked point put \(w=\exp[-\,\mu_+\{\text{rank strictly higher}\}]\), extending \(\mu_+\) by the uniform tie mark when using this notation. By the distributional transform (uniformly subdividing the rank interval of every atom) the rank tail mass is uniform Lebesgue on \([0,L]\) under this extended \(\mu_+\). Thus \(w\) has pushforward measure \(dw/w\) on \([e^{-L},1]\). By the elementary insertion formula for Poisson processes, \(w\) is the probability of no higher point after insertion; the expected maximum is \(\int w(y-A(t))\,d\mu_+\). This integral is zero if \(L=0\); otherwise decrease \(A(t)\) to the accumulated \(y\) from \(\mu_+\), and interchange the past/future integrals to get the upper bound
\[
\int y(w-S(t))\,d\mu_+,\qquad S(t)=\int_{u>t}w\,d\mu_+(u,y,w).
\]
Equality-time diagonals have measure zero since the time marginal is nonatomic. Cauchy–Schwarz bounds this by \(\sqrt{I}\) times the square root of \(J=\int (w-S)_+^2\,d\mu_+\).

Use the finite measure \(d\nu=w\,d\mu_+\). Its \(w\)-marginal is ordinary Lebesgue on \([e^{-L},1]\), and its \(S(t)\)-marginal is ordinary Lebesgue on \([0,1-e^{-L}]\) because its time marginal is nonatomic, and \(S(t)\) is precisely that marginal's tail mass. The identity
\[
J=\int\frac{(w-S)_+^2}{w}\,d\nu
  =\int_0^\infty\int {\bf 1}_{\{S<r\}}\,2(1-r/w)_+\,d\nu\,dr
\]
makes the optimal arrangement immediate. For each fixed \(r\), the event \(S<r\) has a prescribed \(\nu\)-mass, and the integrand weight is increasing in \(w\). It is therefore maximized by assigning that event to the largest \(w\)'s (subtract the value at the threshold to see this pointwise). The assignment \(S=1-w\) does so simultaneously for all \(r\). Consequently
\[
J\le\int_{e^{-L}}^1 (2w-1)_+^2\frac{dw}{w}
  \le\int_{1/2}^1(2w-1)^2\frac{dw}{w}=\log2-\tfrac12 .
\]
This proves (2) for all finite intensities, heterogeneous mark laws and time profiles.

## 3. Uniform reduction from exceptional positive observations

Take \(\sigma=1\) by scaling (zero variance is trivial) and \(N=n-1\). Replacing \(X_n\) by its mean changes \(M_n\) by at most \(\mathbb E|X_n-\mathbb E X_n|\le1\), and leaves \(V_n\) unchanged. Write the deterministic continuation values \(v_n=\mathbb EX_n,\ v_i=\mathbb E\max(X_i,v_{i+1})\), so \(V_n=v_1\). Let
\[
Y_i=\frac{(X_i-v_{i+1})_+}{\sqrt N},\quad
a_i=\mathbb E Y_i,\quad Z_i=(Y_i-a_i)_+,\qquad 1\le i\le N.
\]
Then \((X_i-v_1)_+/\sqrt N=(Y_i-\sum_{j\le i}a_j)_+\le(Z_i-\sum_{j<i}a_j)_+\). The final deterministic observation has nonpositive centered reward. Also \(\operatorname{Var}(Y_i)\le 1/N\): the positive-part map is \(1\)-Lipschitz and variance is half the expected squared difference of independent copies. Thus \(\mathbb E Z_i^2\le1/N\).

Fix \(\epsilon>0\), keep only the marks \(U_i=Z_i{\bf1}_{\{Z_i>\epsilon\}}\), and put \(m_i=\mathbb E U_i\), \(p_i=\mathbb P(U_i>0)\). Dropped marks contribute at most \(\epsilon\) to the normalized positive maximum, and we may decrease accumulated \(a_j\)'s to accumulated \(m_j\)'s since \(m_j\le\mathbb E Z_j\le a_j\). The normalized regret is bounded by
\[
N^{-1/2}+\epsilon+\mathbb E\max_{i\le N}\left(U_i-\sum_{j<i}m_j\right)_+ . \tag{3}
\]
Here \(\sum_i\mathbb E U_i^2\le1,\ p_i\le 1/(N\epsilon^2),\ \sum_i p_i\le\epsilon^{-2}\), and \(m_i\le1/(N\epsilon)\).

Independently at site \(i\), couple the Bernoulli count for \(U_i\) with a Poisson variable of mean \(p_i\), sharing the conditional mark if both counts equal one. The count mismatch probability in total is at most \(\sum_i p_i^2\le1/(N\epsilon^4)\). This elementary bound follows from the total variation between Bernoulli\((p)\) and Poisson\((p)\), \(p(1-e^{-p})\le p^2\). When a Poisson count exceeds one use independent conditional marks; no mark needs to be sampled for \(p_i=0\). The discrete maxima of the two arrays agree on the matching event, and each has second moment at most one since its square is bounded by the sum of all squared marks. Hence their expectations differ by at most \(2/(\sqrt N\,\epsilon^2)\) by Cauchy–Schwarz; no bounded marks are assumed.

Now spread the Poisson marks of site \(i\) independently uniformly in \((i-1,i)\), keeping all mark laws unchanged. This is a finite Poisson process with nonatomic time marginal and total second moment intensity at most one. The drift accumulated before the start of that interval is \(\sum_{j<i}m_j\), and throughout the interval its additional drift is at most \(m_i\le1/(N\epsilon)\). Thus the discrete Poisson maximum is at most its drift-compensated version of Section 2 plus \(1/(N\epsilon)\), pathwise. Combining with (2)–(3), uniformly over all laws,
\[
c_n\le\sqrt{\log2-\tfrac12}+\epsilon+N^{-1/2}
               +\frac{2}{\sqrt N\,\epsilon^2}+\frac1{N\epsilon}.
\]
Take \(\epsilon=N^{-1/6}\) to prove the asserted upper result. The reductions use the true dynamic continuation and retain variance after a second centering; an uncentered positive part alone would not control the total second moment.

## 4. Self-contained matching lower construction

Set \(L=\log2,\ C=\sqrt{L-1/2}\), and on the intensity coordinate \(q\in[0,L]\) let
\[
y(q)=(e^q-1)/C,\qquad A(q)=\int_0^q y(r)\,dr=(e^q-1-q)/C .
\]
Then \(\int_0^L y(q)^2dq=1\); the normalized positive reward \(x(q)=y(q)-A(q)=q/C\) increases strictly with \(q\). The expected largest reward of a rate-one Poisson process in this coordinate is
\[
\int_0^L (q/C)e^{-(L-q)}\,dq=(L-1+e^{-L})/C=C .
\]

Choose a partition \(0=q_0<\dots<q_N=L\) such that \(\int_{q_{i-1}}^{q_i}y(q)^2dq=1/N\), and let \(p_i=q_i-q_{i-1}\), \(y_i=(Np_i)^{-1/2}\). The maximum \(p_i\) tends to zero by continuity of the inverse of the strictly increasing cumulative integral, including at zero. The piecewise-constant \(y_i\) converges uniformly to \(y\), as \(y_i^2\) is the interval average of \(y^2\). Write \(m_i=p_i y_i\). Let \(B_i\) be independent Bernoulli\((p_i)\) variables and use observations in the order: deterministic initial zero, \(N\) independent observations \(X_i=\sqrt N(y_i B_i-\sum_{j\le i}m_j)\), and deterministic terminal \(-\sqrt N\sum_{j\le N}m_j\). Each random observation has variance \(N y_i^2 p_i(1-p_i)=1-p_i\le1\). Backward induction gives continuation value \(-\sqrt N\sum_{j<i}m_j\) just before \(X_i\): at \(X_i\) the continuation value for the following indices equals its failure value. Thus the optimal stopping value including the initial zero is exactly zero.

The normalized prophet maximum converges in expectation to the displayed Poisson maximum. Indeed, couple the Bernoulli indicators with the Poisson counts on these same intervals; the mismatch probability is \(\le\sum p_i^2\to0\), and all rewards are uniformly bounded by \(\sup y\). On matched configurations, \(y_i-\sum_{j\le i}m_j\) differs uniformly from \(y(q)-A(q)\) in that interval by \(o(1)\), using the uniform approximation of the mark and of its integral and the vanishing mesh. The deterministic zero outside the random observations gives the same zero floor. As the number of observations is \(n=N+2\), \(\sqrt N/\sqrt{n-1}\to1\), yielding the matching \(\liminf c_n\ge C\). This completes (1).
