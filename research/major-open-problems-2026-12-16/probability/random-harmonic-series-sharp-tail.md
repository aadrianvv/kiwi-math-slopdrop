# Exact upper tails of finite and infinite random harmonic series

Let \(\varepsilon_k\) be independent uniform signs and \(X_n=\sum_{k\le n}\varepsilon_k/k\), with the almost-sure limit \(X_\infty\). [Clément C., June 2016, *Tail bound for the truncated random harmonic series*](https://math.stackexchange.com/questions/1822574/tail-bound-for-the-truncated-random-harmonic-series) asks for \(\Pr(X_n\ge\delta\log n)\). [Kucheryavy–Sawin, May 2025](https://mathoverflow.net/questions/492193/tail-distribution-for-linear-sum-of-independent-bernoulli-random-variables) revisit the double-exponential order and suggest the log-cosh Riemann-sum upper bound for the sharp logarithmic constant. The general comparison bounds of [Montgomery-Smith (1990)](https://stephenmontgomerysmith.github.io/preprints/tail.pdf#page=2) also give the double-exponential character. The statement here gives a relative equivalent, including its prefactor, and covers the \(\delta=1\) endpoint. Targeted searches did not locate an exact equivalent in these models; no claim for the regime of vanishing distance to the finite maximum. The exponential-tilt/local-limit strategy is classical, e.g. [Chaganty–Sethuraman (1993)](https://doi.org/10.1214/aop/1176989136); the application below proves the microscopic local limit directly and computes the harmonic constants.

Let \(\gamma\) be Euler's constant and
\[
 c_0=2\gamma+\log(4/\pi),\qquad
 J(w)=\int_0^w \frac{\tanh z}{z}\,dz .
\]
**Theorem.** Fix \(a>0\); let \(x=x_n\to\infty\) with \(n\to\infty\) and \(x\le\log n+\gamma-a\). Let \(s\) be the unique positive solution of
\[
                 x=\log s+c_0-J(s/n),\qquad w=s/n .
\]
Then
\[
  \Pr(X_n\ge x)\ \sim\
  \frac{\sqrt{\cosh w}}{\sqrt{\pi s(1-\tanh w)}}\,
                    \exp\{-s+n\log\cosh w\}.                          \tag{1}
\]
The same equivalent holds with \(>\). In the infinite case use \(s=e^{x-c_0}\), \(w=0\), and omit the \(n\log\cosh w\) term; thus
\[
  \Pr(X_\infty\ge x)\sim
  \frac{\exp(-\kappa e^x)}{\sqrt{\pi\kappa e^x}},
  \qquad \kappa=e^{-c_0}=\frac{\pi}{4}e^{-2\gamma}.                      \tag{2}
\]
Equivalents for the finite case hold along every sequence under the displayed fixed-gap assumption.

For fixed \(0<\delta<1\), (1) implies \(\log \Pr(X_n\ge \delta\log n)\sim -\kappa n^\delta\); the full relative equivalent uses the implicit \(s\) in (1). One cannot in general substitute \(\kappa n^\delta\) into the exponential for a relative equivalent, since the finite-truncation cumulant terms can grow. At \(\delta=1\), let \(w_*>0\) solve
\(\int_{w_*}^\infty (1-\tanh z)\,dz/z=\gamma\), so \(s=w_* n\) exactly. Then
\[
 \Pr(X_n\ge\log n)\sim
 \frac{\sqrt{\cosh w_*}}{\sqrt{\pi w_* n(1-\tanh w_*)}}
 e^{-n(w_*-\log\cosh w_*)}.
\]
For \(\delta>1\) the probability is eventually zero since \(\max X_n=\log n+\gamma+o(1)\).

## 1. Center and cumulant with the finite-truncation term

Write \(K_n(s)=\sum_{k\le n}\log\cosh(s/k)\), with \(n=\infty\) allowed. The infinite product gives the moment generating function: for each real \(s\) the partial exponents have uniformly bounded \(L^2\) norms, since \(\log\cosh(2s/k)=O_s(k^{-2})\), which gives uniform integrability on passage to the limit. All derivatives used below converge locally by the same quadratic-tail estimates.

Here are elementary constants and remainder details. For \(u>0\) define
\[
 f(u)=\log\cosh(1/u)-e^{-u}/u,\qquad
 g(u)=(\tanh(1/u)-e^{-u})/u .
\]
They extend smoothly through zero with \(f(0)=1-\log 2,\ g(0)=1\), and both the functions and the needed first two derivatives are integrable at infinity, by Taylor expansion there. With \(\int\) over \((0,\infty)\), \(u f'(u)=-g(u)+e^{-u}\) gives \(\int f=\int g-1\). Also
\[
 \int g=\gamma+\int_0^\infty
               \frac{\tanh z-{\bf1}_{z\ge1}}z\,dz
        =\gamma-\int_0^\infty\log z\,\operatorname{sech}^2 z\,dz=c_0.
\]
Here \(\int_0^\infty({\bf1}_{u\le1}-e^{-u})\,du/u=\gamma\) follows by integration by parts from \(-\Gamma'(1)=\gamma\). For the second integral, evaluate the derivative at \(v=0\) of
\(\int_0^\infty z^v\operatorname{sech}^2 z\,dz
 =2^{1-v}\Gamma(1+v)(1-2^{1-v})\zeta(v)\).
The identity follows by the exponential expansion first for \(\Re v>1\), and analytically continues to a neighborhood of zero by the integral (the product has the usual removable singularity at \(v=1\)). Its value at zero is one and its derivative is \(\log(\pi/4)-\gamma\) using \(\zeta(0)=-1/2,\ \zeta'(0)=-(\log 2\pi)/2\).

Euler–Maclaurin with the integrable second derivatives gives
\[
 \sum_{k\ge1} f(k/s)=s(c_0-1)-f(0)/2+O(s^{-1}),\quad
 \frac1s\sum_{k\ge1} g(k/s)=c_0-\frac{g(0)}{2s}+O(s^{-2}).
\]
Because \(\sum_{k\ge1}e^{-k/s}/k=-\log(1-e^{-1/s})
 =\log s+1/(2s)+O(s^{-2})\), this yields
\[
 K_\infty(s)=s(\log s+c_0-1)+\tfrac12\log2+O(s^{-1}),\qquad
 K_\infty'(s)=\log s+c_0+O(s^{-2}).                                    \tag{3}
\]
For the truncation, let \(L(w)=\int_1^\infty\log\cosh(w/y)\,dy\). A direct endpoint Euler–Maclaurin applied from \(y=1\) to infinity gives, uniformly for \(w\) in any bounded interval,
\[
 \sum_{k>n}\log\cosh(s/k)=n L(w)-\tfrac12\log\cosh w+O(n^{-1}),
 \qquad
 \sum_{k>n}\frac{\tanh(s/k)}k=L'(w)+O(n^{-1}).
\]
Indeed the two requisite integrands and their \(y\)-derivatives through order two have integrable bounds uniform in bounded \(w\). Substitution and integration by parts give \(L'(w)=J(w)\) and \(L(w)=wJ(w)-\log\cosh w\).

The proposed center is unique because \(\log s+c_0-J(s/n)\) has derivative \((1-\tanh(s/n))/s>0\), tends to \(-\infty\) at zero, and tends to \(\log n+\gamma\) at infinity. For the latter use \(J(w)-\log w\to c_0-\gamma\) as just computed. Since \(x\to\infty\) and \(J\ge0\), \(s\to\infty\); the fixed gap \(a>0\) bounds \(w\) above by a constant depending only on \(a\). The estimates above and \(x=\log s+c_0-J(w)\) show
\[
 \begin{split}
 K_n(s)-sx
     &=-s+n\log\cosh w+\tfrac12\log(2\cosh w)+o(1),\\
       s(K_n'(s)-x)&=O(1),\\
 s K_n''(s)&=1-\tanh w+O(s^{-1}).
 \end{split}                                                         \tag{4}
\]
The second line uses \(s/n=O(1)\); an exact finite saddle is not needed. For the last line, Riemann-sum approximation uniformly over the truncation endpoint applies to
\(u^{-2}\operatorname{sech}^2(1/u)\), which has bounded total variation, and \(\int_0^{n/s} u^{-2}\operatorname{sech}^2(1/u)\,du=1-\tanh w\). Equations (4) include the infinite case with the stated conventions.

## 2. Microscopic local limit under the tilt, despite finite atomic laws

Tilt by \(e^{sX_n-K_n(s)}\) and denote this law by \(\mathbb P_s\). The signs remain independent with means \(\tanh(s/k)\) and variances \(\operatorname{sech}^2(s/k)\); for the infinite case this follows for every finite set of signs by independence and the finite tail moment generating function. Set \(\sigma_s^2=K_n''(s)\). The tilted third centered absolute moment sum of the summands is bounded by
\[
  2\sum_{k\le n} k^{-3}\operatorname{sech}^2(s/k)=O(s^{-2}),
\]
from a Riemann sum of the smooth integrable profile \(u^{-3}\operatorname{sech}^2(1/u)\). This divided by \(\sigma_s^3\) tends to zero by (4). The Lyapunov CLT gives a standard normal for \((X_n-K_n'(s))/\sigma_s\) under \(\mathbb P_s\). For infinite rows one can truncate at a finite index with both centered-tail variance negligible relative to \(\sigma_s^2\) and third moments no larger than the row bound. The same CLT holds when centered at \(x\), by \(s(K_n'(s)-x)=O(1)\) and \(s\sigma_s\asymp\sqrt s\).

For the finer scale \(1/s\), let \(Y_s=s(X_n-x)\) and \(\chi_s(t)=\mathbb E_s e^{itY_s}\). For every fixed \(T<\infty\) we have
\[
             |\chi_s(t)|\le \exp\{-c_T s\min(t^2,1)\},
                     \qquad |t|\le T .                                \tag{5}
\]
To prove this, retain only indices \(k\in[b_1s,b_2s]\), with constants \(0<b_1<b_2\) chosen so these indices are present (possible since \(n/s\) is bounded below). On that block the tilted variances are bounded below by a positive constant. Each characteristic factor has squared modulus \(1-\operatorname{sech}^2(s/k)\sin^2(ts/k)\). For \(|t|\) sufficiently small, \(\sin^2(ts/k)\) dominates a fixed multiple of \(t^2\) for every such \(k\). For \(t\) bounded away from zero up to \(T\), the Riemann-sum integral \(\int_{b_1}^{b_2}\sin^2(t/u)\,du\) has a positive minimum (and its Riemann approximation is uniform). This proves (5), using no claim at frequencies that grow on the \(Y_s\) scale.

Define the locally finite measures \(\nu_s=s\sigma_s\,\mathcal L_s(Y_s)\). They converge vaguely to \(dy/\sqrt{2\pi}\). Indeed, let \(g\) be Schwartz with compactly supported Fourier transform, with \(\widehat g(t)=\int e^{-ity}g(y)\,dy\). Fourier inversion, followed by \(z=s\sigma_s t\), gives
\[
 \int g\,d\nu_s
 =\frac1{2\pi}\int_{\mathbb R}\widehat g(z/(s\sigma_s))
                        \chi_s(z/(s\sigma_s))\,dz
   \ \longrightarrow\ \frac{\int g}{\sqrt{2\pi}}.
\]
On bounded \(z\) use the just-proved CLT; (5) gives an integrable Gaussian majorant on the small-\(|t|\) range and exponentially vanishing integral on the remaining fixed frequency band. For extension to all compact continuous tests, first bound \(\sup_z\nu_s([z,z+1])\) uniformly by testing with a translate of a constant multiple of \((\sin(y/2)/(y/2))^2\), which is nonnegative, bounded below on \([-1,1]\), and has bounded compactly supported Fourier transform. The absolute value bound (5) gives the required uniform bound independently of the translate. This yields vague subsequential compactness, also uniform tail control for integrating Schwartz tests along any subsequence by summing over unit intervals. Compact Fourier-support Schwartz functions are dense in Schwartz by smooth cutoff of the Fourier transform, and the unit-interval bound controls the integration functional in a Schwartz seminorm. Thus every limit has the displayed integral for all Schwartz tests and is \(dy/\sqrt{2\pi}\). In particular the microscopic limit does not require an actual density for the finite \(X_n\).

The same interval bound controls the tail uniformly in integrating \(e^{-y}{\bf1}_{y\ge0}\) against \(\nu_s\), and its truncated version has discontinuities only at Lebesgue-null points. Thus its integral tends to \(1/\sqrt{2\pi}\), also with a strict inequality at zero. By undoing the tilt,
\[
 \Pr(X_n\ge x)=e^{K_n(s)-sx}\,\mathbb E_s[e^{-Y_s}{\bf1}_{Y_s\ge0}]
             \sim \frac{e^{K_n(s)-sx}}{\sqrt{2\pi}\,s\sigma_s}.
\]
Inserting (4) proves (1)–(2), with strict and non-strict endpoint conventions identical at the stated precision.