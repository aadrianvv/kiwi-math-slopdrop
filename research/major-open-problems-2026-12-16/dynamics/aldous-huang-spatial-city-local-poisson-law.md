# The local Poisson law of city centers in unbalanced Aldous–Huang growth

Research draft, 18 December 2026. Proposed proof for independent review, not externally refereed.

Use the model and notation of the [unbalanced condensation theorem](aldous-huang-spatial-city-unbalanced-condensation.md). In the unit cube, assume \(0<\alpha\le1\), \(d\alpha/\beta>1\), and put \(a_t=\sum_{s=1}^{t-1}s^{-\alpha}\). The companion theorem gives \(g_t(y)=t^\alpha/(1+I_t(y))\to g(y)=J(y)^{-1}\) in \(L^1(D)\) almost surely and \(M_t/a_t\to\int_D g\). Define
\[
 \Xi_t(y)=\sum_{i\,:\,\mathrm{born\ by}\,t}\delta_{a_t^{1/d}(x_i-y)} .
\]
For almost every full history, if \(Y\) is an independent uniform point of \(D\) then the conditional law on \(D\) times the space of locally finite counting measures with the vague topology satisfies
\[
 (Y,\Xi_t(Y))\ \Longrightarrow\ (Y,\Pi_{g(Y)}).
 \tag{1}
\]
On the right, for the given history and conditional on \(Y=y\), \(\Pi_{g(y)}\) is a homogeneous Poisson process on \(\mathbb R^d\) of intensity \(g(y)\). This is convergence after averaging over spatial basepoints for each history; it is not a Poisson assertion conditional on a prescribed fixed basepoint.

In particular, writing \(R_t(y)=\min_i|y-x_i|\), for every \(r\ge0\) and \(h\in C(D)\) almost surely,
\[
 \lim_{t\to\infty}\int_D h(y)\,\mathbf1\{a_t^{1/d}R_t(y)>r\}\,dy
   =\int_D h(y)e^{-\omega_dr^d g(y)}\,dy .
 \tag{2}
\]
The same local Poisson law holds if only cities that still have one resident at time \(t\) are retained. If \(\alpha=1\), all but finitely many cities remain singletons forever.

**Relation to the original question.** [Aldous–Huang 2012, p. 4 and p. 6, equation (9)](https://arxiv.org/pdf/1209.5120v1#page=6) define \(R^*(t)\) as the distance from a typical point to the nearest city and predict subpolynomial decay in the unbalanced regime. For the square and every \(0<\alpha<1,\ \beta<2\alpha\), (2) instead gives the polynomial spatial exponent \(-(1-\alpha)/2\) and its full scaled law. At \(\alpha=1,\beta<2\) the scale is \((\log t)^{-1/2}\). In the same \(0<\alpha<1\) regime, their predicted exponent \(1\) for typical influence in (9) is replaced by \(\alpha\), since \(I_t/t^\alpha\to J\) in spatial measure and \(0<J<\infty\) almost everywhere. Neither conclusion refers to the distance to the nearest **macroscopic** city, which has a finite-site limit instead.

## 1. Freeze an earlier predictable intensity

Realize all arrivals by independent uniform pairs \((U_{s+1},V_{s+1})\) on \(D\times[0,1]\); the actual birth condition is \(V_{s+1}\le s^{-\alpha}g_s(U_{s+1})\). For any fixed integer \(T\), compare to ideal births at the same future locations \(U_{s+1}\), \(s\ge T\), using the condition \(V_{s+1}\le s^{-\alpha}g_T(U_{s+1})\). This is a valid probability since \(g_T\le T^\alpha\), and conditional on \(\mathcal F_T\) these ideal marked points are independent. Let \(D_{t,T}\) count discrepancies in the two birth indicators through \(s=t-1\). Their conditional probabilities given the actual history are exactly \(s^{-\alpha}\|g_s-g_T\|_1\). The mass normalization and the same martingale argument as in the founding-rate proof give
\[
 D_{t,T}/a_t\longrightarrow \|g-g_T\|_1\quad\text{a.s.}
 \tag{3}
\]
Indeed the conditional variances are at most the conditional means, \(O_\omega(s^{-\alpha})\) eventually, so divide centered increments by \(a_{s+1}\), apply the martingale convergence criterion using \(\sum s^{-\alpha}/a_{s+1}^2<\infty\), and then Kronecker. The normalized predictable sum converges by weighted averaging. All fixed \(T\) work simultaneously.

Fix \(0\le\varphi\in C_c(\mathbb R^d)\) supported in \(B_R(0)\) and \(h\in C(D)\). A point added or removed at \(x\) changes the integrated spatial statistic
\[
 \int_D h(y)\exp[-\langle\varphi,\Xi_t(y)\rangle]\,dy
 \tag{4}
\]
by at most \(\|h\|_\infty\omega_d R^d/a_t\): outside \(B_{R a_t^{-1/d}}(x)\) it has no effect. Thus the limsup difference between actual (4) and its ideal process counterpart is at most \(\|h\|_\infty\omega_d R^d\,\|g-g_T\|_1\) by (3); the finitely many pre-\(T\) sites also have vanishing effect. This is a pathwise comparison of spatial statistics and does not assume local independence of actual city births.

## 2. Spatial concentration for the ideal thinning

Given \(\mathcal F_T\), at a basepoint \(y\) the ideal Laplace expectation in (4) is the product
\[
 \prod_{s=T}^{t-1}\left[1-s^{-\alpha}\int_D g_T(x)
              (1-e^{-\varphi(a_t^{1/d}(x-y))})\,dx\right].
\]
The function \(g_T\) is continuous, including at existing cities where it equals zero in the reciprocal convention. The integral times \(a_t\) tends for interior \(y\) to \(g_T(y) b_\varphi\), where \(b_\varphi=\int_{\mathbb R^d}(1-e^{-\varphi(v)})\,dv\). The terms subtracted in the product have maximum \(O_T(1/a_t)\) and bounded sum, while their sum tends to \(g_T(y)b_\varphi\). Thus the conditional expectation of (4) tends by dominated convergence to \(\int_D h(y)e^{-g_T(y)b_\varphi}\,dy\).

Here is a variance-sensitive concentration estimate to pass from expectation to each history. Expose the independent ideal variables sequentially, each variable being either its accepted location or a null symbol. For the Doob martingale of (4), subtract the provisional conditional expectation corresponding to that variable being null. The difference is zero in the null case and has absolute value at most \(b/a_t\) otherwise, where \(b=\|h\|_\infty\omega_dR^d\), by the point-change estimate. Thus the centered increment is bounded by \(2b/a_t\), and its conditional variance is at most \((b/a_t)^2 s^{-\alpha}\int_D g_T\). The sum of conditional variances is \(O_T(1/a_t)\). The bounded-increment martingale Bernstein inequality gives, for any fixed positive deviation, a probability at most \(2\exp(-c_T a_t)\) conditional on \(\mathcal F_T\). These bounds are summable over all integer \(t\) if \(\alpha<1\), and along \(t=2^k\) if \(\alpha=1\). Conditional Borel–Cantelli gives convergence there almost surely. 

Take \(T\to\infty\) in the comparison from (3)–(4), since \(\|g-g_T\|_1\to0\) and \(|e^{-x b_\varphi}-e^{-x' b_\varphi}|\le b_\varphi|x-x'|\). This establishes the asserted actual Laplace limits at the respective times. At \(\alpha=1\), interpolate between \(t_k=2^k\) and \(t_{k+1}\): \(a_{t_{k+1}}/a_{t_k}\to1\), and the additional actual sites have count \(M_{t_{k+1}}-M_{t_k}=o(a_{t_k})\) by the founding law. Their addition affects (4) by \(o(1)\). The scale change for the old points affects it by at most
\[
 \|h\|_\infty (M_{t_k}/a_{t_k})
   \int_{\mathbb R^d}|\varphi(c v)-\varphi(v)|\,dv=o(1),
 \qquad c=(a_t/a_{t_k})^{1/d}\to1,
\]
using continuity and compact support of \(\varphi\). This gives all integer times.

Take a countable dense collection of \(h\)'s in uniform norm and nonnegative compactly supported \(\varphi\)'s in \(L^1\) with exhaustion by support balls. On each good path, extending to any \(h,\varphi\) uses the bound
\[
 \int_D \langle|\varphi-\varphi'|,\Xi_t(y)\rangle\,dy
       \le (M_t/a_t)\|\varphi-\varphi'\|_{L^1(\mathbb R^d)} .
\]
The laws in (1) are tight: each local count has conditional mean at most \(\omega_d R^d M_t/a_t\), uniformly in \(t\) on that path, and a countable exhaustion by open balls with increasing count bounds gives compact containment for vague convergence. The Laplace limits for (4), jointly tested against \(h\), identify every subsequential limit as (1). For fixed \(r\) the limiting Poisson process puts no points on the radius-\(r\) sphere, so its void probability gives (2); rational radii and continuity give simultaneous radii. This mixture is supported in \((0,\infty)\), since \(g(y)>0\) almost everywhere, so it also gives the stated spatial exponents.

Finally, the predictive probability of joining a singleton is \(O_\omega(M_t t^{-p})\), by the volume bound against a macroscopic city. This is \(o_\omega(t^{-\alpha})\) for \(\alpha\le1\) by the founding law and \(p>1\). The same martingale averaging argument as in (3) shows that the total number of such joins is \(o(a_t)\); that is exactly the number of cities with two or more residents. Deleting them changes (4) by \(o(1)\) under the point-change bound. For \(\alpha=1\) the actual conditional singleton-join probabilities are summable, being \(O_\omega((\log t)t^{-p})\); conditional Borel–Cantelli proves that only finitely many cities ever acquire a second resident.