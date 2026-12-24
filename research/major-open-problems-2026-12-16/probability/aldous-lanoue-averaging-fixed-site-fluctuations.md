# The fixed-site fluctuations in Aldous–Lanoue's averaging process

Start with unit mass at \(0\in\mathbb Z\). Independently on each edge at rate one, replace the masses at its two ends by their average. Write \(X_t(j)\) for the mass at \(j\), and \(p_t(j)\) for the heat kernel of the continuous-time walk with rate \(1/2\) to each neighbor. In particular \(E X_t(j)=p_t(j)\).

**Theorem.** For every deterministic integer sequence \(j=j_t\) with \(|j_t|=o(t^{1/4})\), including every fixed site,
\[
t^{5/4}\bigl(X_t(j_t)-p_t(j_t)\bigr)\ \Longrightarrow\
  \mathcal N\!\left(0,\frac{3}{32\sqrt\pi}\right),
\qquad
t^{5/2}\operatorname{Var}(X_t(j_t))\ \longrightarrow\ \frac{3}{32\sqrt\pi}.
\tag{1}
\]
No off-center diffusive limit is asserted.

**Original question and close prior.** [Aldous–Lanoue, *A lecture on the averaging process*, §3.3(ii), printed p. 9 / PDF p. 10](https://www.stat.berkeley.edu/~aldous/Papers/me-averaging.pdf#page=10) ask for the variance and standardized limiting distribution at a site of the infinite-line, unit-mass process, with the identical clock convention. The [Aldous site about the related coupled walks](https://www.stat.berkeley.edu/~aldous/Research/OP/half_coupled.html) asks separately about a spatially summed variance and points to [Quattropani–Sau](https://arxiv.org/abs/2106.09552) on finite-geometry mixing. The closest fluctuation prior is [Sau, *Tiny fluctuations of the averaging process around its degenerate steady state*, Theorems 1–2, Remark 1.1, Proposition 2.1 (Ann. Probab. 2025)](https://arxiv.org/pdf/2403.02032#page=6): Gaussian distribution-valued fluctuations from \(C^2\) initial data on diffusive tori, a squared-gradient kernel expansion, and the exact squared-gradient amplification factor \(2\) in dimension one. Its smooth input and smooth tests do not include point-mass initial data and point evaluation on the infinite lattice. Below the one-dimensional gradient process and a last-clock-window approximation yield a localized proof and control both time endpoints of this doubly singular limit. Focused searches did not locate a prior pointwise limit (1).

## 1. Gradients give a positive defective renewal equation

Let \(N_a\) be the clock on edge \((a,a+1)\), \(\widetilde N_a=N_a-t\), and set
\[
 g_t(a)=X_t(a+1)-X_t(a),\qquad b_u(a)=p_u(a+1)-p_u(a),\qquad D_u(a)=\partial_u p_u(a).
\]
At a clock at \(a\), the gradient \(g(a)\) is set to zero and half its previous value is added to each neighbor \(g(a-1),g(a+1)\). Thus the edge gradient is a signed conservative linear mass transfer process: a clock at a site transfers its whole mass equally to its two neighboring sites. The mean generator of both \(X\) and \(g\) is \(\Delta/2\), where \(\Delta f(a)=f(a+1)+f(a-1)-2f(a)\).

All graphical evolutions below are well defined. For a finite initial support, the possible influence within any bounded time stays inside a finite random interval with superpolynomial tails for its radius. The same holds for the backward set of initial sites influencing a fixed observation: a displacement of at least \(R\) needs a chronologically ordered nearest-neighbor chain of at least \(R\) clocks. The first \(R\) steps have at most \(2^R\) site sequences and, for a fixed sequence in a window of length \(T\), the expected number of ordered \(R\)-tuples of distinct clock times is \(T^R/R!\), also for repeated sites by Poisson factorial moments. The directions of the time ordering can be reversed in the same argument. In the conservative transfer process every column has nonnegative entries summing to one. Consequently for fixed \(T\), the row sum is bounded by the size of its finite backward influence interval and has finite moments. The same constructions can be obtained by finite-box localization; compensated integrals pass in \(L^2\) by the displayed bounds or finite-time localization.

Variation of constants for the gradient, and the compensated Poisson isometry, give
\[
 g_t(a)=b_t(a)+\sum_c\int_0^t D_{t-s}(a-c)g_{s-}(c)\,d\widetilde N_c(s),\qquad
 q=b^2+q*K,\quad q_t(a)=E[g_t(a)^2],\quad K_u(y)=D_u(y)^2.
\tag{2}
\]
Here convolution is in time and space, \((q*K)_t(a)=\int_0^t\sum_y K_u(y)q_{t-u}(a-y)\,du\). The noise kernel \(D_u=(\Delta/2)p_u\) arises from the change \((\Delta/2)\delta_c\,g(c)\).

We list the elementary estimates used below. With \(k_i(u)=\sum_y y^i K_u(y)\), \(i=0,2\), they are
\[
\begin{gathered}
 \sup_a |b_u(a)|\le C(1+u)^{-1},\quad
 |b_u(a)|\le C(1+|a|)(1+u)^{-3/2},\\
 \sum_a b_u(a)^2\le C(1+u)^{-3/2},\quad
 \sum_a (1+a^2)b_u(a)^2\le C(1+u)^{-1/2},\\
 \sup_y K_u(y)\le C(1+u)^{-3},\quad
 k_0(u)\le C(1+u)^{-5/2},\quad k_2(u)\le C(1+u)^{-3/2},\\
 \int_0^\infty k_0(u)\,du=\tfrac12,\qquad
 \int_0^\infty u k_0(u)\,du=\tfrac14,\qquad
 \int_0^\infty k_2(u)\,du=\tfrac14 .
\end{gathered}
\tag{3}
\]
Indeed the Fourier multiplier of \(p_u\) is \(e^{-u\lambda(\theta)}\) with \(\lambda=1-\cos\theta\), and that of \(D_u\) is \(-\lambda e^{-u\lambda}\). Use \(\lambda\asymp\theta^2\) on \([-\pi,\pi]\); the weighted square sums are multiplier-derivative \(L^2\) norms. For the central pointwise bound use the cosine difference \( -2\sin((a+1/2)\theta)\sin(\theta/2)\) under the even heat integral. Finally, integrating \(\lambda^2 e^{-2u\lambda}\), \(u\lambda^2 e^{-2u\lambda}\), and \((\lambda')^2(1-u\lambda)^2e^{-2u\lambda}\) over \(u\ge0\) gives respectively \(\lambda/2,1/4,(\lambda')^2/(4\lambda)\); their normalized Fourier averages are \(1/2,1/4,1/4\). We will also use the gradient local limit
\[
 t b_{rt}(a)\to \varphi_r'(a/\sqrt t),\qquad
 \varphi_r(x)=\frac{e^{-x^2/(2r)}}{\sqrt{2\pi r}},
\tag{4}
\]
uniformly for \(r\) in compact subsets of \((0,\infty)\) and \(a/\sqrt t\) in compact sets, meaning the difference tends to zero. Substitute \(\theta=v/\sqrt t\) in the multiplier integral, use \(\sqrt t(e^{iv/\sqrt t}-1)\to iv\) and the Gaussian domination for \(r\) bounded below.

Write \(Q_0(t)=\sum_a q_t(a)\) and \(Q_w(t)=\sum_a(1+a^2)q_t(a)\). The renewal equation implies the four bounds
\[
Q_0(t)\le C(1+t)^{-3/2},\qquad Q_w(t)\le C(1+t)^{-1/2},\qquad
q_t(a)\le C(1+t)^{-2},\qquad
q_t(a)\le C(1+a^2)(1+t)^{-3}.
\tag{5}
\]
Here are details of the localization. First \(Q_0=B_0+Q_0*k_0\), where \(B_0=\sum b^2\) and \(\int B_0=1\) by Fourier integration of \(2\lambda e^{-2t\lambda}\). Integrate on \([0,T]\) and use \(\int k_0=1/2\) to get \(\int Q_0\le2\). For the \(Q_0\) pointwise bound split the convolution at \(u=\delta t\), with \(\delta>0\) fixed sufficiently small. On the long piece \(k_0(u)\le C_\delta(1+t)^{-5/2}\) and \(\int Q_0\le2\). On the short piece multiply by \((1+t)^{3/2}\), bound the time-weight ratio by \((1-\delta)^{-3/2}\), and absorb \((1-\delta)^{-3/2}\int k_0<1\) times the weighted supremum. Identically for the unweighted \(q\) bound use \(\sup_y K_u(y)\) on the long piece and \(k_0\) on the short piece, with time exponent \(2\).

For the spatially weighted \(q\) bound, use the same long-piece estimate \(C_\delta(1+t)^{-3}\), and the exact identity
\[
  \sum_yK_u(y)(1+(a-y)^2)=(1+a^2)k_0(u)+k_2(u)
\]
by evenness of \(K_u(y)\). The short-time weighted supremum then has coefficient at most \((1-\delta)^{-3}\int(k_0+k_2)<1\), by (3). The inhomogeneous term follows from the central bound for \(b\). These supremum arguments first take the supremum over times up to arbitrary finite \(T\), where it is finite, and then let \(T\to\infty\).
Finally the same symmetry gives \(Q_w=B_w+Q_w*k_0+Q_0*k_2\), where \(B_w=\sum(1+a^2)b^2\). The last convolution is \(O((1+t)^{-3/2})\) by splitting in halves and using the decay and integrability of its two factors. Multiply by \((1+t)^{1/2}\), bound the relative weight by \((1+u)^{1/2}\le 1+u/2\), and absorb the supremum with coefficient at most \(\int(k_0+uk_0/2)=5/8<1\). This proves (5).

## 2. Replacement by the local transfer process in a finite clock window

For fixed \(L>0\), let \(\xi_L(s,a)\) be the mass at \(a\) obtained by evolving the conservative gradient-transfer process from the constant initial field \(1\) in the window \([s-L,s]\), using the actual clocks in that window. Its law is independent of \(s,a\), and disjoint time windows give independent entire spatial fields. Its mean is one. Applying (2) with initial mean field \(1\), translation invariance gives \(m(L)=E\xi_L^2=1+(m*k_0)(L)\). Iteration gives \(m(L)=1+\sum_{k\ge1}\int_0^L k_0^{*k}(u)\,du\), so \(m(L)\uparrow2\). Finite-window graphical moments justify iteration, or use the local bounded renewal solution.

Fix \(0<\eta<1/2,\ A<\infty\). Uniformly for \(\eta t\le s\le(1-\eta)t\) and \(|a|\le A\sqrt t\), we claim
\[
 \lim_{L\to\infty}\limsup_{t\to\infty}
 \sup_{s,a} E\left|t g_s(a) - \varphi_{s/t}'(a/\sqrt t)\xi_L(s,a)\right|^2=0.
\tag{6}
\]
To prove it, write \(\tau=s-L\). On \([\tau,s]\) run a copy with deterministic initial gradient \(b_\tau\) on the same clocks, and let \(d_{\tau+w}\) be the actual minus replacement gradient. Its mean-heat initial contribution is \(P_w(g_\tau-b_\tau)\), where \(P_w\) is the deterministic heat semigroup. By (2), the semigroup identity for \(D\), and Poisson isometry, the second moment of this contribution at \(a\) is
\[
 U(w,a)=\int_0^\tau \sum_c K_{\tau+w-v}(a-c)q_v(c)\,dv.
\]
For \(v\le(\tau+w)/2\) this is \(O_\eta(t^{-3})\) by \(\int Q_0\le2\) and \(\sup K\). On the other half use \(q_v(c)\le C_\eta t^{-2}\) and integrate \(k_0\) from \(w\) to infinity. Thus, uniformly in \(a,0\le w\le L\) and for \(t\) large relative to \(L/\eta\),
\[
 t^2 U(w,a)\le C_\eta\bigl(t^{-1}+\psi(w)\bigr),\qquad
 \psi(w)=\int_w^\infty k_0(v)\,dv.
\]
The difference's second moment on this window satisfies the same renewal equation with source \(U\): the source term is measurable at \(\tau\), orthogonal to the subsequent compensated integral. Taking the spatial supremum and iterating with scalar \(k_0\), its normalized second moment at time \(s\) is at most
\[
 C_\eta\{2t^{-1}+\psi(L)+(R_0*\psi)(L)\},\qquad
 R_0=\sum_{k\ge1}k_0^{*k}.
\]
This remainder vanishes after \(t\to\infty\) then \(L\to\infty\), since \(R_0\) is integrable and \(\psi\) is bounded and tends to zero.

At fixed \(L\), the replacement field is the same nonnegative finite-window linear operator applied to \(b_\tau\). In a fixed spatial neighborhood of \(a\), each input coefficient \(t b_\tau(c)\) converges uniformly to \(\varphi_{s/t}'(a/\sqrt t)\) by (4). All the normalized coefficients are bounded by \(C_\eta\) by (3). The active input neighborhood has finite random radius, and its row sum is \(\xi_L(s,a)\) with bounded second moment and stationary window law. First restrict the radius to a deterministic bound, then remove that bound by the \(L^2\) integrability of \(\xi_L\). This compares the normalized replacement field, in \(L^2\) uniformly in the stated range, to the constant input times \(\xi_L\). Combining the two comparisons proves (6).

## 3. The endpoint contributions and the limiting variance

Variation of constants for the mass, using the exact jump \(g(a)(\delta_a-\delta_{a+1})/2\), gives
\[
 X_t(j)-p_t(j)=\frac12\sum_a\int_0^t b_{t-s}(j-a-1)\,g_{s-}(a)\,d\widetilde N_a(s).
\tag{7}
\]
For fixed final \(t,j_t\), consider the martingale with this integrand multiplied by \(t^{5/4}\), stopped at time \(vt\), \(0\le v\le1\). Its predictable bracket (at \(v=1\)) is
\[
 B_t=\frac{t^{5/2}}4\int_0^t\sum_a b_{t-s}(j_t-a-1)^2 g_{s-}(a)^2\,ds.
\tag{8}
\]

For clarity, both endpoint time windows in (8) can be deleted in \(L^1\). On \(s\le\eta t\) use the central bound on \(b_{t-s}\); the unscaled expected integrand is at most \(Ct^{-3}(Q_w(s)+j_t^2Q_0(s))\). On \(s\ge(1-\eta)t\) use the weighted pointwise bound on \(q_s(a)\), then the squared-gradient sum with weight \(1+a^2\) after shifting by \(j_t-1\). Writing \(u=t-s\), this unscaled integrand is at most
\[
 Ct^{-3}\bigl((1+u)^{-1/2}+(1+j_t^2)(1+u)^{-3/2}\bigr).
\]
By (5), each scaled time-window contribution in expectation is at most \(C\sqrt\eta+C(1+j_t^2)t^{-1/2}\). On the remaining time interval, the part \(|a|>A\sqrt t\) is \(O_\eta(A^{-2})\) after scaling: use \(q_s(a)\le C_\eta t^{-2}\), and bound the sum of squared gradients on the spatial tail by \(C(A^2t)^{-1}\sum_z(1+z^2)b_{t-s}(z)^2\), for \(t\) large since \(j_t=o(t^{1/4})\).

In the retained range, (4), (6) and Cauchy–Schwarz compare (8), in \(L^1\) with error tending to zero as \(t\to\infty\) then \(L\to\infty\) at fixed \(\eta,A\), to
\[
 \frac{1}{4t^{3/2}}\int_{\eta t}^{(1-\eta)t}
  \sum_{|a|\le A\sqrt t}
 [\varphi_{s/t}'(a/\sqrt t)\varphi_{1-s/t}'(a/\sqrt t)]^2
       \xi_L(s,a)^2\,ds .
\tag{9}
\]
Here \(j_t/\sqrt t\to0\), and the sign reversal in the second derivative does not matter after squaring. Uniform \(L^2\) bounds for \(t g_s(a)\) and \(\xi_L\) follow from (5) and \(m(L)\le2\).

For fixed \(L\), truncate \(\xi_L^2\) at any constant; the discarded expectation is uniform in \(s,a\) and tends to zero as the truncation goes to infinity. After dividing the spatial sum by \(\sqrt t\), the truncated integrand is uniformly bounded and its covariance with the integrand at another time vanishes when the two times differ by more than \(L\). This holds irrespective of the spatial propagation of the transfer process: all clocks, on the entire lattice, belong to disjoint time windows. Thus the variance of the time average is \(O_{\eta,A,L,\mathrm{truncation}}(t^{-1})\). The mean of (9) is a deterministic Riemann sum tending to \(m(L)/4\) times the corresponding truncated-space/time continuum integral. Removing the truncation, then sending \(L\to\infty\), \(A\to\infty\) and \(\eta\downarrow0\) using the error bounds, proves \(L^1\) convergence of the bracket in (8) to
\[
 V=\tfrac12\int_0^1\int_{\mathbb R}
                 [\varphi_r'(x)\varphi_{1-r}'(x)]^2\,dx\,dr
  =\frac{3}{32\sqrt\pi}.
\tag{10}
\]
Indeed, putting \(u=r(1-r)\), the spatial integral is
\((4\pi^2 u^3)^{-1}\int x^4e^{-x^2/u}\,dx
=3/(16\pi^{3/2}\sqrt u)\), and \(\int_0^1u^{-1/2}\,dr=\pi\).
Stopping the same argument at \(vt\) gives the deterministic bracket limit with the outer integral in (10) ending at \(v\), a continuous function of \(v\). The variance assertion in (1) already follows from the isometry in (7) and \(E B_t\to V\).

## 4. Martingale Lindeberg condition

On the retained bulk range a scaled jump is at most \(C_\eta t^{-3/4}|t g_{s-}(a)|\), by (3) for the testing gradient. The squares \(|t g_s(a)|^2\) are uniformly integrable there in the asymptotic sense needed for diverging truncation thresholds: (6) approximates the variables in \(L^2\), first at sufficiently large fixed \(L\), by bounded deterministic multiples of \(\xi_L(s,a)\) of a single square-integrable law. Explicitly, for \(Y,Z\) and threshold \(M>0\),
\[
 E[Y^2\mathbf1_{\{|Y|>M\}}]\le4E|Y-Z|^2+
                  2E[Z^2\mathbf1_{\{|Z|>M/2\}}].
\]
Therefore, at any fixed positive jump threshold, the expected sum of squared scaled jumps above it in this range tends to zero, by the Poisson compensator and the bound on the normalized weights in (9). Outside the range use the expected total bracket bounds from §3, and then remove the cutoffs. This proves Lindeberg. The [martingale central limit theorem of Rebolledo](https://doi.org/10.1007/BF00587353), in its predictable-bracket form, now applies to the time-parameterized martingales in §3: their bracket converges at each time to the stated continuous deterministic clock, and their Lindeberg sums vanish in expectation. The terminal Gaussian law has variance (10), proving (1).