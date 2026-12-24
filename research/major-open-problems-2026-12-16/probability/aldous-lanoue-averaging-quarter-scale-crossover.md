# The quarter-scale crossover for the infinite-line averaging process

Use the rate-one edges and unit mass at the origin of [Aldous–Lanoue, §3.3(ii)](https://www.stat.berkeley.edu/~aldous/Papers/me-averaging.pdf#page=10), with the notation and estimates of the [fixed-site theorem](aldous-lanoue-averaging-fixed-site-fluctuations.md). Write \(\mathcal M=\lim_{L\to\infty}\sum_z z X_L(z)\) for the square-integrable limiting barycenter. If \(j_t/t^{1/4}\to\beta\in\mathbb R\), then
\[
 t^{5/4}\bigl(X_t(j_t)-p_t(j_t)\bigr)
 \Longrightarrow
 G+\frac{\beta}{\sqrt{2\pi}}(\mathcal M-\mathcal M'),
 \qquad
 t^{5/2}\operatorname{Var}(X_t(j_t))\longrightarrow
 \frac{3}{32\sqrt\pi}+\frac{\beta^2}{2\pi}.
\tag{1}
\]
On the right \(G\sim\mathcal N(0,3/(32\sqrt\pi))\) and the two identically distributed barycenters \(\mathcal M,\mathcal M'\) are mutually independent. In particular the endpoint effects are negligible precisely below this scale as measured by the variance terms in (1). We do not assert that the barycenter law is non-Gaussian, nor a limit for larger observation scales here. This is a companion to the fixed-site resolution, not another independent count. [Sau 2025](https://arxiv.org/pdf/2403.02032#page=6) already gives smooth-data, smooth-test Gaussian fluctuations on diffusive tori and the factor-two gradient renormalization, but does not consider the point-source/point-observation endpoint terms; targeted searches did not locate this crossover.

## 1. Barycenter and stationary terminal corrector

For the mass process each edge-\(a\) clock changes the barycenter by \(-g(a)/2\), and \(\sum_a g(a)=0\). Thus \(M_L=\sum_z z X_L(z)=-\frac12\sum_a\int_0^L g_{s-}(a)d\widetilde N_a(s)\) is a martingale. The fixed-site renewal proof gives \(\int_0^\infty Q_0=2\): in its notation \(\int B_0=1\), \(\int k_0=1/2\), integrability of \(Q_0\) was proved, and one can integrate \(Q_0=B_0+Q_0*k_0\). Therefore \(M_L\) converges in \(L^2\) to \(\mathcal M\), with mean zero and variance \(1/2\).

Use two-sided stationary Poisson clocks. Let \(\xi_W(s,a)\) be the conservative gradient-transfer field at \((s,a)\) started from all ones at time \(s-W\), as in the base note. As \(W\) increases it is a martingale in the increasing sigma-fields of the past windows: conditional on the smaller window, the earlier random input field at its start has mean one at each site and is independent of the later clocks. Positivity or finite influence justifies applying the random linear map to that conditional mean. The base identity \(E\xi_W^2\uparrow2\) yields a stationary \(L^2\) limit \(\xi_\infty\). For stochastic integrals the finite-window versions are taken with the current clock excluded and the bottom endpoint included: they are left-continuous locally in \(s\) on the finite backward influence region, and adapted. Their \(L^2(ds\,d\mathbb P)\) limit on compact time intervals is predictable. This supplies the version needed below.

Set
\[
 Y_\infty=\frac12\sum_a\int_{-\infty}^0 b_{-s}(-a-1)\,\xi_\infty(s,a)\,d\widetilde N_a(s).
\tag{2}
\]
This exists in \(L^2\) and has variance \(1/2\), since \(\int B_0=1\). Its law is exactly that of \(\mathcal M\). Indeed, start the original averaging process at time \(-W\) from the deterministic affine profile \(z\mapsto z\). The profile's gradient at \((s,a)\) is \(\xi_{W+s}(s,a)\), and the deterministic heat flow leaves the affine profile unchanged. Therefore at site zero and time zero its fluctuation is (2) with integration from \(-W\) and gradient \(\xi_{W+s}\). It converges in \(L^2\) to (2) by isometry, the uniform bound \(E\xi_T^2\le2\), local \(L^2\) convergence and integration of \(B_0\). On the other hand, the value of the affine profile at that time is \(\sum_z z A_{[-W,0]}(0,z)\), if \(A\) is the random linear averaging operator. Reversing the clocks reverses the order of the symmetric single-edge averaging matrices and hence transposes their product. This equality in law can first be applied in finite boxes, and then extended by finite forward and backward influence at fixed time. The last sum consequently has the same law as \(\sum_z z X_W(z)=M_W\), proving the claimed limit law.

## 2. The two endpoint windows

Write \(c_\beta=-\beta/\sqrt{2\pi}\). For bounded \(h,r\), the deterministic estimate
\[
 t^{5/4}b_{t-h}(j_t+r)\longrightarrow c_\beta
\tag{3}
\]
is uniform in those offsets. In the cosine-difference integral use \(-2\sin((a+1/2)\theta)\sin(\theta/2)\), rescale \(\theta=v/\sqrt t\), and divide by \(a+1/2\) for \(a=j_t+r=o(\sqrt t)\). Dominated convergence gives \(t^{3/2}b_{t-h}(a)/(a+1/2)\to-1/\sqrt{2\pi}\). The central bound in the base note gives \( |t^{5/4}b_{t-h}(j_t+r)|\le C_\beta(1+|r|)\) for \(h\) bounded. Thus in the mass stochastic convolution on \([0,L]\) for fixed \(L\), the scaled contribution converges in \(L^2\) to \(-c_\beta M_L\) by isometry and domination using \(\int_0^L Q_w<\infty\).

For the final time interval \([t-L,t]\), we need a weighted form of the last-window localization from the base note. For fixed \(L,R\), uniformly in \(s\in[t-L,t]\), \(|a-j_t|\le R\),
\[
 \lim_{W\to\infty}\limsup_{t\to\infty}
 E\big|t^{5/4}g_{s-}(a)-c_\beta\,\xi_W(s,a)\big|^2=0,
\tag{4}
\]
where the supremum over the stated range is understood inside the limits. To prove this, initiate the replacement gradient at \(\tau=s-W\) from its deterministic mean \(b_\tau\), using the same subsequent clocks. In the filtered early contribution \(U(w,a)=\int_0^\tau\sum_z K_{\tau+w-v}(a-z)q_v(z)\,dv\), the part \(v\le(\tau+w)/2\) is at most \(Ct^{-3}\) by \(\int Q_0<\infty\). In the other part use \(q_v(z)\le Ct^{-3}(1+z^2)\), evenness of \(K\), and integrate from \(w\) to infinity to bound it by \(Ct^{-3}(1+a^2)\psi_+(w)\), where \(\psi_+(w)=\int_w^\infty(k_0+k_2)(u)\,du\). The difference satisfies the same renewal equation with source \(U\). Propagate its two bounds separately: the unweighted constant bound uses scalar \(k_0\) of mass \(1/2\), and the \((1+a^2)\)-weighted bound uses \(k_0+k_2\) of mass \(3/4\). This gives
\[
 E|g_s(a)-g_s^{\rm repl}(a)|^2\le Ct^{-3}
    + Ct^{-3}(1+a^2)\bigl[\psi_+(W)+(\mathcal R_+*\psi_+)(W)\bigr],
 \qquad \mathcal R_+=\sum_{k\ge1}(k_0+k_2)^{*k}.
\]
The bracket tends to zero since \(\mathcal R_+\) is integrable, whereas \((1+a^2)/\sqrt t\) is bounded in the region. This proves the replacement step for (4). For fixed \(W\), the normalized deterministic input near \(a\) tends to \(c_\beta\) by (3). At any input offset \(r\) from \(a\) it is bounded by \(C_{\beta,R}(1+|r|)\), by the central gradient estimate. For this fixed window the backward influence radius has moments of every order, and the nonnegative row sum is at most the number of influential sites. Truncating the radius and then removing the truncation in \(L^2\) therefore compares the replacement gradient to \(c_\beta\xi_W\), proving (4).

Apply (4) in the compensated integral on \([t-L,t]\), first on \(|a-j_t|\le R\). After translating the last clocks by \((t,j_t)\), its approximation has the fixed law of the integral \(c_\beta/2\) times \(b_{-s}(-a-1)\xi_W(s,a)\) against the two-sided clocks for \(s\in[-L,0)\), \(|a|\le R\). Let \(W\to\infty\) and then \(R\to\infty\); this gives the \(L\)-truncation of \(c_\beta Y_\infty\). The spatial truncation error for the original endpoint integral is negligible as \(R\to\infty\) at fixed \(L\), by \(t^{5/2}q_s(a)\le Ct^{-1/2}(1+a^2)\le C_\beta(1+(a-j_t)^2)\) and summability of the weighted squared testing gradient on this window. All these integral comparisons are in \(L^2\), understood by using the same translated clocks for the coupled terms.

## 3. The Gaussian middle and independence of all three parts

The parts between the endpoint windows and the macroscopic bulk may be discarded in \(L^2\). With \(L\le s\le\eta t\), the expected bracket bound in the base note, retaining the lower limit \(L\) in the \(Q_0\)-term, is
\[
 C\sqrt\eta+C_\beta\int_L^\infty (1+s)^{-3/2}\,ds.
\]
For \(t-\eta t\le s\le t-L\) the same estimate follows using \(q_s(a)\le Ct^{-3}(1+a^2)\) and retaining \(t-s\ge L\) in the unweighted gradient term. Thus the squared \(L^2\) errors vanish in the combined limits \(L\to\infty,\eta\downarrow0\). On the bulk \(s/t\in[\eta,1-\eta]\), the spatial tail \(|a|>A\sqrt t\) has scaled expected bracket \(O_\eta(A^{-2})\), exactly as in the base theorem.

On the retained bulk, the base's replacement (6) and martingale argument apply unchanged because \(j_t/\sqrt t\to0\). More explicitly, approximate the bulk integral in \(L^2\) by replacing \(t g_{s-}(a)\) with \(\varphi_{s/t}'(a/\sqrt t)\xi_{W_b}(s,a)\) and then replacing the normalized testing gradient by its Gaussian derivative limit. At fixed \(W_b\) the approximate martingale is based only on clocks in \([\eta t-W_b,(1-\eta)t]\). The same fixed-window temporal variance bound and Lindeberg proof give its Gaussian limit with variance
\[
 \frac{m(W_b)}4
 \int_\eta^{1-\eta}\int_{-A}^{A}
       [\varphi_r'(x)\varphi_{1-r}'(x)]^2\,dx\,dr,
 \qquad m(W_b)=E\xi_{W_b}^2.
\]
At fixed \(L,R,W,W_b,\eta,A\) and large \(t\), the three approximating endpoint/bulk terms are functions of clocks in the three disjoint time windows
\[
 [0,L],\quad [\eta t-W_b,(1-\eta)t],\quad [t-L-W,t].
\]
They are therefore independent for every such \(t\), not merely uncorrelated. Let \(t\to\infty\) at these fixed cutoffs, then remove the finite localization windows using the \(L^2\) bounds above, remove \(R,A\), and take \(L\to\infty,\eta\downarrow0\). For the last limits the error is bounded by constants times the square roots of the discarded bracket bounds, and the bulk variance converges to \(3/(32\sqrt\pi)\) by the base calculation. The independent limiting terms are \(-c_\beta\mathcal M\), \(G\), and \(c_\beta Y_\infty\). Their joint convergence follows, for example, by testing bounded Lipschitz functions and applying the \(L^2\) couplings before the successive cutoff limits. The same \(L^2\) estimates and convergence of expected brackets for the bulk give convergence of the second moments. Since \(Y_\infty\) has law \(\mathcal M\) and variance \(1/2\), this is exactly (1).