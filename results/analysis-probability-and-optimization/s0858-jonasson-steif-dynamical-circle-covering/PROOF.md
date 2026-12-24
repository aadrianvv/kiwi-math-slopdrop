# Exact exceptional-time series for Brownian and nonhomogeneous Poisson circle covering

Research proof, 19 December 2026.

[Jonasson–Steif, *Annals of Probability* 36 (2008), 739–764](https://arxiv.org/pdf/math/0606297) prove the second-moment **convergence** directions for their exceptional times of types (I) and (II), but generally use only a liminf condition for nonexistence in the Brownian type-(I) and Brownian/positive-rate-exponent Poisson type-(II) cases. On the [page after Theorem 1.2](https://arxiv.org/pdf/math/0606297#page=5) and [after Theorems 1.4 and 1.5](https://arxiv.org/pdf/math/0606297#page=7) they explicitly leave intermediate sequences such as the leading critical multiple of \(1/n\) minus \(1/(n\log n)\). We prove that the second-moment series are exact throughout the paper's \(\ell_i=\Theta(1/i)\) range in these three scopes. The independent-Poisson fixed-point criterion with \(\alpha>0\) is already in their Theorem 1.3. We do not settle the analogous full series for homogeneous Poisson type (II), whose \(\ell_i=1/i\) special case was handled by [Jonasson 2008](https://research.chalmers.se/en/publication/80714). A targeted primary-literature check did not locate the following converse bounds. The mechanism below avoids any estimate on the distribution of centers at a first hitting time.

Write \(F_t\) for the set of points covered by only finitely many of the open arcs of lengths \(\ell_i\) at time \(t\), and \(S_n=\sum_{i\le n}\ell_i\). Brownian centers are independent stationary standard circle Brownian motions; Poisson centers are independent stationary uniform resets at rates \(\ell_i^{-\alpha}\).

**Theorem.** Assume \(\ell_i=\Theta(1/i)\). For Brownian centers and fixed \(x\), almost surely some \(t\in[0,1]\) has \(x\in F_t\) exactly when
\[
                          \sum_{n\ge1} \frac{e^{S_n}}{n^3}<\infty .
\]
For Brownian centers, almost surely some \(t\in[0,1]\) has \(F_t\ne\varnothing\) exactly when \(\sum_n e^{S_n}/n^4<\infty\). For Poisson centers with any fixed \(\alpha>0\), the latter criterion is \(\sum_n e^{S_n}/n^{2+\alpha}<\infty\). Divergence gives probability zero, in each case. In particular with lengths \(\ell_i=b/i-a/(i\log i)\) for all large \(i\), where \(b=2,3,1+\alpha\) respectively, exceptional times occur exactly when \(a>1\), including nonexistence at the logarithmic equality \(a=1\). These series concern existence, not the [exact projection dimensions](jonasson-steif-dynamical-circle-exact-projection-dimensions.md) or the [reverse subcritical uniform vacancy](jonasson-steif-dynamical-circle-vacant-every-time-dimension.md) in the same project.

## 1. A finite-coordinate stationary maximal bound

For the reversible stationary process \(X_t\) of finitely many independent centers, let \(\mathcal E\) denote its Dirichlet form relative to product Haar probability \(\mu\), and \(\mathcal E_1(f,g)=\mathcal E(f,g)+\int fg\,d\mu\). For a Lipschitz real \(f\) and fixed \(T>0\),
\[
 \mathbb P\!\left(\sup_{0\le t\le T}|f(X_t)|\ge1\right)
                    \le C_T\,\mathcal E_1(f,f).                         \tag{1}
\]
The constant is uniform in the number of coordinates and their rates. Here is a direct proof. First for smooth \(f\), write its generator martingale \(M_t=f(X_t)-f(X_0)-\int_0^t Lf(X_s)ds\). Reversibility gives an identically distributed generator martingale \(\widehat M\) for the backward càdlàg path on \([0,T]\). At deterministic times (there are no jumps there almost surely), subtracting the backward increment \(\widehat M_T-\widehat M_{T-t}\) from \(M_t\) cancels the generator integrals and gives \(2(f(X_t)-f(X_0))\). This holds simultaneously on the rational times and at \(T\), which determine the supremum by right continuity. The martingale second moment is \(2T\,\mathcal E(f,f)\) by the bracket identity and stationarity, for both forward and reverse processes. Thus Doob's \(L^2\) inequality and the \(L^2\) bound on the initial value prove (1). For Brownian centers, uniform smooth approximation by periodic convolution also converges in first-order Sobolev norm, giving (1) for Lipschitz \(f\). For finitely many Poisson reset coordinates the generator is bounded and the same martingale argument directly applies to bounded \(f\). No infinite-product process capacity theorem or exceptional entrance assumption is used.

The Brownian form is \(\mathcal E(f,g)=\frac12\sum_i\int\partial_i f\,\partial_i g\,d\mu\). For Poisson reset it is
\[
 \mathcal E(f,g)=\frac12\sum_i\ell_i^{-\alpha}
       \int [f(w^{i,z})-f(w)] [g(w^{i,z})-g(w)]\,d\mu(w)\,dm(z),        \tag{2}
\]
where \(m\) is Haar on the circle and \(w^{i,z}\) replaces coordinate \(i\) of \(w\) by \(z\). Both formulas follow from their generators and invariance. A function of fewer coordinates may be compared with one of more coordinates by working on the larger finite product.

## 2. A nested scale family with decaying cross energy

Fix an arbitrary suffix and relabel its lengths \(\ell_1,\ell_2,\ldots\). We may begin after a further finite prefix to have \(\ell_i\le1/2\); the \(\Theta(1/i)\) constants, and convergence or divergence of each series above, are unaffected by any fixed relabeling or finite prefix truncation. Put \(u_n=\prod_{i\le n}(1-\ell_i)\). Given a possible vacant location \(q\), use the product test
\[
           \phi_{n,q}(w)=\prod_{i\le n}g_{i,n}(w_i-q),
\]
where \(g_{i,n}=1\) if \(\ell_i\le4/n\). Otherwise \(g_{i,n}\) is the periodic linear ramp in \(d(z,0)\), zero up to \(\ell_i/2-2/n\), one from \(\ell_i/2-1/n\) onward, linear between. In all cases \(0\le g\le1\), its Lipschitz constant is at most \(n\), its total variation at most two, and
\[
        \int g_{i,n}\,dm\le 1-\ell_i+4/n,\qquad
        \int\!\!\int |g_{i,n}(w)-g_{i,n}(z)|\,dm(w)\,dm(z)\le2\ell_i.    \tag{3}
\]
For the last inequality the departure from one is supported inside an arc of length at most \(\ell_i\). By product independence and \(\ell_i\le1/2\), the product of the integrals in (3), even with any one factor omitted, is bounded by \(C u_n\): each ratio to \(1-\ell_i\) is at most \(1+8/n\).

For type (I), set \(Q_n=\{x\}\) and for type (II), take \(Q_n\) to be the \(n\)-point equispaced grid of the circle. Let \(G_n=|Q_n|\) (one or \(n\)) and \(f_n=\max_{q\in Q_n}\phi_{n,q}\). If \(x\) is vacant for the first \(n\) retained arcs in type (I), then \(f_n=1\). For type (II) the same holds if any point \(x\) is vacant: choose \(q\) within \(1/(2n)\), so \(d(w_i,q)\ge\ell_i/2-1/(2n)\) and every factor is one. This includes endpoints of the original open arcs.

For \(n\le m\), the bound \(f_n\le1\) and \(\int f_m\le C G_m u_m\) control the \(L^2\) pairing in \(\mathcal E_1\). In the Brownian case \(f_n\) has almost-everywhere coordinate derivative bounded by \(n\) for \(i\le n\), and zero for other coordinates. Also \(|\partial_i f_m|\le\sum_{q\in Q_m}|\partial_i\phi_{m,q}|\) almost everywhere, so its integrated absolute value is at most \(C G_m u_m\) using total variation at most two and the product with one omitted factor. Hence
\[
                  |\mathcal E_1(f_n,f_m)|\le C n^2 G_m u_m.             \tag{4}
\]
In the Poisson case each coordinate change of \(f_n\) is bounded by one and is zero for \(i>n\); the integrated absolute change of \(f_m\) is at most \(CG_m\ell_i u_m\) by (3), product independence and the pointwise inequality for the difference of two maxima. Therefore when \(\alpha>0\),
\[
               |\mathcal E_1(f_n,f_m)|
                   \le C_\alpha G_m u_m\left(1+\sum_{i\le n}\ell_i^{1-\alpha}\right)
                   \le C_\alpha' n^\alpha G_m u_m.                    \tag{5}
\]
The last step uses \(\ell_i=\Theta(1/i)\) and \(\sum_{i\le n}i^{\alpha-1}=O_\alpha(n^\alpha)\).

## 3. Averaging the tests implies nonexistence at the exact boundary

Put \(\rho=2\) for Brownian centers, and \(\rho=\alpha>0\) for Poisson resetting. Let \(n_j=2^j\), \(b_j=n_j^\rho G_{n_j}u_{n_j}\), and \(D_M=\sum_{j=1}^M b_j^{-1}\). For the convex combination
\[
                          F_M=D_M^{-1}\sum_{j=1}^M b_j^{-1}f_{n_j}
\]
the bounds (4)–(5) give
\[
 \mathcal E_1(F_M,F_M)
     \le \frac{C}{D_M^2}
         \sum_{j\le k\le M} b_j^{-1}\left(\frac{n_j}{n_k}\right)^\rho
     \le \frac{C'}{D_M}.                                                \tag{6}
\]
Indeed the \(b_k\) introduced by the cross energy cancels its averaging weight, and the remaining geometric sum in \(k-j\) is bounded independently of \(M\).

If some \((t,x)\) of the stated type is vacant for **every** arc of the fixed suffix, then \(F_M(X_t)=1\) for every \(M\). By (1) and (6) the event has probability zero whenever \(D_M\to\infty\). By countable union over suffixes, there are then no exceptional times of the relevant type. Since \(\sum\ell_i^2<\infty\), \(1/u_n\asymp e^{S_n}\). Grouping the continuous series into dyadic index blocks, with \(e^{S_n}\) nondecreasing, shows \(\sum_j b_j^{-1}=\infty\) exactly when \(\sum_n e^{S_n}/n^{1+\rho+\gamma}=\infty\), where \(G_n=n^\gamma\) with \(\gamma=0\) or one. This proves all asserted nonexistence directions. Existence for convergence is precisely Jonasson–Steif's Theorems 1.2(ii), 1.4(ii) and 1.5(ii) respectively. The logarithmic examples follow by \(S_n=b\log n-a\log\log n+O(1)\).