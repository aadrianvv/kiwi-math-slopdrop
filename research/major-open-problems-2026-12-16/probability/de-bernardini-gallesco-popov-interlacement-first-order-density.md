# The exact first-order dependence of distant interlacement configurations

Companion to [sharp unsprinkled decoupling](de-bernardini-gallesco-popov-sharp-interlacement-decoupling.md), same 2018/2021 question package. Here the leading dependence is a rank-one bias in the numbers of hitting trajectories, projected onto the observable vacancy fields. This is stronger than the order bound but is not a second answer to the named question.

## 1. Statement

Keep the notation and grouped local excursion clouds of the first manuscript. Put \(c_K=\operatorname{cap}(K)\), \(s=\operatorname{dist}(A,B)\), \(D=1+\max\{\operatorname{diam}A,\operatorname{diam}B\}\), \(v=d-2\), \(q=\sqrt{c_Ac_B}/s^v\), and \(\varepsilon=D/s\). Let
\[
a_d=\frac{d\,\Gamma(d/2)}{(d-2)\pi^{d/2}},\qquad \lambda=2a_d q.
\]
Write \(\Xi_K=(N_K(\text{all marks})-uc_K)/\sqrt{uc_K}\) under the marginal law of the grouped cloud, and \(W_K=\mathbb E[\Xi_K\mid\mathcal V^u\cap K]\). As soon as \(s\ge C_dD\), the joint mark-cloud density relative to the product of its marginals is
\[
1+\lambda \Xi_A\Xi_B+E_{\rm cloud},\qquad
\|E_{\rm cloud}\|_2\le C_d q\varepsilon . \tag{1}
\]
All norms of two-coordinate kernels use the product of the corresponding marginal laws. For the vacancy configuration density, the identical statement holds with \(\Xi_A\Xi_B\) replaced by \(W_AW_B\) and error no larger. The absolute error is uniform over arbitrary finite nonempty sets and over every common intensity \(u>0\), even varying. In particular for the configurations, with \(M_K=\mathbb E|W_K|\) and \(V_K=\|W_K\|_2\),
\[
\begin{array}{ll}
d_{\rm TV}(\text{joint},\text{product})=\frac{\lambda}{2}M_AM_B+O_d(q\varepsilon),&
\sup_{0\le f,g\le1}|\operatorname{Cov}(f,g)|=\frac{\lambda}{4}M_AM_B+O_d(q\varepsilon),\\
\chi^2(\text{joint},\text{product})=\lambda^2 V_A^2V_B^2+O_d(q^2\varepsilon),&
\rho_{\max}=\lambda V_AV_B+O_d(q\varepsilon).
\end{array} \tag{2}
\]
For \(u\) in a compact subinterval of \((0,\infty)\), these are relative leading asymptotics as \(s/D\to\infty\), uniformly over set shapes. No extrapolation of relative asymptotics to \(u\downarrow0\) or \(u\uparrow\infty\) is asserted.

## 2. Cancellation at the unique switch

Write \(g_s=a_ds^{-v}\). By [Lawler–Limic, Theorem 4.3.1, author PDF pp. 81–82](https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=81), for simple random walk \(G(w)=a_d|w|^{-v}+O_d(|w|^{-d})\). Thus between any points in the respective bounded-factor neighborhoods of the buffers the Green function is \(g_s(1+O_d(\varepsilon))\); the fixed buffer factor \(L\) is dimension-only. For \(x\) in the \(A\)-buffer or its exit sites and \(y\in B\), reversing the path and stopping at \(B\)'s half-buffer exit \(\sigma\), as in §2 of the first manuscript, gives
\[
h_B(x,y):=P_x(H_B<\infty,X_{H_B}=y)
 =g_s e_B(y)(1+O_d(\varepsilon)). \tag{3}
\]
Indeed, at the stopped point \(z\), the killed Green function equals \(G(z,x)-E_z[1_{\{H_B<\infty\}}G(X_{H_B},x)]\). Its difference from \(g_sP_z(H_B=\infty)\) is at most \(C_d g_s\varepsilon\), uniformly. On averaging with the stopped exit law from \(y\), the exact main factor is \(e_B(y)\), while the stopped exit mass is at most \(e_B(y)/(1-p)\) as before. This gives a relative estimate even for arbitrarily small positive equilibrium mass, and both sides vanish on its zeros.

For \(x\in\Gamma_A\), the cross-entrance into \(B\) *before* \(A\) is \(h_B(x,y)-E_x[1_{\{H_A<H_B\}}h_B(X_{H_A},y)]\). Formula (3) and \(|P_x(H_A<H_B)-P_x(H_A<\infty)|\le P_x(H_B<\infty)\le C_dc_Bs^{-v}\) give
\[
P_x(H_B<H_A,X_{H_B}=y)=g_s e_B(y)P_x(H_A=\infty)(1+O_d(\varepsilon)). \tag{4}
\]
We used \(c_Bs^{-v}=O_d(\varepsilon^v)\), \(v\ge1\), and \(P_x(H_A=\infty)\ge1-p\). Formula (4) supplies exactly the unmatched terminal escape factor of the \(A\)-mark and the unmatched initial entrance of the \(B\)-mark.

For completeness the other factors also have uniform relative bounds. The initial equilibrium ratio \(e_{A\cup B}/e_K\) at a \(K\)-entrance, and the final total-escape ratio \(P_x(H_{A\cup B}=\infty)/P_x(H_K=\infty)\) at a \(K\)-exit, both lie in \([1-C_d\varepsilon,1]\), by the other-set hit bound and the buffer-escape argument in §5 of the first manuscript. For a within-\(K\) transition from \(x\in\Gamma_K\) to \(y\in K\), cutting off paths which visit \(J=(A\cup B)\setminus K\) before \(K\) loses at most \(P_x(H_J<\infty)\sup_{z\in J}h_K(z,y)\le C_d c_J s^{-2v}e_K(y)\). The original probability is at least \(c_d R_K^{-v}e_K(y)\) by (2) of the first manuscript. Thus this ratio too belongs to \([1-C_d\varepsilon,1]\), including componentwise zeros in the sense of the corresponding product inequality.

Fix lists of lengths \(m,n\ge1\). There are exactly two possible single-switch interleavings \(A^m B^n\) and \(B^n A^m\). By (4) and the other ratios, each contributes density \(g_s(1+O_d(\varepsilon(m+n)))\) relative to \(\mu_A\otimes\mu_B\); this error bound, not a uniform small-error claim for long lists, follows from \(1-\prod_j(1-t_j)\le\sum_j t_j\) with \(0\le t_j\le1\). All additional-switch terms have density at most
\[
C_ds^{-v}\big[(1+\epsilon_A)^{m-1}(1+\epsilon_B)^{n-1}-1\big],
\qquad \epsilon_K=C_d(R_K/s)^v.
\]
This is the sum in (3) of the first manuscript with the zero extra-run term omitted; allowing impossible run counts only raises the bound. Here \(\epsilon_A,\epsilon_B=O_d(\varepsilon^v)\), and the bracket is at most \(C_d(m+n)\varepsilon^v(1+\max\epsilon_K)^{m+n}\). The geometric marginal lengths control the squared integrals of these bounds uniformly for sufficiently large separation. In particular
\[
\left\|\frac{d\eta}{d(\mu_A\otimes\mu_B)}-2g_s\right\|_{L^2(\mu_A\otimes\mu_B)}\le C_d q\varepsilon . \tag{5}
\]

## 3. Observable dependence

In the Poisson pairing of the first manuscript, (5) approximates the first chaos by the rank-one operator of size \(2g_s\sqrt{c_Ac_B}\) on normalized constant one-particle vectors. Those vectors correspond exactly to \(\Xi_A,\Xi_B\), the first-chaos centered total counts. The Hilbert–Schmidt norm of all higher-chaos terms is \(O_d(q^2)\), since the first-chaos Hilbert–Schmidt norm is \(O_d(q)\); also \(q\le C_d\varepsilon^v\). This proves (1). Conditional expectation under the product law onto the two vacancy sigma-fields sends \(\Xi_A\Xi_B\) to \(W_AW_B\), does not increase the error norm, and sends the cloud density to the vacancy density. Each \(W_K\) is centered and has \(L^2\) norm at most one.

The TV and \(\chi^2\) formulas follow by taking the \(L^1\) and squared \(L^2\) norms of the density minus one. For maximal correlation, use the operator norm on centered \(L^2\), bounded for the residual by its Hilbert–Schmidt norm. For bounded-observable covariance, the leading term factors and \(\sup_{0\le f\le1}|\mathbb E[fW_K]|=\mathbb E|W_K|/2\), attained by the sign test; the uniform error follows by Cauchy–Schwarz. Finally §5 of the first manuscript gives one \([0,1]\)-valued vacancy observable with
\[
|\mathbb E[F_K W_K]|=|\mathbb E[F_K\Xi_K]|
=\sqrt{u/c_K}\,\left|\int\mathbb E[D_aF_K]\,d\mu_K(a)\right|\ge c_{d,u}>0,
\]
by the Poisson add-one identity, the single-excursion derivative lower bound, and the common sign of all derivatives. The constants can be chosen uniformly on compact positive intensity intervals, as the vacancy probability has a positive infimum and the variance estimates a finite supremum there. Hence both \(M_K,V_K\) are uniformly bounded below in this regime, proving the relative assertions.