# Metric approximation in every Lipschitz-free space over an RCD space

Research manuscript candidate, 17 December 2026.

**Theorem.** Let \((X,d,\mathfrak m)\) be a complete separable full-support \(RCD(K,\infty)\) metric measure space, with the usual locally finite reference measure (finite on bounded balls). For any base point \(o\in X\), its real Lipschitz-free space \(\mathcal F(X)\) has the metric approximation property. No finite-dimensional, properness, doubling, or compactness hypothesis is imposed. More generally, the conclusion holds for the Markov-kernel criterion stated below.

The metric approximation property means that the identity is a limit of norm-at-most-one finite-rank operators, uniformly on every compact subset of the Banach space. This is stronger than the bounded approximation property supplied for doubling metric spaces, e.g. by [Lancien–Pernecká, Corollary 2.2](https://arxiv.org/abs/1207.1583). It is not a statement on general doubling spaces or arbitrary closed subsets of finite-dimensional Banach spaces. Previous MAP results for [certain Euclidean subsets](https://arxiv.org/abs/1501.07036) and [closed \(C^1\) submanifolds](https://doi.org/10.1016/j.jmaa.2023.127073) concern the inherited ambient metric under their own assumptions; here the metric is the intrinsic \(RCD\) metric.

## 1. A general Markov-kernel criterion

Let \(X\) be complete separable. Suppose there are Markov kernels \(P_t^x\) on \(X\) for \(0<t\le1\), taking values in the probabilities with finite first moment, and functions \(L_t\ge1,\ c_t\ge0\), \(L_t\to1\), satisfying:
\[
\begin{gathered}
 W_1(P_t^x,P_t^y)\le L_t d(x,y),\qquad
 W_1(P_t^x,\delta_x)\longrightarrow0\quad(t\downarrow0,\ x\text{ fixed}), \tag{1}\\
 |P_t h(x)|^2\le P_t |h|^2(y)\exp(c_t d(x,y)^2)
       \quad(x,y\in X,\ h\ \text{bounded Borel}),               \tag{2}
\end{gathered}
\]
where \(P_t h(x)=\int h\,dP_t^x\) and \(\delta_x\) in (1) is the point mass. Then \(\mathcal F(X)\) has MAP.

Fix \(t>0\). For any bounded Borel \(e\), (2) implies \(P_t^x\ll P_t^y\) (test indicators of null sets) and its probability density \(k_{xy}\) has \(L^2(P_t^y)\) norm at most \(\exp(c_t d(x,y)^2/2)\). Indeed the integral on the left of (2) is a bounded functional on bounded tests in \(L^2(P_t^y)\), which are dense there, so the Riesz representative is the density. Because \(\int k_{xy} dP_t^y=1\),
\[
 |P_t e(x)-P_t e(y)|
 \le \sqrt{\exp(c_t d(x,y)^2)-1}\,
                 \big(P_t |e|^2(y)\big)^{1/2}. \tag{3}
\]
A second use of (2) on \(|e|^2\) at \((y,o)\) gives
\[
  \big(P_t |e|^2(y)\big)^{1/2}
      \le \exp\big(c_t d(y,o)^2/4\big) \|e\|_{L^4(P_t^o)} .
\]
Thus for each finite \(R\), for all such \(e\),
\[
 \operatorname{Lip}\big((P_t e)|_{\overline B(o,R)}\big)
       \le C_{t,R}\|e\|_{L^4(P_t^o)} . \tag{4}
\]
The bound follows from boundedness of \(\sqrt{e^{c_t s^2}-1}/s\) on \(0<s\le2R\), including its limit at zero. Crucially, the right side is measured using just one tight probability and not a uniform spatial discretization of the entire ball.

## 2. Logarithmic cutoffs and finite-dimensional discretization of the kernel

Write \(r(x)=d(x,o)\). For \(R_0>0\) and \(0<\varepsilon<1\), take
\[
 \chi(x)=\min\{1,\max\{0,\,1-\varepsilon\log(r(x)/R_0)\}\},
\]
with value \(1\) at \(r=0\). This function vanishes at radii \(\ge R:=R_0 e^{1/\varepsilon}\). Multiplication by \(\chi\) acts on real \(\mathrm{Lip}_0(X)\) with norm at most \(1+\varepsilon\). More generally if \(g(o)=0\) is only \(M\)-Lipschitz on the closed ball \(\overline B(o,R)\), then \(\chi g\) extended by zero off the ball is globally \((1+\varepsilon)M\)-Lipschitz. For \(r(x)\le r(y)\) and both points inside, estimate
\[
 |\chi(x)g(x)-\chi(y)g(y)|
 \le \chi(y)|g(x)-g(y)|+|\chi(x)-\chi(y)|\,|g(x)|.
\]
The second term is at most \(\varepsilon M r(x)\log(r(y)/r(x))\le\varepsilon M d(x,y)\) when \(r(x)>0\) (if \(r(x)=0\) it vanishes). If \(y\) is outside the ball the first term is zero and the second estimate still applies, since \(\chi(y)=0\). Thus there is no need to extend \(g\) itself or find paths inside the ball.

Let \(f\in\mathrm{Lip}_0(X)\) with \(\operatorname{Lip} f\le1\). The exact cutoff smoothing operator is
\[
 U f(x)=\chi(x)\big(P_t(\chi f)(x)-P_t(\chi f)(o)\big).
\]
Since (1) implies \(\operatorname{Lip}P_t(\chi f)\le L_t(1+\varepsilon)\), we have
\[
                       \|U\|\le (1+\varepsilon)^2 L_t . \tag{5}
\]
We now replace \(\chi f\) inside \(P_t\) by a function involving finitely many evaluations of \(f\), uniformly for the whole unit ball of \(\mathrm{Lip}_0(X)\).

Given any \(\delta>0\), take a compact \(C\subset X\) with \(P_t^o(X\setminus C)\) sufficiently small. Choose a finite net of \(C\) of radius \(\alpha>0\), and a Borel map \(p:C\to X\) to its net points with \(d(y,p(y))\le\alpha\); put \(p(y)=o\) off \(C\). Use
\[
 Q f(y)=\chi(y) f(p(y)).
\]
For \(e_f=Qf-\chi f\), \(|e_f|\le\alpha\) on \(C\), \(|e_f|\le R\) elsewhere because \(f(o)=0\) and \(\chi\) vanishes outside radius \(R\). In particular \(\|e_f\|_{L^4(P_t^o)}\le \alpha+R P_t^o(X\setminus C)^{1/4}\le\delta\), by choice of \(\alpha\) and \(C\), independently of \(f\). The finite-rank dual approximation is
\[
 V f(x)=\chi(x)\big(P_t Qf(x)-P_t Qf(o)\big).
\]
By (4) and the localized cutoff estimate, \(\|V-U\|\le (1+\varepsilon) C_{t,R}\delta\) in Lipschitz operator norm. We choose \(\delta\) so this is at most \(\varepsilon\).

For clarity, the dual estimate yields an actual finite-rank map on \(\mathcal F(X)\), not just an approximation acting abstractly on its dual. Denote the canonical evaluations by \(\mathbf d_x\), with \(\mathbf d_o=0\), and the distinct chosen values of \(p(\cdot)\) by \(z_k\) (including \(o\) if necessary). Its finite-rank preadjoint is
\[
  T\mathbf d_x
   =\chi(x)\sum_k\left[
       \int \chi(y)\mathbf 1_{\{p(y)=z_k\}}\,d(P_t^x-P_t^o)(y)
                        \right]\mathbf d_{z_k}.
\]
It is well defined by dual pairing with \(V f\), bounded by the Lipschitz operator norm of \(V\), and extends from the dense span of evaluations. Its range is finite dimensional.

Fix \(R_0=1/\varepsilon\), \(t=t(\varepsilon)\downarrow0\), and the discretization above. For each fixed \(x\), eventually \(\chi(x)=1\) and \(\chi(o)=1\). By (1),
\[
 \sup_{\operatorname{Lip} f\le1}|U f(x)-f(x)|
 \le (1+\varepsilon)\big[W_1(P_t^x,\delta_x)
                              +W_1(P_t^o,\delta_o)\big]\longrightarrow0.
\]
Also \(\sup_{\operatorname{Lip} f\le1}|(V-U)f(x)|\le\varepsilon d(x,o)\) since \(V-U\) vanishes at \(o\). This proves \(T\mathbf d_x\to\mathbf d_x\) in free-space norm. By (5), \(\|T\|\le(1+\varepsilon)^2L_t+\varepsilon\to1\) as an upper bound. Replacing \(T\) by \(T/\max(1,\|T\|)\) yields finite-rank contractions converging strongly to the identity on the dense evaluation span and hence on all of \(\mathcal F(X)\). An ordinary finite-net argument upgrades this to uniform convergence on compact subsets. This completes the criterion.

## 3. Application to \(RCD(K,\infty)\)

Take the conservative heat measures \(P_t^x=\mathcal H_t\delta_x\) on the space. The identification with the \(W_2\)-continuous \(EVI_K\) gradient flow of entropy on \(\mathcal P_2(X)\), and \(W_2\)-contraction with factor \(e^{-Kt}\), hold for the usual full-support, possibly infinite-measure setting: see [Ambrosio–Gigli–Mondino–Rajala, Theorem 6.1(iii), §7.1 (7.2) and Theorem 7.1](https://arxiv.org/abs/1207.4924) (and the \(W_2\) estimate is restated as (3.1) in Li below). In particular \(W_2(\mathcal H_t\delta_x,\delta_x)\to0\) and \(W_1\le W_2\), so (1) holds with \(L_t=\max(1,e^{-Kt})\). [Li, *Dimension-Free Harnack Inequalities on \(RCD(K,\infty)\) Spaces*, Theorem 3.1, (3.3) at \(p=2\)](https://arxiv.org/pdf/1308.6129#page=8) is exactly (2), with \(c_t=K/(e^{2Kt}-1)\) for \(K\ne0\) and \(1/(2t)\) for \(K=0\). It applies to bounded tests at every \(x,y\), without making \(\mathfrak m\) a probability. The Markov kernels have finite second moments, and \(P_t^o\) is tight by completeness and separability. This proves the theorem, including intrinsic finite-dimensional Alexandrov/Ricci-limit examples and dimension-unbounded cases. The reference measure is not used in the definition of the free space.

**Priority and limitations.** Targeted exact searches for metric approximation of free spaces over \(RCD\), Alexandrov, or heat-kernel geometries found no theorem in this scope. Known bounded approximation over doubling metrics, positive MAP for specified Euclidean subsets, and negative examples with no approximation over arbitrary compact sets are compatible. The useful new mechanism is the \(L^4(P_t^o)\) control of the local Lipschitz discretization error, removing any need to cover a nonproper ball by finitely many balls or obtain pointwise all-space estimates. The ambient Riemannian results are not all firsts, and no claim is made for nonlinear heat on arbitrary \(CD\) spaces or for metric spaces without the stated contracting and Harnack-regularizing kernels.