# A cusp profile for random torus distance laws, with applications to coin gaps

Research draft, December 18, 2026. The new part is a tail theorem for the **whole** distance law and its statistics, not the existence of Marklof's Frobenius limit or Marklof–Strömbergsson's circulant distance-law limit.

## 1. Statement and the deterministic layer comparison

Let \(d\ge 2\), let \(B\subset\mathbb R^d\) be any full-dimensional compact convex body containing zero (possibly on its boundary), and let \(L\) be Haar-random among unimodular lattices. For uniform \(x\) on \(\mathbb R^d/L\), put
\[
 D_{B,L}(x)=\inf\{t\ge0:(x+L)\cap tB\ne\varnothing\},\qquad
 \nu_{B,L}=\operatorname{Law}_x D_{B,L}(x),\qquad
 \rho_{B,L}=\sup\operatorname{supp}\nu_{B,L}.
\]
These are the directed gauge-distance law and the covering radius. Indeed \(tB+L\) is closed; when it fails to cover, it misses an open set, so its complement on the torus has positive measure. Thus the essential and pointwise supremum agree. For fixed \(t>0\) the CDF is the torus measure of the image of \(tB\). It depends continuously on \(L\): representing nearby lattice bases continuously, the indicator on a fixed parametrizing cube converges off preimages of the countable union of \(\partial(tB)+L\), a null set. The same boundary argument in \(t\) shows the CDF is continuous (also at zero), so \(L\mapsto\nu_{B,L}\) is weakly continuous.

Write \(\mathsf U_s\) for uniform law on \([0,s]\) with \(\mathsf U_0=\delta_0\). A statistic \(\Phi\) below is weakly Borel on compactly supported probability laws on \([0,\infty)\), positively homogeneous of degree one under dilation of the variable, and \(K_\Phi\)-Lipschitz in \(W_\infty\) (essential supremum transport cost). Assume \(c_\Phi=\Phi(\mathsf U_1)>0\). Examples include any positive quantile, the right endpoint, and any positive-order \(L^p\) norm with \(p\ge1\). Then
\[
 \mathbb P(\Phi(\nu_{B,L})>R)
 =\frac{c_\Phi^d\, |(B-B)^\circ|}{2\zeta(d)}R^{-d}
  +O_{B,\Phi,d}\big(R^{-d-1-1/(d-1)}\big).                                      \tag{1}
\]
In particular this covers mean, median, and all \(p\)-moment roots simultaneously as possible choices of \(\Phi\), with factors \(1/2\), \(1/2\), and \((p+1)^{-1/p}\) in place of \(c_\Phi\). If \(\widehat\nu_{B,L}\) is the law divided spatially by \(\rho_{B,L}\), then
\[
 \mathbb E\big[W_\infty(\widehat\nu_{B,L},\mathsf U_1)\mid \rho_{B,L}>R\big]
 \ll_{B,d}R^{-1-1/(d-1)}.                                                        \tag{2}
\]
For several fixed statistics of this *same* distance law, the joint upper tail at thresholds \(b_i R>0\) has (1) with \(c_\Phi\) replaced by \(\min_i c_{\Phi_i}/b_i\), and the same power error. This follows directly by taking the minimum of the scaled statistics.

Here is the geometric input, valid for every lattice with a layered presentation, whether or not it is highly eccentric. Let \(v\) be a unit vector, with \(v\cdot L=a\mathbb Z\), \(a>0\). Then \(L_0=L\cap v^\perp\) is a full rank \((d-1)\)-dimensional lattice and every nonempty layer is its translate. Let \(w=w_B(v)=\max_B v\cdot u-\min_B v\cdot u>0\), and let \(b+rB_2^d\subset B\) be a fixed ball with \(r>0\). Put
\[
 q=a/w,\qquad \varepsilon=\operatorname{covrad}_2(L_0)/r .
\]
For \(t\ge0\), a necessary condition to meet \(tB\) is for the phase \(v\cdot x\bmod a\) to belong to the projection of \(tB\) modulo \(a\). The phase is uniform since the homomorphism of compact tori is onto. This gives CDF upper bound \(\min(t/q,1)\).

For \(t\ge\varepsilon\) we have
\[
 (t-\varepsilon)B+\varepsilon b+\varepsilon r B_2^d\subset tB .
\]
If the phase belongs to the projection of \((t-\varepsilon)B+\varepsilon b\) modulo \(a\), choose a center in that set in a matching layer. The ball of radius \(\varepsilon r\) in the layer about that center meets the affine lattice layer, by its Euclidean covering radius. Thus the full CDF is bounded below by \(\min((t-\varepsilon)_+/q,1)\). We have proved the distributional sandwiches
\[
 \mathsf U_q \ \le_{\mathrm{st}}\ \nu_{B,L}\
 \le_{\mathrm{st}}\ \mathsf U_q+\varepsilon,\qquad q\le\rho_{B,L}\le q+\varepsilon. \tag{3}
\]
The stochastic orders jointly couple through quantiles: for almost every \(s\in(0,1)\), the quantile lies in \([sq,sq+\varepsilon]\). This also contains \(s\rho_{B,L}\). In particular
\[
 W_\infty(\nu_{B,L},\mathsf U_q)\le\varepsilon,\qquad
 W_\infty(\widehat\nu_{B,L},\mathsf U_1)\le\min(1,\varepsilon/\rho_{B,L}).          \tag{4}
\]
The shift \(\varepsilon b\) was used only within the smaller slice and changes no phase measure; \(B\) need not be symmetric or have zero as an interior point.

## 2. Haar integration in the cusp

Use [Strömbergsson 2012, §§2.1–2.3, especially (2.12)–(2.14), Lemmas 1 and 5, and (2.24)–(2.30)](https://arxiv.org/pdf/1104.0108#page=7). Here are the precise inputs in our notation. On a reduced fundamental domain, the coordinate \(a\) in his decomposition has \(v\cdot L=a\mathbb Z\); up to rotation, \(L_0=a^{-1/(d-1)}L'\) for \(L'\) unimodular in dimension \(d-1\). If \(\rho_{\Delta_d,L}>R\), where \(\Delta_d=\{u_i\ge0,\sum u_i\le1\}\), the reduced representative has \(a\ge C_d^{-1}R\) (Lemma 1). For \(A>1\) the part with \(a>A\) can be integrated over \(a>A,\ v\in S^{d-1}_\pm,\ u\in(-1/2,1/2]^{d-1},\ L'\in X_{d-1}\), with Haar density
\[
 \frac{1}{\zeta(d)}\,a^{-d-1}\,da\,dv\,du\,d\mu_{d-1}(L').
\]
Here \(S^{d-1}_\pm\) chooses one of \(v,-v\) with ordinary surface measure. Lemma 5 gives symmetric-difference contribution \(O_d(A^{-2d})\) against bounded integrands, and it is zero for \(d=2\). This is his cusp chart with normalized Haar, not an independence assertion for the whole space. Also
\(\mathbb E_{\mu_{d-1}}\operatorname{covrad}_2(L')<\infty\). For \(d=2\) the lattice in one dimension is \(\mathbb Z\). Otherwise this follows from \(\Delta_{d-1}\subset B_2^{d-1}\) and Strömbergsson's Theorem 2 in dimension \(d-1\), whose covering-radius tail is \(O(R^{-(d-1)})\).

Choose a translated positive multiple of \(\Delta_d\) inside \(B\); covering of the entire space is invariant under translating the test body, hence \(\rho_{B,L}\le C_B\rho_{\Delta_d,L}\). Since homogeneity gives \(\Phi(\delta_0)=0\), we have \(|\Phi(\nu_{B,L})|\le K_\Phi\rho_{B,L}\). Thus an event in (1), or the event in (2), lies in \(a>A=\kappa R\) with a fixed sufficiently small \(\kappa>0\). Take \(\kappa<\min_{v}w_B(v)/c_\Phi\) as well for (1).

On the cusp chart (4) gives
\[
 |\Phi(\nu_{B,L})-c_\Phi a/w_B(v)|
 \le K_\Phi r^{-1}a^{-1/(d-1)}\operatorname{covrad}_2(L').
\]
For each \(v,u,L'\), changing the threshold indicator to that of \(a>w_B(v)R/c_\Phi\) can matter only when \(a\) lies in a window around this endpoint of length at most
\(C_{B,\Phi} R^{-1/(d-1)}\operatorname{covrad}_2(L')\); use \(a>\kappa R\) for the first bound. Integration against \(a^{-d-1}\) costs \(O_{B,\Phi,d}(R^{-d-1-1/(d-1)})\) after averaging \(L'\). The cusp chart error is at most this order. The integral of the replacement indicator is exactly
\[
 \frac{c_\Phi^d R^{-d}}{d\zeta(d)}
   \int_{S^{d-1}_\pm} w_B(v)^{-d}dv
 =\frac{c_\Phi^d R^{-d}}{2\zeta(d)} |(B-B)^\circ|,
\]
by polar coordinates, \(w_B=h_{B-B}\) even. This proves (1). For (2), the error integrand is bounded by one on the exceptional set and at most
\(C_B a^{-1/(d-1)}\operatorname{covrad}_2(L')/R\) on the chart on \(\{\rho>R\}\); dropping this event once restricted to \(a>\kappa R\) makes its expectation \(O(R^{-d-1-1/(d-1)})\). Divide by (1) for the right endpoint. Both estimates allow \(d=2\).

## 3. Coin gaps, not only the largest gap

Let \(\boldsymbol a=(a_1,\ldots,a_d,m)\) be uniform among primitive positive integer vectors in \(T\mathcal D\), where \(\mathcal D\subset(0,\infty)^{d+1}\) is a bounded Jordan-measurable positive-volume region with compact closure in that orthant, and \(T\to\infty\). Set
\[
 P=(m\textstyle\prod_i a_i)^{1/d},\quad
 S=\langle a_1,\ldots,a_d,m\rangle,\quad
 G=\#(\mathbb N_0\setminus S),\quad F=\max(\mathbb N_0\setminus S),\quad
 \Xi_{\boldsymbol a}=P^{-1}\sum_{j\notin S}\delta_{j/P}.
\]
The label \(m\) need not be the multiplicity. Jointly,
\[
 (F/P,\Xi_{\boldsymbol a})\ \Longrightarrow\
 (\rho_{\Delta_d,L},\Xi_L),\qquad
 \Xi_L(dt)=\mathbb P_x(D_{\Delta_d,L}(x)>t)\,dt,                                     \tag{5}
\]
with weak convergence for finite measures. In particular normalized genus tends to \(Z=\int D_{\Delta_d,L}(x)\,dx\). For \(q\ge0\), the normalized Sylvester sum \(P^{-(q+1)}\sum_{j\notin S} j^q\) tends jointly (along any finite set of \(q\)'s) to \(\int D_{\Delta_d,L}(x)^{q+1}dx/(q+1)\), interpreting the \(q=0\) summand as 1. The scalar upper tails are
\[
 \mathbb P(Z>R)=\frac{d+1}{2^{d+1}\zeta(d)}R^{-d}+O_d(R^{-d-1-1/(d-1)}).
                                                                                \tag{6}
\]
For the \((q+1)\)-st root of the limiting Sylvester sum, use (1) with \(c_\Phi=((q+1)(q+2))^{-1/(q+1)}\) and the same error, replacing the leading coefficient by \((d+1)c_\Phi^d/(2\zeta(d))\). These are tails of limiting laws, not a uniform \(T,R\) two-parameter assertion. Even without a claim of atomlessness for these statistics, the leading constants also hold with iterated \(R\to\infty\) and \(\limsup_T\) or \(\liminf_T\) of the large-generator upper-tail probabilities, by weak convergence and the identical leading tails on both sides of any potential atoms. For comparable generators as here, moments of order \(p<d/(q+1)\) of the normalized Sylvester sum converge as well: for finite \(T\) the sum is at most \(((F+1)/P)^{q+1}\), and the corresponding \(R^{-d}\) uniform tail for \((F+\sum a_i+m)/P\) is [Strömbergsson, Theorem 3 and (1.14) under comparability](https://arxiv.org/pdf/1104.0108#page=4).

To prove these claims, put \(D=\operatorname{diag}(a_1,\ldots,a_d)\),
\[
 \Lambda=\{u\in\mathbb Z^d:\boldsymbol a_{1:d}\cdot u\equiv0\bmod m\},\qquad
 L_{\boldsymbol a}=P^{-1}D\Lambda .
\]
Primitivity gives \([\mathbb Z^d:\Lambda]=m\). For each \(r\bmod m\) write \(w_r=\min(S\cap(r+m\mathbb Z))\), using \(r\in\{0,\ldots,m-1\}\); a minimum uses no \(m\). Fundamental grid cells of the torus of \(D\Lambda\) are the \(m\) translates of \(\prod_i[0,a_i)\) based at representatives \(Du_r\) of the residue labels \(r\). Within a cell at point \(Du_r+y\), a coordinate of \(D(u_r+\lambda)+y\) is nonnegative iff the corresponding integer coordinate of \(u_r+\lambda\) is nonnegative. Hence, after dividing by \(P\), the distance is exactly
\[
 (w_r+\textstyle\sum_i y_i)/P .
\]
Consequently \(\nu_{\Delta_d,L_{\boldsymbol a}}\) is the law of \(w_U/P\) plus an independent uniform-cell coordinate sum divided by \(P\), with \(U\) uniform on residues. In particular
\(\rho_{\Delta_d,L_{\boldsymbol a}}=(F+m+\sum_i a_i)/P\) and \(\int D_{\Delta_d,L_{\boldsymbol a}}=(G+(m-1+\sum_i a_i)/2)/P\).
Both equalities are exact, including the fact that the distance supremum on a half-open cell need not be attained. For the genus use \(G=(\sum w_r)/m-(m-1)/2\) by counting the progression gaps in each residue.

For a bounded Lipschitz test \(\varphi\), approximate each residue progression \(r,r+m,\ldots,w_r-m\) by an integral from \(0\) to \(w_r/P\). The Riemann error over all residues is at most
\[
 (m/P)\|\varphi\|_\infty+(m/P)\,(\tfrac1m\sum_r w_r/P)\operatorname{Lip}(\varphi).
\]
The first term covers the omitted left interval up to \(r/P\); the second bounds each interval of length \(m/P\). Replacing \(w_r/P\) by the cell distance changes the integral by at most \(\|\varphi\|_\infty\sum_i a_i/P\). These errors tend to zero, uniformly on compact lattice sets, since \(\sum_i a_i/P+m/P=O_{\mathcal D}(T^{-1/d})\).

For completeness, the primary lattice convergence needed here follows from [Marklof–Strömbergsson, Theorems 3–4](https://arxiv.org/pdf/1103.3152#page=10), based on [Marklof's horosphere theorem](https://arxiv.org/abs/0902.3557). First take \(m\) to be the largest label, partitioning the input region into coordinate-order pieces if necessary, since all statistics in (5) are permutation invariant. Their unit-weight Theorem 3 gives \(m^{-1/d}\Lambda\Rightarrow L\). Applying it to subregions of \(\mathcal D\) also gives joint convergence with \(\boldsymbol a/T\) and independence of the limiting lattice; this follows by simple rectangular approximation of tests on the bounded data region, using tightness on the lattice factor. Then \(L_{\boldsymbol a}= (\prod_i a_i)^{-1/d}D(m^{-1/d}\Lambda)\) has Haar limit too, because the prefactor is a continuous determinant-one diagonal map depending only on \(\boldsymbol a/T\). The coordinates remain in a compact positive range, so this is an ordinary continuous-mapping argument. Covering radius is continuous in \(L\) ([Marklof–Strömbergsson, Lemma 4 and p. 11](https://arxiv.org/pdf/1103.3152#page=11), citing [Marklof](https://arxiv.org/pdf/0902.3557)). The map from \(\nu_{\Delta_d,L}\) to its tail-density measure is continuous on bounded-support sets in the weak topology: integrals against \(\varphi\) are \(\int(\int_0^s\varphi(t)\,dt)d\nu(s)\). The preceding compact error then proves (5), and the compact support control by \(F/P\) justifies convergence of power integrals as well. Finally \(|(\Delta_d-\Delta_d)^\circ|=d+1\) by [Strömbergsson, Lemma 6](https://arxiv.org/pdf/1104.0108#page=11), giving (6).

There is a shape conclusion: condition on \(F/P>R\), first let \(T\to\infty\), then \(R\to\infty\). The \(F\)-scaled finite measures \(F^{-1}\sum_{j\notin S}\delta_{j/F}\) converge in probability, in the weak topology in this two-limit sense, to \((1-t)\mathbf 1_{0<t<1}\,dt\). In the limiting lattice law, (2) bounds the conditional expected \(L^1\) density error by \(O(R^{-1-1/(d-1)})\): the density of the rescaled gap profile is the survival function of \(\widehat\nu_{\Delta_d,L}\), and in one dimension the integral of the difference of CDFs is \(W_1\le W_\infty\). For each fixed \(R\), the event threshold for \(\rho\) has no atom by Marklof's Frobenius theorem, so the conditional weak convergence follows from (5). This does not assert \(L^1\) convergence of the discrete gap measures. In particular the genus-to-Frobenius ratio tends to \(1/2\) in this iterated conditional regime.

## 4. Relation to the exact previous results

[Marklof–Strömbergsson 2013, §5.2, (5.4)–(5.9)](https://arxiv.org/pdf/1103.3152#page=21) already write the directed and undirected torus distance laws, moment limits, and joint empirical distance-law convergence for random circulants; they explicitly defer further properties of the limit law to future work. Those results, and Marklof's largest-gap case, are not claimed as new. [Strömbergsson 2012, Theorem 2](https://arxiv.org/pdf/1104.0108#page=3) is exactly (1) for \(\Delta_d\) and the right endpoint, and his cusp parametrization is used in §2. The new step (3) controls all torus quantiles rather than only the existence of a largest empty translate. The resulting functional tail constants and triangular coin-gap cusp profile are distinct from the known covering-radius marginal and the recent Wilf extremal-density question. Targeted searches for the average-distance-law far tail, conditional uniform cusp law, and random fixed-generator genus far tail did not locate these statements; this is a scoped priority check, not a claim about every related geometry-of-numbers limit.
