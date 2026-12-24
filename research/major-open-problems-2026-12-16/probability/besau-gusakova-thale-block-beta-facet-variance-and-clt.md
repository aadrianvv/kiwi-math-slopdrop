# Facet variance and a quantitative CLT for all block-beta products

[Besau–Gusakova–Thäle, Open Problem 5.6 (2024), printed pp. 34–35](https://arxiv.org/pdf/2411.19163#page=35) asks for facet-number variance asymptotics, a CLT, and a rate of convergence; equal-dimensional ball products are explicitly singled out near the question. We prove all three in the original model, including ties and the full integrable range of beta parameters. The pure uniform cube is not a new special case: [Calka–Yukich, Theorem 1.3](https://arxiv.org/abs/1601.08025) gives the Poisson variance asymptotic for simple polytopes, and [Bárány–Reitzner](https://arxiv.org/abs/1010.3582) prove a quantitative Poisson \(f\)-vector CLT for uniform samples in polytopes. [Calka–Schreiber–Yukich, Theorem 8.1](https://arxiv.org/abs/0912.4339) gives uniform single-ball variance asymptotics. This supersedes the [strict-leading-block special case](besau-gusakova-thale-unique-leading-block-facet-fluctuations.md) for symmetric block-beta laws. The different [asymmetric interval-mark cylinder](besau-gusakova-thale-beta-cylinder-facet-variance-rate.md) is not subsumed. The [exact mean constants](../geometry/besau-gusakova-thale-all-beta-exact-faces-and-weighted-loss.md) do not imply the theorem below.

Let \(\mu=\bigotimes_{i=1}^{k}\mu_{\beta_i,d_i}\) on \(K=\prod_{i=1}^{k} B^{d_i}\), where the \(i\)-th density is proportional to \((1-|x_i|^2)^{\beta_i}\), \(\beta_i>-1\). Put \(d=\sum d_i\ge2\) and
\[
 a_i=1+\beta_i,\quad r_i=(d_i-1)/2,\quad q_i=a_i+r_i,\quad
 \alpha_i=r_i/q_i,\quad \alpha=\max_i\alpha_i,\quad
 I=\{i:\alpha_i=\alpha\},\quad J=I^c,\quad \ell=|I|.
\]
For \(S_n=n^\alpha(\log n)^{\ell-1}\), there is a constant \(v\in(0,\infty)\) described in (9) below, such that in either Poisson input of mean \(n\) or fixed-count input of size \(n\),
\[
 \operatorname{Var}f_{d-1}(P_n)\sim v S_n,\qquad
 d_{\rm K}\!\left(\frac{f_{d-1}(P_n)-\mathbb E f_{d-1}(P_n)}
                              {\sqrt{\operatorname{Var}f_{d-1}(P_n)}},N(0,1)\right)
       =\begin{cases}
           O(n^{-\eta}) &\alpha>0,\\
           O((\log n)^{-\eta}) &\alpha=0
         \end{cases}                                                \tag{1}
\]
for some \(\eta>0\). Neither bound claims the optimal rate. The variance and strict positivity proofs are independent of normal approximation. The original adjusted dimension \(k_i=(d_i+\beta_i)/(1+\beta_i)\) satisfies \(\alpha_i=(k_i-1)/(k_i+1)\), so (1) determines the exponent and logarithmic factor in the original parameters.

## 1. Dyadic cap windows and a cross-scale covariance bound

Use the [dyadic facet detector](../geometry/besau-gusakova-thale-negative-beta-all-faces-and-missing-volume.md). For completeness, an oriented cap is \(\sum_i v_i D_i(u_i,x_i)<h\), with \(D_i(u,x)=1-u\cdot x,\ v_i\ge0\), and set \(t_i=h/v_i\), taking \(t_i=\infty\) if \(v_i=0\). Its section consists of equality. For \(t_i\le1\) set \(b_i=2^{-j_i}\) by \(b_i/2<t_i\le b_i\), and set \(b_i=1\) otherwise. Snap \(u_i\) to a deterministic nearest point of a \(c_0\sqrt{b_i}\)-separated covering net in \(\mathbb S^{d_i-1}\), \(c_0=(64k)^{-1/2}\) (for \(d_i=1\) use the two-point sphere). At label \((b,u')\), the inner patch \(I_b(u')\) is the product of \(\{D_i(u_i',x_i)\le c_0^2 b_i\}\), and the outer patch \(U_b(u')\) is the product of \(\{D_i(u_i',x_i)\le2 b_i\}\) for \(b_i<1\) and full blocks for \(b_i=1\). Every cap of the label contains the inner patch strictly, and its cap **and section** are contained in the outer patch. This follows by the two-sided direction perturbation bound \(D_i(u',x)\le D_i(u,x)+\varepsilon\sqrt{2D_i(u,x)}+\varepsilon^2/2\) when \(|u'-u|\le\varepsilon\). The one-block mass of a depth-\(t\) cap is comparable to \(t^{q_i}\) for \(0<t\le1\), by its one-dimensional marginal. Consequently, with \(P_b=\prod b_i^{q_i}\) and \(z_b=nP_b\), the inner and outer patch masses are bounded below by \(cP_b\) and above by \(CP_b\), respectively. The number of direction labels at fixed \(b\) is \(O(\prod b_i^{-r_i})\).

A label score \(Y\) counts its facet tuples, possibly with any deterministic geometry-dependent weight in \([0,1]\). It is **exactly** computed by enumerating the oriented tuples in \(U_b\), testing their labels/weights, and verifying empty caps inside \(U_b\), since no exterior point can lie in those caps. All samples are in general position almost surely. For Poisson samples use the oriented-tuple convention also if the total sample has exactly \(d\) points; changing to zero for a deficient-dimensional hull changes every needed moment by an exponentially small error. Zero normal weights and angle or depth ties may be assigned deterministic labels. A union over the overlap patterns of two \(d\)-tuples, with \(s\) distinct vertices, gives in either sampling model
\[
 \mathbb EY^2\le C\sum_{s=d}^{2d}z_b^s e^{-c z_b}
                   \le C z_b^d(1+z_b)^d e^{-c z_b}.                  \tag{2}
\]
Indeed all selected vertices lie in \(U_b\setminus I_b\), and the remaining process avoids \(I_b\). For Poisson input also
\[
 \mathbb E|D_xY|^2
  \le {\bf1}_{x\in U_b}\,C z_b^{d-1}(1+z_b)^{d+1}e^{-c z_b},
 \qquad D_xY(\mathcal X)=Y(\mathcal X+\delta_x)-Y(\mathcal X).       \tag{3}
\]
If the inner patch already contains a point both scores vanish. Otherwise a nonzero change requires at least \(d-1\) old outer-patch points and is bounded by \(2(1+N_U)^d\), where \(N_U\) counts those points. Condition on no points in the inner patch and use the Poisson moment bound with the indicated lower cutoff \(d-1\). In particular (3) does not assume that facet insertion is monotone.

For two Poisson label scores, condition on the common patch: conditional on the process in \(U_b\cap U_c\) the two scores are independent. The Poisson Poincaré inequality and Jensen for the conditional add-one derivative give
\[
 |\operatorname{Cov}(Y,Y')|
 \le
 \left(\int_{U_b\cap U_c} \mathbb E|D_xY|^2\,n\,d\mu(x)\right)^{1/2}
 \left(\int_{U_b\cap U_c} \mathbb E|D_xY'|^2\,n\,d\mu(x)\right)^{1/2}. \tag{4}
\]
In this application one can derive (4) by bounding the variances of the two conditional means on the common-Poisson space and using Cauchy–Schwarz. With the uniform derivative bounds (3), this gives a **linear** factor in the intersection mass, not its square root. There are \(O(\prod_i\min(b_i,c_i)^{-r_i})\) intersecting pairs for fixed \(b,c\): in each block assign the smaller patch first; only \(O(1)\) of the larger-scale net points can meet it, since their centers must be at distance at most \(C\sqrt{\max(b_i,c_i)}\). Saturated scales have bounded nets and the same statement. Each intersection mass is \(O(\prod_i\min(b_i,c_i)^{q_i})\).

Let \(Y_b\) now sum over all direction labels at depth \(b\), and let \(b=2^{-j},c=2^{-j'}\). Combining (3)–(4) yields
\[
 |\operatorname{Cov}(Y_b,Y_c)|
 \le C n^\alpha \psi(z_b)\psi(z_c)
      2^{-\frac{1-\alpha}{2}\sum_i q_i |j_i-j'_i|}
      2^{-\sum_{i\in J}(\alpha-\alpha_i)q_i\max(j_i,j'_i)},           \tag{5}
\]
where \(\psi(s)=s^{(d-\alpha)/2}(1+s)^{(d+1)/2}e^{-c s}\) (constants can change). To see the factors, put \(T=\sum q_i\max(j_i,j'_i)=\tfrac12\sum q_i(j_i+j'_i+|j_i-j'_i|)\), and factor \(n\prod_i\min(b_i,c_i)^{a_i}=n^\alpha(z_bz_c)^{(1-\alpha)/2}2^{-\frac12(1-\alpha)\sum q_i|j_i-j'_i|}2^{-\sum_J(\alpha-\alpha_i)q_i\max(j_i,j'_i)}\). This estimate handles competing scales of the same adjusted dimension.

Here are the summation consequences used below. In (5) sum first over \(j'\), bounding \(\psi(z_c)\) by a constant and using the relative exponential factor, then over \(j\) with weight \(2^{-\sum_J(\alpha-\alpha_i)q_i j_i}\psi(n2^{-\sum q_i j_i})\). With the nonleading coordinates fixed, an interval of unit length for the total scale sum contains \(O((1+s)^{\ell-1})\) choices at total scale \(\le s+1\): fix all but one leading coordinate and the last lies in a bounded interval. Summing these bounds about \(s=\log_2 n\), with geometric suppression for small \(z_b\) and exponential suppression for large \(z_b\), gives \(O((1+\log n)^{\ell-1})\). The same proof allows any subset of \(j\)'s: \(z_b<T^{-1}\) and \(z_b>T\) cost a factor \(O(T^{-\delta})\) for some \(\delta>0\) in the \(\limsup\) after normalization by \(S_n\), also for \(T\) a fixed power of \(\log n\) or \(n\) (the shifted polynomial factor is absorbed). If \(\sum_{J} q_i j_i\ge C_1\log_2 T\), half its geometric weight gives a power of \(T\). If at least one leading coordinate is bounded and \(\ell\ge2\), the unit-interval count loses a power of \(\log n\); if \(\ell=1\) the bounded leading coordinate forces either \(z_b\) very large or a large nonleading sum. All these estimates apply to the variance of any weighted omitted sum supported on the specified bad labels, by (5); infinite label sums converge in \(L^2\) by the total tuple count bound.

For later use the fixed-count *single-scale* bound is the same as (2) times \(C\prod b_i^{-r_i}\). Indeed two disjoint patches of probabilities \(p_1,p_2\) have restriction maximal correlation at most \(\sqrt{p_1p_2/((1-p_1)(1-p_2))}\). For one observation only membership-indicator conditional means can pair on disjoint patches. For independent observations, the orthogonal centered coordinate-subset decomposition pairs only identical subsets, and tensors the one-coordinate bound there, so does not increase it. At a single scale only \(O(1)\) patches per patch overlap. When \(P_b\) is small, disjoint pairs cost an extra \(O(P_b)\) and \(\prod b_i^{-r_i}P_b\le1\); if \(P_b\) is bounded away from zero there are \(O(1)\) patches. This proves the claimed single-scale variance bound, including geometry-dependent weights. Minkowski and the same sum as above (using square roots) therefore give, in **both** models, a polynomially small centered \(L^2\) error relative to \(\sqrt{S_n}\) on dropping \(z_b\notin[n^{-\tau},n^\tau]\), for any fixed \(\tau>0\). The extra factor \((1+\log n)^{(\ell-1)/2}\) from Minkowski is harmless here. This does not claim a binomial cross-scale estimate.

## 2. Continuous scale averaging and the variance constant

Fix a sufficiently small \(b_*>0\) and \(L>1\). For this section only write \(b=(b_i)_{i\in I}\in(0,b_*)^\ell\) for **continuous** scales, and \(z=n\prod_{I} b_i^{q_i}\). For angular anchors \(u=(u_i)_{i\in I}\), let \(X_n(b,u)\) count the facets satisfying \(b_i/2<t_i<b_i\) and \(\angle(u_i^f,u_i)\le\sqrt{b_i}\) in every leading block, and \(t_j\ge L^{-1}\) for all \(j\in J\). Here \(u_i^f\) is the actual outward direction in that block. Write \(s_i(b_i)\) for the spherical area of that angular ball, using counting measure and area one in \(\mathbb S^0\), and \(\omega_i=|\mathbb S^{d_i-1}|,\ \kappa_i=|B^{d_i-1}|\), with \(\kappa_i=1\) if \(d_i=1\). Define the weighted count
\[
 F_{n,L}=\frac1{(\log 2)^\ell}
  \int_{0<b_i<b_*,\ L^{-1}\le z\le L}
  \int X_n(b,u)\prod_{i\in I}\frac{dS_i(u_i)}{s_i(b_i)}
                 \prod_{i\in I}\frac{db_i}{b_i}.                    \tag{6}
\]
Every facet contributes weight between zero and one: its angular integral is one and its full valid log-depth interval has length \(\log 2\) in each block. It has weight one whenever \(t_i<b_*/2\) in all leading blocks, \(t_j\ge L^{-1}\) in all nonleading blocks, and \(L^{-1}\le n\prod_{I}t_i^{q_i}\le L/2^{\sum_I q_i}\). Failures of the first condition have a bounded leading dyadic coordinate. Failures of the second have some nonleading \(b_j<2/L\). Failures of the third either have \(z_b\le C/L\), or have \(z_b\ge c\sqrt L\) or \(\sum_J q_i j_i\ge c'\log_2 L\). These exhaust the omitted weight. Formula (5) and the tail sums after it give for Poisson input
\[
 \limsup_{n\to\infty}
     S_n^{-1}\operatorname{Var}(H_n-F_{n,L})\le C L^{-\delta},       \tag{7}
\]
where \(H_n\) is the full count. This is a bound for the centered tail, not for its mean.

We give an integral representation of the variance of (6); in particular all log-depth phases are integrated rather than assumed equidistributed. At each leading anchor \(u_i\) use
\[
 x_i=(1-b_i H_i)u_i+\sqrt{b_i}s_i,\qquad s_i\in\mathbb R^{m_i},
 \quad m_i=d_i-1,
\]
and no change in nonleading marks. On bounded windows as all leading \(b_i\to0\) with \(z\) fixed, the rescaled Poisson process tends in intensity \(L^1\) to \(\Pi_z\) with intensity
\[
 z\prod_{i\in I}\left[c_{\beta_i,d_i}
       (2H_i-|s_i|^2)^{\beta_i}{\bf1}_{2H_i>|s_i|^2}\,ds_i\,dH_i\right]
             \prod_{j\in J} d\mu_{\beta_j,d_j}(x_j).                 \tag{8}
\]
The Jacobian power is \(b_i^{q_i}\). The finite level in (8) is \(2H_i-b_iH_i^2-|s_i|^2\). For negative \(\beta_i\), on a bounded window its derivative in \(H_i\) is bounded below, so its levels in \((0,\varepsilon)\) have weighted mass \(O(\varepsilon^{1+\beta_i})\) uniformly. Above that slab use dominated convergence; tensor the resulting block \(L^1\) statements. If \(m_i=0\) the tangential variable is absent.

For a normalized local plane use the cap inequality
\[
 \sum_{i\in I}\gamma_i H_i
    < A+\sum_{i\in I} p_i\cdot s_i+\sum_{j\in J}C_j\cdot x_j,
       \qquad \gamma_i>0,\quad\sum_{i\in I}\gamma_i=1 .
\]
Let \(B_i=p_i/\gamma_i\) and \(\Delta=A+\sum_I |p_i|^2/(2\gamma_i)+\sum_J|C_j|\). For \(\rho_i>0\) and \(w_i\in\mathbb R^{m_i}\) let \(X_z(\rho,w;L)\) count the \(d\)-tuples on such planes with empty open caps, with
\[
         \rho_i/2<\Delta/\gamma_i<\rho_i,\quad
                 |B_i-w_i|\le\sqrt{\rho_i}\ (i\in I),\qquad
                 \Delta\ge L^{-1}|C_j|\ (j\in J).
\]
The reference score is \(X_z(1,0;L)\). A bounded set in these tests of ratios and offsets yields a bounded deterministic window. Indeed completing the square gives in every leading block \(\gamma_i|s_i-B_i|^2/2\le\Delta\); the cap inequality then bounds all heights, using \(\Delta/\gamma_i\le\rho_i\) and the positive lower bound on \(\gamma_i\) supplied by all the depth-ratio tests and \(\sum\gamma_i=1\).

The exact finite cap deficit in this chart, for the same plane coefficients, is
\[
 h_b=A+\sum_{j\in J}|C_j|+
       \sum_{i\in I}\frac{\sqrt{\gamma_i^2+b_i|p_i|^2}-\gamma_i}{b_i}
       \ \longrightarrow\ \Delta ;
 \quad
 \frac{t_i}{b_i}=\frac{h_b}{\sqrt{\gamma_i^2+b_i|p_i|^2}},\qquad
 t_j=\frac{h_b}{|C_j|}.
\]
The rescaled leading normals tend to \(B_i\). These formulas follow by expressing the cap in the original coordinates and subtracting the hyperplane level from the sum of its block coefficient norms. For the second score with scales \(c_i=b_i\rho_i\) and anchors at tangent displacement \(\sqrt{b_i}w_i\) from \(u_i\), the conditions are exactly the indicated limiting tests. Either finite score is confined to the product of leading patches \(D_i(u_i,x_i)\le C b_i\) about its own anchors and all marks (use the direction perturbation bound). For fixed \(\rho,w\), both patches fit in one bounded window in the reference chart. In flat blocks (\(\mathbb S^0\)) a second anchor of different sign has a disjoint window, by choosing \(b_*\) sufficiently small.

Joint finite-window configuration convergence implies covariance convergence. Here the local plane of a tuple depends continuously on its locations away from affine degeneracies and the zero sum of leading height coefficients. All test boundaries are null. To verify this explicitly, condition on the tuple's projected positions in any coordinate hyperplane. Its \(d\) remaining coordinates have a density, and determine the \(d\) graph-plane coefficients by an invertible linear map. The reparametrization by \(\sum\gamma_i=1\) is smooth with smooth inverse where defined. After fixing slopes, the depth equalities are null in \(A\), the angular equalities are null in \(p_i\) for \(m_i>0\), and the zero coefficient hyperplanes are null. When \(m_i=0\), the angular test is constant for the identical sign. General position rules out further points on such a plane. Thus the finite tests converge on coupled bounded windows; uniformly bounded higher point-count moments give convergence of covariances. This reasoning requires only absolute continuity, not bounded density.

Put \(\lambda_i=\log\rho_i,\ z'=z\exp(\sum_I q_i\lambda_i)\). The compact-cutoff limit in the Poisson model is
\[
\begin{split}
 v_L:=\lim_{n\to\infty} S_n^{-1}\operatorname{Var}F_{n,L}
 &=C_*
 \int_{\substack{L^{-1}\le z\le L\\L^{-1}\le z'\le L}}
   (z')^{-\alpha}\,
    \operatorname{Cov}_{\Pi_z}\big(X_z(1,0;L),
                          X_z(e^\lambda,w;L)\big)
          \,\frac{dz}{z}\,d\lambda\,dw,\\
 C_*&=\frac{\prod_{i\in I}\omega_i}
       {(\log2)^{2\ell}(\ell-1)!\prod_{i\in I}(q_i\kappa_i^2)},
       \qquad v=\lim_{L\to\infty} v_L .                             \tag{9}
\end{split}
\]
Here \(d\lambda\) is Lebesgue measure on \(\mathbb R^\ell\), and \(dw\) on the product of the leading tangent spaces (a zero-dimensional space has mass one). To obtain the formula, integrate the covariance of (6) at \(b,c\); integrability follows already because the total nonnegative weighted counts are bounded by the polynomial tuple count. Rotational symmetry integrates the first anchors to \(\prod\omega_i\). The second angular measures are \(\prod b_i^{r_i}\) times the rescaled tangent measures with bounded Jacobian tending to one. The normalization \(s_i(b_i)\sim\kappa_i b_i^{r_i}\) and its version at \(c_i=b_i e^{\lambda_i}\) leave \(\prod c_i^{-r_i}=n^\alpha (z')^{-\alpha}\) and \(\prod\kappa_i^{-2}\). For \(d_i=1\) only the identical sign contributes, with no angular Jacobian. Put \(v_i=-\log b_i\). At fixed \(z,\lambda\), the \(v_i\) are bounded below by \(-\log b_*+\max(0,\lambda_i)\) and satisfy \(\sum q_i v_i=\log n-\log z\). With \(\prod db_i/b_i=\prod dv_i\) in positive integration, the simplex slice factor per \(dz/z\) is
\[
 \frac{(\log n-\log z-\sum q_i[-\log b_*+\max(0,\lambda_i)])_+^{\ell-1}}
                 {(\ell-1)!\prod q_i}.
\]
For \(\ell=1\) the zeroth power means the indicator of the nonnegative slice length. Dividing by \((\log n)^{\ell-1}\) gives the coefficient in (9), and on all but a vanishing fraction of each slice all the \(v_i\to\infty\): for \(\ell\ge2\) cut off any \(v_i\) below a fixed large bound and lose a log power. This proves pointwise averaged convergence using the local tests above.

For dominated convergence in \((z,\lambda,w)\), (4) applies also to the continuous windows, now using just a bounded point-count moment for their add-one derivatives since \(z,z'\) stay in the compact range. The covariance is bounded by
\[
 C_L\exp\!\left[-\sum_I q_i(-\lambda_i)_+\right]\,
       {\bf1}\{|w_i|\le C\max(1,e^{\lambda_i/2})\text{ for all }i\}.
\]
The mass factor is from the product of the smaller leading patches; the indicator is necessary for overlap. Geodesic exponential charts on each sphere have Jacobians bounded by one; the possible antipodal point in such a parametrization is null. At fixed \(L\) integrate the \(w\)'s, getting \(C_L e^{-A+\alpha B}\) where \(A=\sum q_i(-\lambda_i)_+\), \(B=\sum q_i(\lambda_i)_+\) and \(|A-B|=|\log(z'/z)|\le2\log L\). This is integrable in \(\lambda\) because \(\alpha<1\). The normalized slice factor is bounded uniformly in \(\lambda\) and large \(n\), and the finite spherical areas at \(b_i,c_i<b_*\) are uniformly comparable to the indicated powers. This justifies (9) and the finiteness of every displayed compact-cutoff integral. Reverse triangle inequality for centered \(L^2\) norms and (7) show that the square roots of \(v_L\) are Cauchy, and transfer the variance limit to \(H_n\). No absolute-integrability claim is made for an uncut covariance field.

## 3. Positivity by independent pockets at different scales

We construct order \(S_n\) useful pockets. Choose leading scale vectors \(b_i\) with \(\sum_{i\in I}q_i\log(1/b_i)=\log n\), all \(\log(1/b_i)\) between positive constant multiples of \(\log n\). In \(\ell-1\) of these coordinates use a fixed, sufficiently large log mesh and determine the last by the displayed equation. A fixed small relative neighborhood of the balanced interior vector has \(\Theta((\log n)^{\ell-1})\) mesh choices, including the convention of one choice if \(\ell=1\). For distinct vectors, the coordinate log differences have both a positive and a negative entry of arbitrarily large fixed magnitude, on choosing the mesh large: a mesh difference supplies one such entry, and the zero weighted sum forces one of opposite sign of comparable size. Within each vector, use product nets of leading anchors separated at sufficiently large multiples of \(\sqrt{b_i}\). The number of product anchors is comparable to \(\prod b_i^{-r_i}=n^\alpha\); for \(d_i=1\) one may use one fixed sign. At a common scale the enlarged product chart windows are disjoint, since distinct anchors differ sufficiently in some block.

In each scaled product chart from §2 use scalar height \(h=\sum_{i\in I}H_i/\sqrt\ell\) and project to its \(d-1\) transverse coordinates (all tangents, the projection of the \(H\)-vector perpendicular to its diagonal, and the unchanged marks). Choose \(d\) shell blobs around a robust projected simplex, centered at a point with all leading \(H_i\) equal positive constants, all tangents zero and marks interior. Put a small pocket slightly lower in \(h\) with projection strictly inside that simplex. The height difference \(\delta_0>0\) is chosen much smaller than the transverse simplex margin, and the blob radii much smaller than \(\delta_0\). In particular all these points lie uniformly inside the parabolic domain and in the original chart for large \(n\). Their **radial deficits** in each leading block are in \([c b_i,C b_i]\), not just their distances to its supporting plane: this follows from the uniform positive margin in \(2H_i-|s_i|^2\).

Require exactly one point in each shell blob and no other points in the clearance window outside the pocket. The clearance window is a fixed product \(\prod_{i\in I}\{D_i(u_i,x_i)\le C_0 b_i\}\) with all marks. Choose \(C_0\) as follows. If \(y\) is a pocket point, any old facet visible strictly from \(y\) has negative height coefficient in its outward normal: average the shell inequalities using positive weights giving zero transverse difference, and note the shell heights are all above that of \(y\). Write the plane as a lower height bound. At the pocket projection its value lies between the pocket height and the largest shell height; comparisons with the shell projections in every transverse direction bound the slope by \(O(\delta_0)\), uniformly. Therefore in the inequality for its outer cap each leading \(H_i\) coefficient is at least \(1/(2\sqrt\ell)\). The transverse tangential slopes and mark terms are bounded and \(H_i\ge |s_i|^2/2\), so absorbing the tangential linear terms into half of the positive \(\sum H_i\) shows that the entire cap **and section** have all \(H_i\le C_0\). The shell plane itself has the same bounds and cuts an empty cap with the pocket empty. Hence the only visible old facet is the shell simplex (the only \(d\) old vertices in its clearance window). In a full-dimensional simplicial hull, insertion of \(y\) then deletes exactly this facet and adds exactly the \(d\) cones to its ridges, leaving all other exterior facets unchanged. Thus the full facet count increases by exactly \(d-1\).

The clearance windows of different scales need not be disjoint. However every pocket is exterior to every other clearance window: between scales use the large ratio \(b_i'/b_i\) in an appropriate leading block, its pocket's radial deficit \(\ge c b_i'\), and the requirement that a clearance point have radial deficit \(\le C_0 b_i\). The opposite ratio gives the reverse exclusion. In common scales it follows from the angular separation. In particular the pockets are disjoint, and the shell and clearance conditions for each window are measurable from the process outside **all pockets**. Each such event has probability bounded below uniformly by (8) and the bound on outer window mass, since \(z=1\) at all chosen scales. One can require an independent exterior region bounded away from the boundary to supply a full-dimensional hull, an event of probability tending to one. Now condition on the entire exterior of the pockets, and for each pocket on whether it has at most one point. Reveal unsuccessful pockets fully. In successful ones the presences remain independent Bernoulli with parameter bounded away from zero and one. For every choice of the other pocket variables the geometric effect of each success is exactly \(d-1\); the clearance argument is unaffected by those exterior points. Thus conditional variance is bounded below by a constant times the number of successes. Taking expectations gives \(\operatorname{Var}H_n\ge c S_n\), proving \(v>0\). In particular the argument works also at \(\alpha=0\), where the logarithmic factor comes from scale packing alone, not from angular packing.

## 4. Normal rates without an all-scale dependency graph

In the Poisson model first retain labels with \(T^{-1}\le z_b\le T\). By (5) and its tail sum the centered omission has variance \(O(S_n T^{-\delta})\) both for \(T=n^\tau\) when \(\alpha>0\) and for \(T=(\log n)^\tau\) when \(\alpha=0\), with \(\tau>0\) small. Clip each remaining label score to zero when its outer patch count exceeds a sufficiently large multiple of \(T\). Each point-count mean is \(O(T)\), so the probability is \(O(e^{-cT})\), and its \(L^2\) score cost is \(O((1+T)^d e^{-c'T})\) by the local fourth moment bound and Cauchy–Schwarz. The number of possible labels is polynomial in \(n\), and at \(\alpha=0\) only polynomial in \(\log n\) (all nets have bounded size). Thus clipping costs negligibly in \(L^2\) on the appropriate scale, also in fixed-count sampling. Each clipped label score is bounded by \(CT^d\).

The active set \(V\) of all points in these patches is contained in the deterministic region \(P_x=\prod_i(1-|x_i|)^{q_i}\le CT/n\). In either model its intensity bound is
\[
                   n\mu(V)\le C n^\alpha T^{1-\alpha}
                                     (1+\log n)^{\ell-1}.           \tag{10}
\]
For verification, the independent radial deficits have densities bounded by \(C \eta_i^{a_i-1}\) on \((0,1)\). After \(s_i=-q_i\log\eta_i\) the product density is bounded by \(C e^{-\sum_i(1-\alpha_i)s_i}\). On \(\sum s_i\ge\log(n/(CT))\), factor off \(e^{-(1-\alpha)\sum s_i}\), integrate the remaining exponential in the nonleading coordinates, and integrate the leading simplex slice of order \((1+\sum s_i)^{\ell-1}\). This proves (10).

If \(\alpha>0\), a point meets \(O((1+\log n)^k)\) active patches, because there are that many dyadic depth vectors with \(z_b\ge n^{-\tau}\), and per depth vector at most a bounded number of directions meet a point by net packing. If \(\alpha=0\), use one additional negligible modification: ignore points with \(nP_x<(\log n)^{-V_0}\), with \(V_0\) a sufficiently large fixed constant. By the same calculation as (10) the probability of any ignored sample point is \(O((\log n)^{\ell-1-V_0})\), while the clipped total score is deterministically \(O((1+\log n)^k T^d)\). Thus this modification costs an arbitrarily high negative power of \(\log n\) in \(L^2\) by increasing \(V_0\). For a nonignored point, membership in \(U_b\) implies \(j_i\le\log_2(1/(1-|x_i|))+O(1)\) for every \(i\); the sum of these ceilings with weights \(q_i\) is at most \(\log_2 n+V_0\log_2\log n+O(1)\). The lower scale bound from \(z_b\le T\) leaves only \(O(\log\log n)\) weighted slack from all ceilings, so this point meets \(O((1+\log\log n)^k)\) active patches. For the modified functional the derivatives at an ignored point are zero by definition.

Let \(G_n\) be the clipped (and, if needed, modified) sum, and \(\sigma^2=\operatorname{Var}G_n\sim v S_n\). If \(\mathcal N(x)\) is the union of active windows containing \(x\), then \(D_xG_n\) vanishes outside the active point set and \(D^2_{x,y}G_n\) vanishes unless \(y\in\mathcal N(x)\), since a window function missing either point cannot have a mixed difference. Both differences are bounded by \(B_n=CT^d\) times the indicated maximum number of patches at a point (increase the constant for second differences). Set \(M_n=n\mu(V)\) and \(h_n=\sup_x n\mu(\mathcal N(x))\), with the supremum taken over active nonignored \(x\). Bounding each patch measure by \(CT/n\) shows \(h_n\le CT\) times the same maximum number. The three terms of the [Last–Peccati–Schulte Wasserstein second-order Poincaré theorem, Theorem 1.1](https://arxiv.org/abs/1401.7568) at the normalized \(G_n\) are at most
\[
             C \sigma^{-2} B_n^2 h_n\sqrt{M_n}
                      + C \sigma^{-3} B_n^3 M_n .
\]
In its first two terms both differentiated pairs must share the third point's neighborhood; the integration support has intensity at most \(M_n h_n^2\), and the third term is the integral of the cubed first difference. All needed moments are finite by clipping. If \(\alpha>0\), the two terms are \(n^{-\alpha/2+O(\tau)}\) times powers of \(\log n\); if \(\alpha=0\), they are \((\log n)^{-(\ell-1)/2+O(\tau)}\) times powers of \(\log\log n\). Here \(\ell=d\ge2\) when \(\alpha=0\). Choose \(\tau\) sufficiently small. A Lipschitz ramp against the bounded normal density converts a Wasserstein error \(e\) to Kolmogorov error \(O(\sqrt e)\). Restore the centered discarded scores with Chebyshev and the bounded normal density, using a displacement equal to the cube root of the squared normalized \(L^2\) error. Reverse triangle inequality restores the true standard deviation at the same power precision. This proves the Poisson rates.

## 5. Fixed-count transfer at the same intensity parameter

Couple both samples by the first \(n\) and first \(N\) members of an iid sequence, with \(N\) an independent Poisson of mean \(n\). Here use \(T=n^\tau\) with small fixed \(\tau>0\) in **both** models, regardless of \(\alpha\). For the discarded labels use the single-scale Minkowski bounds after (5), which yield polynomially small centered \(L^2\) errors relative to \(\sqrt{S_n}\) because the cutoff is a power of \(n\). Use the same point-count clipping, with negligible errors. No very-deep-point removal is needed in this comparison. An unmatched point can affect at most \(C(1+\log n)^k\) retained scores by at most \(C T^d\) each. It must lie in \(V\), of probability \(p\le C(T/n)^{1-\alpha}(1+\log n)^{\ell-1}\). Conditional on \(N\), the \(|N-n|\) unmatched observations are iid, giving expected squared unmatched active count \(O(\sqrt n\,p+np^2)\). The raw squared difference of the retained clipped counts, divided by \(S_n\), is therefore bounded by powers of \((1+\log n)\) times
\[
       T^{2d}\big(n^{-1/2}T^{1-\alpha}
                         +n^{-(1-\alpha)}T^{2(1-\alpha)}\big).
\]
Choose \(\tau\) sufficiently small. Reinstating the two centered tails gives a polynomially small \(L^2\) difference between the two full centered counts on the scale \(\sqrt{S_n}\). Thus the variance equivalent is the same, and the normal rates transfer by the same smoothing argument. In the entirely flat case a polynomially small coupling error in \(n\) is more than sufficient to transfer the Poisson logarithmic rate.
