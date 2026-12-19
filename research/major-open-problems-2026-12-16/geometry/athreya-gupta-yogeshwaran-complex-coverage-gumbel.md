# An exact Gumbel law for optimally weighted random complex-polyhedron coverage

This is a distributional companion to the sharp threshold resolving [Athreya–Gupta–Yogeshwaran, *Advances in Mathematics* 428 (2023), Conjecture 1.1](https://arxiv.org/pdf/2203.12444#page=8) and the two-sided \((2d-2)\log\log n\) window bound. The original paper identifies the boundary coverage event and its leading cap mass. [Janson, *Random coverings in several dimensions* (1986)](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6382-11511_2006_Article_BF02399201.pdf) is classical Gumbel coverage prior for ordinary homothetic sets and Riemannian cases; these complex tangent cuts have two different shrinking rates and a moving shear. The Gumbel prefactor below has both a Palm-cell representation and an explicit deterministic surface integral; no closed elementary value is asserted. There is no claim here for nonmatched coefficients or for merely \(C^2\) boundaries without a quantitative modulus of continuity.

Let \(D\subset\mathbb C^d\), \(d\ge2\), be bounded strongly \(\mathbb C\)-convex in the sense of AGY, with \(C^{2,\alpha}\) boundary for some \(\alpha>0\). Let \(M=\partial D\), \(\sigma\) be its Euclidean surface area, \(f>0\) a Hölder continuous probability density on \(M\), and
\[
 c(z)=\frac{h_d\kappa_{2d-2}}{(16\nu_D(z))^{1/2}},\qquad
 g(z)=[c(z)f(z)]^{-1/d},
\]
with precisely the AGY constants. Thus \(g\) is positive and Hölder. Define
\[
 H_n=n\left(\max_{z\in M}\min_{w\in\mathcal S_n}\frac{|L(z,w)|}{g(w)}\right)^d ,
\]
where \(L(z,w)=\ell_w(w-z)\) uses the source's normalized complex derivative and \(\mathcal S_n\) consists either of the intensity-\(n f\,d\sigma\) Poisson sources or of \(n\) independent samples. Put \(H_n=+\infty\) if there is no source. Equivalently \(H_n\) is the smallest depth parameter \(T\) for which the polyhedron at depths \((T/n)^{1/d}g\) is contained in \(D\), by their exact closed-cap coverage equivalence.

**Theorem.** In both sampling models, for every real \(x\),
\[
 \mathbb P\{H_n\le \log n+(2d-2)\log\log n+x\}
                \longrightarrow \exp(-\mathcal K(D,f)e^{-x}),
 \qquad 0<\mathcal K(D,f)<\infty.                                      \tag{1}
\]
Here is an exact specification of the constant. At each \(z\), translate and take unitary coordinates with inner normal \(i e_d\); write the boundary as the graph \(x_d+iF_z(\xi,x_d)\). Let \(Q_z\) be the horizontal quadratic Taylor part of \(F_z\), as a real form on \(\mathbb R^{2d-2}\), and put \(B_z(v,w)=\operatorname{Im}(2\sum_{j<d}(\partial_{\xi_j}Q_z)(v)w_j)\), for \(v,w\) in the horizontal complex coordinates. On \(\mathbb R^{2d-2}\times\mathbb R\) set
\[
 K_z=\{(v,y):Q_z(v)^2+(y+B_z(v,v))^2\le g(z)^2\}.
\]
It has smooth boundary and outer Euclidean normal \(n_z(p)\). For \(h=(w,t)\in\mathbb R^{2d-2}\times\mathbb R\) let
\[
 V_h(v,y)=(w,t-B_z(w,v)),\qquad
 \xi_h(p)=n_z(p)\cdot V_h(p).
\]
Let \(\Pi_z\) be a Poisson process on \(\partial K_z\times[0,\infty)\) of intensity \(f(z)\,d\mathcal H^{2d-2}(p)\,dr\), and define the random convex cell
\[
 \mathcal V_z=\{h:\ \xi_h(p)\le r\ \text{for all }(p,r)\in\Pi_z\}.
\]
Then the constant in (1) is
\[
                         \mathcal K(D,f)=\int_M
                     \mathbb E[|\mathcal V_z|^{-1}]\,d\sigma(z).            \tag{2}
\]
Here \(|\cdot|\) is ordinary \((2d-1)\)-dimensional volume in the target-offset coordinates. Choice of horizontal unitary frame does not change this functional. In §4 we give its deterministic form
\[
 \mathcal K(D,f)=\frac1{m!}\int_M f(z)^m
       \int_{(\partial K_z)^m}
       |\det(a_z(p_1),\ldots,a_z(p_m))|\,
       \gamma\!\left(\operatorname{cone}(a_z(p_1),\ldots,a_z(p_m))\right)
           \prod_{i=1}^m d\mathcal H^{m-1}(p_i)\,d\sigma(z),
\]
where \(m=2d-1\), \(a_z(p)\cdot h=\xi_h(p)\), and \(\gamma\) is solid angle (normalized area on the unit sphere). In particular centering \(H_n\) additionally by \(\log\mathcal K(D,f)\) gives the standard Gumbel distribution.

## 1. Uniform small-scale estimates and the conditional local cell

Put \(m=2d-1\), \(T=\log n+(m-1)\log\log n+x\), \(s=(T/n)^{1/d}\), and \(a_n=s^d/T^m\). A unit target offset in the refined scaling has horizontal size \(\sqrt s/T\), real-normal-tangential size \(s/T\), and surface-volume multiplier \(a_n\). In the anchor graph write \(\Phi_{z,s}(u,t)=(\sqrt{s}\,u,st+iF_z(\sqrt{s}\,u,st))\). The reverse source region is \(R_z(s)=\{w:|L(z,w)|\le s g(w)\}\). We record the uniform estimates to make the proof independent of the window bounds.

Uniformly for target and source parameters in bounded boxes, the complex kernel divided by \(s\) is
\[
 Q_z(v-u)+i\{y-t+B_z(v,v-u)\}+O(s^\eta),                               \tag{3}
\]
for some \(\eta>0\). Indeed the doubled complex derivative of \(F_z-y_d\), evaluated at the source, paired with source minus target has real leading part
\(\nabla Q_z(v)\cdot(v-u)-Q_z(v)+Q_z(u)=Q_z(v-u)\); the imaginary part is as in (3). The doubled derivative norm is \(1+O(s)\), the scaled density is \(s^d[f(z)+O(s^\eta)]\), and the depth multiplier is \(g(z)+O(s^\eta)\) by Hölder regularity. These are uniform by the \(C^{2,\alpha}\) graph Taylor remainder and compactness. The strong \(\mathbb C\)-convexity estimate \(|w-z|^2\le C|L(z,w)|\) first puts covering sources at Euclidean distance \(O(\sqrt s)\); then the formula for the imaginary part shows their real last coordinate differs from that of the target by \(O(s)\). Thus every actual reverse source region considered in (3) lies in a fixed larger scaled box.

For target parameter \(h=(u,t)\), the model source set is \(T_h K_z\), where
\(T_h(v,y)=(v+u,y+t-B_z(u,v))\), of determinant one. This follows by shifting \(v\) by \(u\) in (3). At target zero the shear \(y\mapsto y+B_z(v,v)\) identifies \(K_z\) with the smooth set \(Q_z(v)^2+y^2\le g(z)^2\). It has Lebesgue volume \(c(z)g(z)^d\), since \(\det_{\mathbb R}Q_z=16\nu_D(z)\) and the vertical integral is \(h_d\). For all bounded target parameters the actual and model sets differ, in mass after dividing by \(s^d\), by \(O(s^\eta)\) in symmetric difference: (3) squeezes them between model levels \(g(z)\pm O(s^\eta)\), whose volumes scale as the \(d\)-th power of level. In particular, if \(\mu=f\,d\sigma\),
\[
 n\mu(R_z(s))=T+o(1) \quad\text{uniformly in }z .                       \tag{4}
\]
The same estimate holds for every model target within a fixed scaled box. In that box the centroids of the unit-mass model sets with respect to \(f(z)\,dv\,dy\) are the target parameters plus one anchor-dependent offset: the horizontal centroid of \(K_z\) is zero, so the shear \(-B_z(u,v)\) contributes zero to its centroid. The volume-one union therefore has excess at least a constant times the target displacement: for equal-mass sets in a common bounded box, their first-moment difference is bounded by the box radius times their symmetric-difference mass. In particular if \(z'\) has anchor \(z\) parameter \((u,t)\) in a bounded box, and \(\Delta=|u|+|t|\),
\[
 n\mu(R_z(s)\cup R_{z'}(s))\ge T+c_1 T\Delta-o(1).                    \tag{5}
\]
Uniform constants can depend on the bound for the box.

We now condition on the anchor \(z\) being uncovered and use target parameters \(h_i/T\) for finitely many offsets \(h_i\) in the refined scale. The surface strips newly covered by reverse caps, outside the anchored cap, have total Poisson mean tending to
\[
 f(z)\int_{\partial K_z}\max(0,\xi_{h_1}(p),\ldots,\xi_{h_\ell}(p))\,
                    d\mathcal H^{m-1}(p).                               \tag{6}
\]
Indeed the error in using the model is \(O(Ts^\eta)=o(1)\). For the smooth model the outside union
\((\bigcup_i T_{h_i/T}K_z)\setminus K_z\) has first-order volume obtained in normal coordinates \(p+(r/T)n_z(p)\) outside its boundary. The inverse affine transformation displaces this by \(-V_{h_i}(p)/T+O(T^{-2})\); its signed distance has sign asymptotically that of \(r-\xi_{h_i}(p)\), except at equality. All new points have bounded \(r\), and the tubular volume Jacobian tends to 1 after the factor \(1/T\). Integration proves (6). The local conditional joint-uncovered probability is the exponential of minus (6), by the Poisson law outside the conditioned empty region. This is exactly the joint-inclusion probability for offsets \(h_i\) in \(\mathcal V_z\).

The cell contains a neighborhood of zero almost surely: \(\inf\{r:(p,r)\in\Pi_z\}>0\) almost surely and \(\sup_{p}|\xi_h(p)|\le C_z|h|\). From (5) or its model centroid proof applied to \(h/T\), the one-offset exponent in (6) is at least \(c|h|\). Thus \(\mathbb P(h\in\mathcal V_z)\le e^{-c|h|}\), and integration shows \(0<|\mathcal V_z|<\infty\) almost surely. Finiteness of its **inverse** mean is not presumed.

## 2. Auxiliary marked holes and Poisson representatives

Take an independent target Poisson process of intensity \(\rho\,a_n^{-1}d\sigma\), for \(\rho>0\) fixed, with independent uniform priorities in \([0,1]\). A mark is empty if its target is uncovered by the source process. Use a symmetric refined neighbor relation as follows. In the anchor chart at \(z\), let
\(\Delta_z(z')=|\xi_z(z')|/\sqrt{s}+|x_{d,z}(z')|/s\), taking it to be \(+\infty\) if \(z'\) is outside the chosen local graph neighborhood. Define \(B_n(z,R)=\{z':\max(\Delta_z(z'),\Delta_{z'}(z))\le R/T\}\). For each fixed \(R\), this neighborhood in refined coordinates converges almost everywhere to \(B_R=\{(w,t):|w|+|t|\le R\}\) and its scaled surface-volume factor tends to \(1\). In fact the horizontal projection and real last direction are intrinsic to the complex tangent and the inner normal, so switching the anchor changes their projection sizes by \(O(|z-z'|^2)\); this is \(O(s/T^2)\) for bounded refined offsets. Thus the symmetry does not alter the limiting neighborhood. A representative is an empty mark with no smaller-priority empty mark in \(B_n(z,R)\). Almost surely there is an empty mark if and only if there is a representative: take the global smallest priority among the finitely many empty marks.

Conditional on \(z\) being uncovered, \(a_n^{-1}\sigma(U_n\cap B_n(z,R))\), where \(U_n\) is the uncovered set, converges in law to \(|\mathcal V_z\cap B_R|\). To see this, integrate the conditional joint-uncovered probabilities over finitely many refined offsets to obtain each integer moment. Their limits are the moments of \(|\mathcal V_z\cap B_R|\) by (6) and bounded convergence. The volumes are uniformly bounded for fixed \(R\), so this proves convergence of the moments and the laws. For an inserted mark at \(z\) of priority \(u\), conditional on the source holes the probability of no earlier mark in that region equals
\(\exp[-\rho u\,a_n^{-1}\sigma(U_n\cap B_n(z,R))]\). Mecke's first formula, (4) and the local moment limit show that the total representative count \(N_{\rho,R,n}\) satisfies
\[
 \mathbb E N_{\rho,R,n}\ \longrightarrow\
 e^{-x}\int_M\mathbb E\left[\frac{1-e^{-\rho |\mathcal V_z\cap B_R|}}
                                 {|\mathcal V_z\cap B_R|}\right]d\sigma(z)
       =:e^{-x}\mathcal K_{\rho,R},                                     \tag{7}
\]
where we used \(a_n^{-1}e^{-T}=nT^{m-1}e^{-T}\to e^{-x}\). The integrand at zero is interpreted continuously, with value \(\rho\). Dominated convergence on \(M\) is justified by this bound and (4).

Next we estimate the probability of no representatives. The symmetric quasimetric
\(d_0(w,z)=\max(|L(w,z)|^{1/2},|L(z,w)|^{1/2})\)
has ball areas comparable to the \(2d\)-th power of radius; this follows from the model cap volume and the strong convexity inequality. Its quasi-triangle inequality follows by subtracting the complex-normal fields, which are Lipschitz, and absorbing the resulting product of Euclidean distances with the same inequality. Take a maximal \(d_0\)-separated anchor set at scale \(\sqrt s\) and partition \(M\) into cells assigned measurably to its covering balls. Each cell has area \(O(s^d)\). For fixed \(R\) and large \(n\), each cell's representative count is determined by the source and marked processes in its anchor ball enlarged by a fixed factor: source areas are at \(O(\sqrt{s})\) in \(d_0\), and checking neighboring marks involves a smaller distance. By packing the disjoint smaller quasimetric balls, each enlargement intersects only a bounded number of others. Take the associated dependency graph of indicators \(I_j\) of a nonzero representative count in each cell. Each \(\mathbb E I_j\le C\rho\,s^da_n^{-1}e^{-T}\to0\), and their sum is bounded by (7).

Two representatives cannot be in each other's symmetric refined neighborhood. For neighboring cells (or the same cell), their candidate points \(z,z'\) satisfy \(d_0(z,z')\le C\sqrt{s}\) and hence have bounded parameters in the scaled anchor box. In every such box \(\Delta_{z'}(z)\le C'\Delta_z(z')\): the change in either orthogonal projection is \(O(|z-z'|^2)\), and \(|z-z'|\le C\sqrt s\,\Delta_z(z')\) there. Thus for two possible representatives one has \(T\Delta_z(z')\ge R/C'\). By (5) their joint source-void probability is at most \(C e^{-T}e^{-c T\Delta_z(z')}\). By Mecke's two-point formula and a radial integral in the chart, the expected ordered number of nearby pairs of representatives is bounded by
\[
 C \rho^2 a_n^{-2} e^{-T}\,s^dT^{-m}
        \int_{R/C'}^\infty e^{-cr}r^{m-1}\,dr
     = O\big(\rho^2 e^{-x}\Psi(R)\big),\qquad \Psi(R)\longrightarrow0.     \tag{8}
\]
Here “nearby” includes the same cell and its bounded-dependency neighbors; enlarging the \(d_0\)-radius constant only changes the constants. The bound also applies when two source regions are disjoint, since (5) is a union lower bound for all targets in the scaled box. This estimate sums over actual marks, not over a target grid.

By the [dependency-graph Poisson bound](https://doi.org/10.1214/aop/1176991491), the error in comparing \(\mathbb P(\sum I_j=0)\) with \(\exp(-\sum\mathbb E I_j)\) is at most a constant times the sum over dependency neighbors of the products of means and of joint expectations for distinct indicators. The product sum tends to zero by the maximum-mean and degree bounds; the joint sum is bounded by (8). The difference between \(\sum\mathbb E I_j\) and \(\mathbb E N_{\rho,R,n}\) is bounded by the same-cell pair count, also in (8). Therefore (7)–(8), followed by \(R\to\infty\) at fixed \(\rho\), give
\[
 \mathbb P(\text{no empty mark})\ \longrightarrow\
       \exp(-e^{-x}\mathcal K_\rho),\qquad
 \mathcal K_\rho=\int_M
       \mathbb E\!\left[\frac{1-e^{-\rho|\mathcal V_z|}}{|\mathcal V_z|}\right]
                      d\sigma(z).                                      \tag{9}
\]
The event on the left does not depend on \(R\); the integrals in (7) converge by the bound \(\rho\).

## 3. From marked to true coverage, and to fixed count

A deterministic sufficient net bound gives \(\liminf\mathbb P(\text{true coverage})\ge \exp(-C e^{-x})\), where \(C\) is independent of fixed \(x\). For clarity, cover \(M\) by \(O(s^{-d})\) quasimetric balls at radius \(\sqrt{s}\), each inside a fixed scaled graph box. Mesh each box at spacing \(1/T\) in its \(m\) coordinates. Neighboring coordinates change the kernel by \(O(s/T)\) for any source in the candidate region: projecting the target displacement onto the anchor complex normal costs \(O(s/T)\), and changing this normal to the covering source's costs \(O(\sqrt{s}\sqrt{s}/T)\). So it suffices to hit all net source regions tightened by \(Cs/T\). Each has mean \(T+O(1)\) by the model shell bound, and there are \(O(s^{-d}T^m)\) of them. Their Poisson hit events are positively associated (split into membership cells and use association of independent counts), giving the asserted lower bound. Now the probability in (9) is at least the true coverage probability, so \(\mathcal K_\rho\le C\) for all \(\rho\). Monotone convergence yields \(0<\lim_{\rho\to\infty}\mathcal K_\rho=\mathcal K(D,f)<\infty\), proving in particular the inverse-moment finiteness needed in (2).

To remove the marks, fix \(\varepsilon>0\) and let \(s^+=((T+\varepsilon)/n)^{1/d}\). An uncovered point \(z\) at scale \(s^+\) implies that all targets in its refined neighborhood of radius \(c\varepsilon/T\) in the **macro scaled coordinates** are uncovered at scale \(s\), for a small uniform \(c>0\). In fact a source \(w\) covering a point \(y\) in that neighborhood at \(s\) must lie at Euclidean distance \(O(\sqrt{s})\) from \(z\). The same complex-normal projection argument as for the sufficient net gives \(|L(z,w)-L(y,w)|\le Cc\varepsilon s/T\), which is smaller than \((s^+-s)\inf g\) when \(c\) is sufficiently small. Thus such a source would cover \(z\) at \(s^+\), a contradiction. This refined target neighborhood has area at least \(c_\varepsilon a_n\) with \(c_\varepsilon>0\) independent of \(n,z\). The uncovered set at \(s^+\) is open, so a point can be selected measurably if nonempty by taking the first point in a fixed countable dense set that is uncovered. Conditional on the sources, the probability of no mark in its smaller-depth uncovered neighborhood is at most \(e^{-\rho c_\varepsilon}\).

Writing \(F_n(x)\) for true coverage and \(M_{n,\rho}(x)\) for no empty mark at centered parameter \(x\), these facts give
\[
 F_n(x)\le M_{n,\rho}(x),\qquad
 F_n(x+\varepsilon)\ge M_{n,\rho}(x)-e^{-\rho c_\varepsilon}.
\]
Use (9), take \(\rho\to\infty\), then \(\varepsilon\downarrow0\) to deduce (1) in the Poisson model. Finally keep the depths fixed and sandwich the binomial experiment by Poisson counts of means \(n-n^{3/4}\) and \(n+n^{3/4}\). Their count tails past \(n\) in the wrong direction are \(e^{-\Omega(\sqrt n)}\), while each new centered parameter differs from \(x\) by \(o(1)\), since the relative intensity change is \(O(n^{-1/4})\). Monotonicity and continuity of the Poisson limit give the same result for \(n\) independent samples.

## 4. Deterministic evaluation of the inverse-cell mean

Fix \(z\), suppress it from notation, and keep \(m=2d-1\). Each boundary mark \((p,r)\) puts the halfspace \(a(p)\cdot h\le r\) on the cell. The normal-flux vectors are balanced under \(\nu(dp)=f(z)d\mathcal H^{m-1}(p)\):
\[
 \int a(p)\,d\nu(p)=0.
\]
Indeed pairing the integral with any \(h\) gives the boundary flux of the affine velocity \(V_h\), whose divergence is zero, so the divergence theorem applies. As a result \(\Psi(y):=\int (a(p)\cdot y)_+\,d\nu(p)\) is even.

We use the following exact translation identity for this generally **not** even directional measure. Conditional on \(y\in\mathcal V\), the background process is Poisson on offsets \(r\ge\max(0,a(p)\cdot y)\). To express \(\mathcal V-y\), shift each offset to \(r'=r-a(p)\cdot y\). Its conditional law is the original cell conditional on \(-y\in\mathcal V\), because the shifted restrictions are \(r'\ge\max(0,-a(p)\cdot y)\). The probabilities of the two conditioning events are \(e^{-\Psi(y)}\) and \(e^{-\Psi(-y)}\), hence equal. For any nonnegative measurable cell functional \(F\) this proves
\[
 \mathbb E[\mathbf1_{\{y\in\mathcal V\}}F(\mathcal V-y)]
       =\mathbb E[\mathbf1_{\{-y\in\mathcal V\}}F(\mathcal V)].          \tag{10}
\]

The cell is almost surely a bounded polytope with interior. We already know it is convex of positive finite volume and contains a ball; if unbounded, the convex hull of this ball with points arbitrarily far away would have arbitrarily large cone volume. Once it is bounded, only finitely many of the halfspaces can be active, as \(\sup_p |a(p)|<\infty\) and the number of bounded-offset marks is finite. At every vertex exactly \(m\) supporting planes occur almost surely: choose an independent \(m\)-tuple determining that vertex; given this tuple, any further independent continuous offset has probability zero of hitting the same point. Countability and Mecke justify the assertion for all candidate tuples. An independent uniform unit vector \(e\) almost surely has a unique minimizer on the cell, at one vertex. For a tuple of active outward normals \(a_i=a(p_i)\), that vertex minimizes \(e\cdot h\) precisely if \(-e\in\operatorname{cone}(a_1,\ldots,a_m)\), off the cone boundary.

Apply the \(m\)-fold Mecke formula to \(1/|\mathcal V|\) carried by that unique minimizing vertex, dividing by \(m!\) for unordered supporting planes. For fixed independent \(a_1,\ldots,a_m\), denote by \(A\) the matrix with these rows, and by \(C=\{h:Ah\le0\}\) their homogeneous inward cone. Given the inserted offsets \(r_i\ge0\), the intersection point of their planes is \(y=A^{-1}r\), and the inserted halfspaces intersect in \(y+C\). It is feasible if \(y\in\mathcal V\), where \(\mathcal V\) in the expectation is the background cell. The change of variables \(r=Ay\) has Jacobian \(|\det A|\) and maps the positive-offset condition to \(-y\in C\). The offset integral after removing this Jacobian is
\[
 \int_{\{-y\in C\}}\!\mathbb E
    \frac{\mathbf1_{\{y\in\mathcal V\}}}{|(\mathcal V-y)\cap C|}\,dy
 =\int_{C}\!\mathbb E
    \frac{\mathbf1_{\{h\in\mathcal V\}}}{|\mathcal V\cap C|}\,dh
 =1.
\]
Here (10) gives the first equality and Tonelli the second. The background intersection \(\mathcal V\cap C\) has positive volume since \(C\) is full dimensional and \(\mathcal V\) contains a ball at zero. Terms outside the indicated event are taken as zero; the same reasoning shows positivity of the translated denominator on the event in the left integral, up to a null set. Dependent tuples cannot identify a vertex and have determinant zero. Finally integrate over \(p_1,\ldots,p_m\), and average \(e\), giving exactly the displayed deterministic formula for \(\mathbb E[|\mathcal V_z|^{-1}]\). This also proves pointwise finiteness directly; no symmetry of the directional measure beyond balance was used.
