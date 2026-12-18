# Moving-window and Ornstein–Uhlenbeck capacities on Wiener space are incomparable

**Theorem.** Let \(X_t(u)=B_{t+u}-B_t\) be the Brownian moving-window process, and \(Z_t(u)=e^{-t/2}\mathcal W(e^t,u)\) the stationary Wiener-space Ornstein–Uhlenbeck process, defined using a Brownian sheet \(\mathcal W\). On either \(C_0[0,1]\) or the full Wiener space \(C_0[0,\infty)\) with compact-open topology, let \(\operatorname{Cap}_{MW},\operatorname{Cap}_{OU}\) be the respective probabilities of hitting a set before an independent exponential time of rate one. There are compact sets \(A,D\) with
\[
 \operatorname{Cap}_{X}(A)=0<\operatorname{Cap}_{OU}(A),\qquad
 \operatorname{Cap}_{OU}(D)=0<\operatorname{Cap}_{X}(D).
 \tag{1}
\]
Thus neither polar-set inclusion holds. In particular no universal one-sided multiplicative capacity comparison is possible in either direction.

**Exact source and scope.** [Pitman–Tang, *Patterns in random walks and Brownian motion*, Séminaire de Probabilités XLVII (2015), §4, Open Problem 2(1), pp. 82–84](https://www.columbia.edu/~wt2319/Patterns.pdf#page=36) asks whether there is a relation between the two Wiener-space capacities. The printed question uses \(\mathrm{Cap}_X\) for the first capacity although the preceding definitions (48)–(49) call the compared pair \(\mathrm{Cap}_{OU},\mathrm{Cap}_{MW}\). The same question is [Tang's thesis Open Problem 6.0.8](https://escholarship.org/content/qt51j6244c/qt51j6244c_noSplash_0d298bb720a71e482d931510dcf532d2.pdf#page=70). The theorem resolves the comparison of the two polar ideals negatively, not all possible restricted comparisons or the computation of every moving-window capacity. Section 4 gives a separate obstruction to the **standard sector-bounded** form asked about in part (2), without ruling out generalized forms. Targeted searches found no exact predecessor for either polar-set separation. This is a proposed proof, not externally refereed.

For either process, a positive probability of hitting by a deterministic time \(T\) implies positive capacity, at least that probability times \(e^{-T}\); null hitting on every finite horizon implies zero capacity.

## 1. Smooth linear coordinates give an OU-hit, window-polar set

Take two \(C_c^\infty(0,1)\) real kernels \(f_1,f_2\) with disjoint supports and \(L^2(0,1)\) norms one, and put
\[
 F_i(w)=-\int_0^1 f_i'(u)w(u)\,du.
\]
This is a continuous path functional and equals the Wiener integral of \(f_i\) on a Wiener path. The vector \(Y_t=(F_1(Z_t),F_2(Z_t))\) is standard stationary planar OU: it is continuous Gaussian with covariance \(e^{-|t-s|/2}I_2\) across times. These facts follow by the Brownian sheet covariance, or the first-chaos Wiener isometry at each pair of external times.

In contrast, \(t\mapsto (F_1(X_t),F_2(X_t))\) is \(C^1\) and has bounded derivative on every compact interval for each continuous \(B\). Indeed \(F_i(X_t)=-\int B_v f_i'(v-t)\,dv\) after extending \(f_i\) by zero; the \(B_t\) term cancels. The shifted compact support permits differentiation in the smooth kernel. At each fixed \(t\), the vector is a standard nonsingular bivariate normal.

Let \(K\subset\mathbb R^2\) be the middle-thirds Cantor set on the first coordinate axis; put \(\delta=\log 2/\log 3\). Its plane \(\epsilon\)-neighborhood has area at most \(C\epsilon^{2-\delta}\) by the usual triadic covering, and its uniform Cantor probability \(\nu\) satisfies \(\nu(B(z,r))\le C r^\delta\). Fix a time horizon \(T\) and deterministic Lipschitz bound \(M\). A moving-window hit of \(K\) by \(T\), on the event that the coordinate path has Lipschitz constant at most \(M\), forces some time-grid value of mesh \(h\) to land within \(Mh\) of \(K\). Bounded Gaussian one-time density and a union bound give probability \(O_{M,T}(h^{1-\delta})\), tending to zero. Exhaust \(M,T\) by integers.

For OU the same \(K\) is hit with positive probability. Here is a direct proof not requiring a capacity comparison theorem. Let \(\gamma_\epsilon\) be the planar Gaussian kernel of standard deviation \(\epsilon\), and set
\[
 L_\epsilon=\int_0^1\int_K \gamma_\epsilon(Y_t-z)\,\nu(dz)\,dt .
\]
Its first moment stays bounded below by a positive constant. For \(h=|t-s|>0\), the joint convolved density at \((z,w)\) of \((Y_t,Y_s)\) is bounded by
\[
 C(h+\epsilon^2)^{-1}
       \exp[-c|z-w|^2/(h+\epsilon^2)] .
 \tag{2}
\]
Indeed the two coordinate copies are independent, and the sum/difference Gaussian variances are proportional to \(1+\epsilon^2+e^{-h/2}\) and \(1+\epsilon^2-e^{-h/2}\), respectively. The Frostman bound and integration in shells of radius \(\sqrt{h+\epsilon^2}\) give \(\int e^{-c|z-w|^2/(h+\epsilon^2)}\nu(dw)\le C(h+\epsilon^2)^{\delta/2}\). The resulting time integral in (2) is bounded uniformly because \(\delta>0\). Paley–Zygmund gives positive probability, uniformly as \(\epsilon\to0\), that \(L_\epsilon\) exceeds a fixed positive constant. If the continuous path stays at distance at least \(d>0\) from \(K\), then \(L_\epsilon\le C\epsilon^{-2}e^{-d^2/(2\epsilon^2)}\to0\). Sending \(d\downarrow0\) and using compactness proves positive hitting probability. Thus the closed cylinder \(\{(F_1,F_2)\in K\}\) has the first polar/positive direction of (1).

## 2. Singular linear coordinates reverse the polar direction

Choose \(0<\alpha<\beta<1/2\), two interior starts \(a_i\) with disjoint right neighborhoods, and translated, normalized nonnegative kernels
\[
 k_i(u)=c\,(u-a_i)^{-\alpha}\chi(u-a_i){\bf1}_{\{u>a_i\}},
\]
where \(\chi\) is smooth, equals one near zero and vanishes for arguments at least \(\eta>0\), and \(\|k_i\|_2=1\). For a \(\beta\)-Hölder path \(w\), define
\[
 G_i(w)=-\int_{a_i}^{a_i+\eta} \big(w(u)-w(a_i)\big) k_i'(u)\,du.
 \tag{3}
\]
This integral exists since \(\beta>\alpha\). On every closed \(\beta\)-Hölder ball it is continuous in uniform topology, as shown by truncating at \(u-a_i\ge d\) and bounding the discarded integral by \(C [w]_\beta d^{\beta-\alpha}\). On a Wiener path it equals the Wiener integral of \(k_i\): integrate by parts on the truncated domain, whose additional boundary term has size \(O([w]_\beta d^{\beta-\alpha})\), and use \(L^2\) convergence of the stochastic integrals.

The evaluations agree **simultaneously** with continuous versions of the Gaussian coordinate processes. On a compact external time interval Brownian moving windows have uniformly bounded spatial \(\beta\)-Hölder seminorm by the usual path Hölder estimate for \(B\) on the underlying compact chronological interval. For the OU sheet, the Gaussian moment bound for Brownian sheet increments on a compact parameter rectangle is \(C_p(|t-t'|+|u-u'|)^{p/2}\); the two-parameter Kolmogorov theorem with large \(p\) gives every joint Hölder exponent \(\beta<1/2\) on such rectangles (and hence the uniform spatial bound after the smooth time change and multiplication). Continuity of (3) on each Hölder ball now gives continuous coordinate paths, and equality with the deterministic-time Wiener integrals identifies them at countably many times and then everywhere. In particular under OU the vector \((G_1(Z_t),G_2(Z_t))\) is again stationary planar OU, by the same covariance calculation as in §1. It cannot hit the origin, since it is a deterministic space-time transformation of planar Brownian motion with an independent nonsingular Gaussian initial state, and planar points are polar.

For moving windows choose a fixed \(T>0\) so small that \([a_1,a_1+\eta+T]\) and \([a_2,a_2+\eta+T]\) are disjoint, and \(\chi=1\) on \([0,T]\). The two Gaussian coordinate processes on \([0,T]\) then use disjoint Brownian increments and are independent; individually they are stationary and of variance one. If \(h=|t-s|\in(0,T]\), the variance of their scalar increment is
\[
 \|k_i(\cdot-h)-k_i\|_{L^2(\mathbb R)}^2
   \ \ge\ c^2\int_0^h v^{-2\alpha}\,dv
   \ =\ c' h^{1-2\alpha}.
\]
This uses the left endpoint part of the unshifted support, where the shifted kernel is zero. Since both kernels are nonnegative, the correlation \(b(h)\) is nonnegative, and \(1-b(h)^2\ge1-b(h)\ge c h^{1-2\alpha}\). The four-dimensional joint density of the vector at times \(s,t\) is therefore bounded by \(C h^{-(1-2\alpha)}\), which is integrable in the pair of times.

Let \(Y_t=(G_1(X_t),G_2(X_t))\). For \(J_\epsilon=(\pi\epsilon^2)^{-1}\int_0^T{\bf1}_{\{|Y_t|\le\epsilon\}}dt\), one-time normality gives a first moment bounded away from zero and the joint density bound yields bounded second moment. By Paley–Zygmund the probability of visiting the \(\epsilon\)-ball is bounded below uniformly; by continuous paths over the compact interval this gives positive probability of hitting zero. Since the spatial \(\beta\)-Hölder seminorm of all the windows up to \(T\) is finite a.s., this gives a deterministic finite \(M\) for which
\[
 \{w:[w]_\beta\le M,\ G_1(w)=G_2(w)=0\}
\]
is hit by \(X\) with positive probability. It is closed and compact in \(C_0[0,1]\), and OU-polar, giving the other direction of (1).

## 3. Compact witnesses and the full Wiener space

The closed cylinder in §1 can also be intersected with a large deterministic spatial Hölder ball, losing arbitrarily little probability of OU hitting on its finite horizon, by the uniform Hölder estimate already proved. Thus both sets can be compact on the unit path space. Pulling them back by unit-interval restriction gives closed cylinders in \(C_0[0,\infty)\) with the same capacities. If compact witnesses are desired there, fix the relevant finite external time horizon \(T\) and the corresponding positive hitting probability \(p\). At each integer spatial horizon \(j\), the spatial Hölder seminorm uniformly over external time \([0,T]\) is finite almost surely under the process that hits that cylinder. Select deterministic bounds \(M_j\) making the probability any bound fails less than \(p/2\), by a summable union bound over \(j\). Intersect the cylinder with all the closed spatial \(\beta\)-Hölder conditions on \([0,j]\). These constraints form a compact set in compact-open topology by Arzelà–Ascoli and diagonal extraction, using start value zero. The intersection preserves the formerly zero capacity and still has positive hitting probability. This proves the compact formulation in both spaces.

## 4. Sector obstruction for the usual form on unit Wiener space

Let \(\mathcal P_t\) be the \(L^2\)(Wiener) semigroup of the unit moving-window process, and \(I_f(w)\) its Wiener first-chaos variable with kernel \(f\). Given the old window, the newly appended increments are independent and centered. Therefore
\[
 \mathcal P_t I_f=I_{S_t f},\qquad S_t f(u)={\bf1}_{\{u\ge t\}}f(u-t),\quad 0\le u\le1 .
\]
In particular the generator maps \(I_f\) to \(I_{-f'}\) when \(f\in C_c^\infty(0,1)\), by the difference quotient in \(L^2(0,1)\). If the semigroup came from a standard sector-bounded Dirichlet or semi-Dirichlet form \(\mathcal E\) on this \(L^2\) space, its value on these generator-domain elements would necessarily be
\(\mathcal E(I_f,I_g)=\int_0^1 f'(u)g(u)\,du\).
But \(\mathcal E_1(I_f,I_f)=\|f\|_2^2\) there. Fix a nonzero real \(\chi_0\in C_c^\infty(0,1)\) and take \(f_n=\chi_0\cos(nu)\), \(g_n=\chi_0\sin(nu)\); both \(L^2\) norms are bounded, while \(|\int f_n'g_n|\) grows linearly in \(n\). This contradicts the sector inequality. Thus the standard sector-form route fails already on first chaos; this does not exclude a generalized nonsectorial form, or supply the complete capacity computation proposed in part (2).
