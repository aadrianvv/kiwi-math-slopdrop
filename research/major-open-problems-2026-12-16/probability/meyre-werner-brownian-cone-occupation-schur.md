# A Schur-estimate proof for Brownian cone occupation

This companion to the [earlier campaign proof for Lipschitz angular domains](meyre-werner-brownian-cone-occupation-sharp-cdf.md) gives a different operator-norm estimate and also covers finite convex unions whose angular boundary need not be Lipschitz. It is not a second resolution of the Meyre–Werner CDF problem.

**Theorem.** Let \(d\ge2\), let \(B\) be standard Brownian motion in \(\mathbb R^d\) started at 0, and let \(C\) be a proper closed cone with nonempty interior. Suppose either that \(C\) is a finite union of closed convex cones with nonempty interior, or that \(C\cap S^{d-1}\) is the closure of a domain with \(C^2\) boundary on the sphere. Put
\[
 A_t=\int_0^t \mathbf1_C(B_v)\,dv,\quad
 G=S^{d-1}\setminus C,\quad
 \Lambda=\lambda_1(-\Delta_{S^{d-1}}/2;G),\quad
 \rho=\frac{\sqrt{(d/2-1)^2+2\Lambda}-(d/2-1)}2 .
\]
Here \(\lambda_1\) is the Dirichlet minimum, including when \(G\) is disconnected. Then for a finite positive constant \(k(C)\),
\[
 \mathbb P(A_1<u)\ \sim\ k(C)u^\rho\qquad(u\downarrow0).
 \tag{1}
\]
In a planar sector of angle \(\theta\in(0,2\pi)\), this gives both endpoint cumulative tails, with exponents \(\pi/[2(2\pi-\theta)]\) at 0 and \(\pi/(2\theta)\) at 1, and finite positive leading constants. In particular the quadrant has exponents \(1/3\) and \(1\).

**Scope and provenance.** This proves the exact equivalent in [Meyre–Werner (1995), §6, (13), p. 417](https://link.springer.com/content/pdf/10.1007/BF01200504.pdf#page=9) in particular for their convex-cone setting: their exponent \(1/\xi\) is \(\rho\), and their Theorem 2 gives two-sided comparable bounds, not a limit constant. [Bass–Burdzy (1996), Theorem 1.3](https://doi.org/10.1214/EJP.v1-3) proves the log-ratio exponent for much broader cones, using the *closed* spherical complement for its eigenvalue. For the cone classes here the open angular complement and its closure give the same killed process from the interior: boundary points are regular for penetration into an inscribed cone. The soft-to-hard estimate below adapts the early-hit/late-hit split of [Demuth–Jeske–Kirsch (1993), §3, (3.2)](https://www.numdam.org/item/AIHPA_1993__59_3_327_0.pdf#page=13), for a fixed large potential on Brownian (not logarithmic-time OU) trajectories. The summable time-dependent OU product yields the equivalent rather than a comparison. [Nakayama (1997)](https://doi.org/10.3792/pjaa.73.26) is also close: [Profeta's research memoir, p. 38, around (III.5)](https://math.maths.univ-evry.fr/cprofeta/labo/HDR.pdf#page=46) describes its contribution as analogous two-sided power bounds. The Nakayama full text could not be verified directly here. Targeted searches located no later exact equivalent. No pointwise density asymptotic (their separate (14)), nor a full quadrant occupation distribution as asked by [Bingham–Doney (1988)](https://doi.org/10.2307/3214239), is asserted.

## 1. The logarithmic-time evolution

On the same Brownian path, \(X_s=e^{-s/2} B_{e^s}\), \(-\infty<s<\infty\), is stationary reversible Ornstein–Uhlenbeck with invariant standard Gaussian \(\gamma\) and generator \(\mathcal L=(\Delta-x\cdot\nabla)/2\). For \(\lambda=e^b\), scaling and the conic property give
\[
 L(\lambda):=\mathbb E e^{-\lambda A_1}
 =\mathbb E e^{-A_{e^b}}
 =\mathbb E\exp\!\left(-\int_{-\infty}^b e^s\mathbf1_C(X_s)\,ds\right).
 \tag{2}
\]
Let \(g_b\) denote the unnormalized density relative to \(\gamma\) of \(X_b\) with the weight inside this expectation. Thus \(L(e^b)=\langle 1,g_b\rangle\) and \(e^{-1}\le g_0\le1\) almost everywhere. Markov conditioning gives \(g_{a+t}=U_{a,t}g_a\), where the positive forward operator is defined by
\[
 \langle h,U_{a,t}f\rangle
 =\mathbb E_\gamma\!\left[f(X_0)h(X_t)
       \exp\!\left(-\int_0^t e^{a+s}\mathbf1_C(X_s)\,ds\right)\right].
\]
For \(D=\mathbb R^d\setminus C\), let \(S_D(t)\) be the OU semigroup killed on leaving \(D\), extended by zero outside \(D\) at both ends. Let \(S_V(t)\) be the OU semigroup with the constant killing rate \(V\mathbf1_C\). On nonnegative functions the corresponding kernels satisfy
\[
 0\le U_{a,t}-S_D(t)\le S_{e^a}(t)-S_D(t).
 \tag{3}
\]
Indeed the inequalities follow directly from pathwise weights in the bilinear formula with nonnegative \(f,h\); the lower and upper comparison kernels are symmetric by stationary time reversal. No symmetry of the nonautonomous operator is needed.

## 2. A summable operator-norm hardening bound

Two geometric estimates suffice. First, every \(x\in C\) lies in a closed convex subcone \(K_x\subset C\) with nonempty interior, and these \(K_x\) can be chosen from the rotations of finitely many fixed cones. For a finite convex union, take a component containing \(x\). In the smooth angular case a uniform inward spherical rolling ball of radius \(r_*>0\), chosen \(<\pi/2\), gives the assertion: points deeper than \(r_*\) are centers of such balls, while points at distance \(0\le s<r_*\) from the boundary lie on an inward normal segment at distance \(s\) from a nearest boundary point, in the ball centered at inward distance \(r_*\). The existence of uniform radius and this normal description follow from the compact \(C^2\) boundary and its tubular neighborhood. Closed angular balls of this radius generate convex circular cones. At 0 take any one of the subcones.

Second, there is a uniform Gaussian exterior-layer bound
\[
 \sup_{a\in\mathbb R^d}\mathbb P\{a+\sigma Z\notin C,\ 
               \operatorname{dist}(a+\sigma Z,C)\le r\}
     \le K_C r/\sigma,
 \tag{4}
\]
where \(Z\) is standard Gaussian. For a closed convex component \(C_i\), its \(r\)-parallel set is contained in \(C_i+[-r,r]^d\). Add each coordinate segment successively. At every addition, holding the other coordinates fixed, a nonempty convex interval extends by at most \(r\) at each end and an empty interval stays empty. Condition on the other coordinates and use the uniform one-dimensional normal density bound, then add over all coordinates and components. In the smooth angular case, the conic boundary is covered by finitely many portions of global Lipschitz graphs. Indeed at an angular boundary point \(\theta\) write \(x=t\theta+y+z\nu\), where \(\nu\) is the spherical unit normal and \(y\perp\theta,\nu\). Near that direction the boundary graph is \(z=tF(y/t)\) for \(t>0\) and \(|y|<c t\), in a fixed gnomonic chart. Its gradient is bounded on a smaller such cone (the \(t\)-derivative is \(F-(y/t)\cdot\nabla F\)), whose base is convex. Extend the graph Lipschitzly to the full base hyperplane. Compactness gives finitely many such descriptions and includes the origin in their closures. A point outside \(C\) of distance at most \(r\) lies within distance \(r\) of one of these graphs. Its normal coordinate differs from the graph height above its base coordinates by at most a constant times \(r\); conditioning on the latter coordinates proves (4).

For an OU process started at \(x\in C\), write \(X_s^x=e^{-s/2}x+X_s^0\). Since \(K_x+K_x\subseteq K_x\), time spent by \(X^x\) in \(C\) dominates the time spent by \(X^0\) in \(K_x\) under this coupling. Further,
\[
 X_s^0=e^{-s/2}B_{e^s-1},\qquad
 \int_0^\delta \mathbf1_{K_x}(X_s^0)\,ds
 \ \ge e^{-\delta}\int_0^{e^\delta-1}\mathbf1_{K_x}(B_v)\,dv .
\]
For \(0<\delta\le1\), Brownian scaling and the upper half of Meyre–Werner Theorem 2 for the finitely many convex cone types bound
\[
 \sup_{x\in C}\mathbb E_x e^{-V\int_0^\delta\mathbf1_C(X_s)\,ds}
 \le K_C(V\delta)^{-\beta}\qquad(V\delta\ge1)
 \tag{5}
\]
for some \(\beta>0\). This follows by integration against the CDF bound \(K u^\beta\), with \(\beta\) taken as the minimum of the finitely many exponents; rotations change neither this bound nor the OU law.

Fix any \(\varepsilon>0\); the following bounds are uniform in \(t\in[\varepsilon,1]\). Write \(\tau=\inf\{s\ge0:X_s\in C\}\). The difference kernel of \(S_V(t)-S_D(t)\) is nonnegative and its row sum at \(x\) is \(\mathbb E_x[e^{-V\int_0^t\mathbf1_C(X_s)\,ds};\tau\le t]\); on \(\{\tau>t\}\) the soft weight is exactly 1. Let \(\delta=V^{-1/2}<\varepsilon/2\) and \(r=\delta^{1/4}\). For \(\tau\le t-\delta\), discard the weights before the hit and after the next \(\delta\) units of time, then apply (5) by the strong Markov property. For \(t-\delta<\tau\le t\), \(X_{t-\delta}\) is outside \(C\). If its distance is at most \(r\), (4) with the variance \(1-e^{-(t-\delta)}\), bounded below, bounds this probability by \(K_{\varepsilon,C}r\). From any point \(y\) at distance greater than \(r\), the deterministic path \(e^{-s/2}y\) stays at distance at least \(e^{-\delta/2}r\) by the conic property. A hit within \(\delta\) therefore needs a centered OU noise excursion of size at least \(e^{-\delta/2}r\); the Brownian representation for \(X^0\) and a coordinatewise reflection bound make its probability at most \(K_d e^{-c_d r^2/\delta}\). These estimates include starts inside \(C\) in the early-hit case. They give uniformly vanishing row sums \(O_{\varepsilon,C}(V^{-\eta})\) for some \(\eta>0\) independent of \(\varepsilon\). Because the difference kernel is symmetric relative to \(\gamma\), the column sums satisfy the same bound; Schur gives its \(L^2(\gamma)\) norm bound. For arbitrary signed input in (3), the absolute value of the difference applied to \(f\) is bounded by the symmetric comparison difference applied to \(|f|\). Hence
\[
 \|U_{a,t}-S_D(t)\|_{2\to2}\le K_{\varepsilon,C}e^{-\eta a},
 \qquad \varepsilon\le t\le1
 \tag{6}
\]
for sufficiently large \(a\).

## 3. The hard ground state and product limit

The hard generator has Dirichlet energy \(\frac12\int_D|\nabla f|^2\,d\gamma\), the closure of the energy on \(C_c^\infty(D)\). This standard killed-form identity can be seen by exhausting \(D\) by smooth relatively compact open sets: a surviving path over a fixed closed time interval is compactly contained in \(D\), and the increasing smooth-domain forms exhaust the indicated Friedrichs form. The hard semigroup is compact for any positive time, since its kernel is dominated by the full Mehler kernel, which is Hilbert–Schmidt relative to \(\gamma\) (its squared Hilbert–Schmidt norm is \((1-e^{-t})^{-d}\), for example by the Hermite expansion).

Let \(p=2\rho\) so \(p(p+d-2)=2\Lambda\), \(p>0\). The angular Dirichlet inequality, followed by integration by parts in the radial density \(w(r)=r^{d-1}e^{-r^2/2}\), gives the Rayleigh lower bound \(\rho\) because
\[
 \int_0^\infty \bigl(|v'|^2+2\Lambda r^{-2}|v|^2\bigr)w\,dr
  = \int_0^\infty |v'-p v/r|^2w\,dr +p\int_0^\infty |v|^2w\,dr .
\]
Take the nonnegative angular Dirichlet minimizer \(\psi\in H^1_0(G)\), which exists by spherical Rellich compactness. The function \(\phi(r,\theta)=r^p\psi(\theta)\), zero on \(C\), attains equality. It belongs to the Dirichlet form domain by smooth angular approximation and radial cutoffs: the energy at the origin is finite and the cutoff cost tends to zero as \(r^{d-2+2p}\), while the Gaussian controls infinity. This proves the exact bottom eigenvalue \(\rho\) and gives a nonzero nonnegative ground state. Compactness yields a gap below the maximum eigenvalue of \(S_D(1)\) after removing its finite-dimensional top eigenspace, with no connectedness or simplicity assumption.

Set \(u_n=e^{\rho n}g_n\), \(Q=e^\rho S_D(1)\), and \(E_n=e^\rho(U_{n,1}-S_D(1))\). The self-adjoint \(Q\) is a positive-semidefinite contraction; write \(P_*\) for its orthogonal projection on the eigenvalue 1. We have \(u_{n+1}=(Q+E_n)u_n\), with \(\sum_n\|E_n\|<\infty\). The product of \(1+\|E_n\|\) uniformly bounds \(\|u_n\|_2/\|u_0\|_2\). Therefore the increments of \(P_*u_n\) are summable in norm. On its orthogonal complement, the recursion is a strict contraction plus the vanishing errors \((I-P_*)E_nu_n\), so that component tends to zero. Thus \(u_n\to\phi_*\) in \(L^2(\gamma)\), with \(P_*\phi_*=\phi_*\). This limit is nonnegative and nonzero: \(u_n\ge0\), the difference kernels in (3) are nonnegative, and the inner product with the nonnegative ground state \(\phi\) is nondecreasing and starts strictly positive because \(g_0\ge e^{-1}\).

For each fixed \(t\in(0,1]\), (6) gives \(e^{\rho(n+t)}g_{n+t}\to\phi_*\) because \(S_D(t)\phi_*=e^{-\rho t}\phi_*\), uniformly for fractions bounded away from 0 in this interval. Alternatively, to cover all fractions including arbitrarily small ones, restrict to fractions \(j/m\) for any fixed integer \(m\), then squeeze \(L(e^b)\) at neighboring such mesh points by monotonicity of (2). The factors \(e^{\rho b}\) change by at most \(e^{\rho/m}\) between them; letting \(m\to\infty\) gives the full continuous-parameter limit
\[
 L(\lambda)\sim K_*\lambda^{-\rho},
 \qquad K_*=\langle 1,\phi_*\rangle\in(0,\infty).
 \tag{7}
\]

Finally the Laplace–Tauberian implication gives \(k(C)=K_*/\Gamma(1+\rho)\). One direct justification is to take the locally finite measures \(\lambda^\rho\mathcal L(\lambda A_1)\) on \([0,\infty)\). They are vaguely precompact by their Laplace bounds at 1. The tails of the integral against \(e^{-t y}\) are uniformly negligible by bounding with \(e^{-t R/2}\) times the transform at \(t/2\) for \(y\ge R\). By (7) every subsequential limit has transform \(K_*t^{-\rho}\), hence is \(K_*y^{\rho-1}dy/\Gamma(\rho)\) by uniqueness of the Laplace transform. Taking its mass on \([0,1)\) proves (1). For a planar sector the angular interval eigenvalue is \(\frac12(\pi/(2\pi-\theta))^2\). Apply (1) also to the closed complementary sector, since Brownian motion spends zero time on the boundary rays, to get the other endpoint. The same two-sided endpoint conclusion, with the corresponding angular eigenvalues, applies whenever both a cone and its closed complement satisfy the stated geometric classes, for example to every proper full-dimensional closed polyhedral cone.
