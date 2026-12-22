# Intrinsic heat diagonal monotonicity on spherical orthants and at the two time ends in balls

17 December 2026. Proof draft. Write \(p_D(t,x,y)\) for the kernel of \(e^{t\Delta_D}\), and \(\phi_1\) for an \(L^2\)-normalized positive first Dirichlet eigenfunction. The intrinsic diagonal is \(I_D(t,x)=p_D(t,x,x)/\phi_1(x)^2\); the extra time factor in the ground-state transform has no effect on monotonicity.

**Euclidean balls.** For the unit ball in every fixed dimension \(d\), \(I_D(t,x)\) is strictly increasing in \(|x|\) for all sufficiently small \(t>0\) and all sufficiently large \(t\), including the continuously extended boundary value. For \(d=1\) this holds for every \(t>0\). For \(d\ge2\) the intermediate times in Bañuelos–Kulczycki–Siudeja Conjecture 5.7 remain open here.

**Spherical coordinate chambers.** For \(1\le k\le n+1\) let
\[
 C_{n,k}=\{x\in S^n:x_i>0,\quad 1\le i\le k\}.
\]
At every \(t>0\), its intrinsic diagonal, as a function of \(a_i=x_i^2\), extends smoothly to the simplex \(a_i\ge0,\ \sum_i a_i\le1\), and satisfies
\[
    (-1)^{|\alpha|}\partial_a^\alpha I_{C_{n,k}}(t,a)>0
    \tag{1}
\]
for every multi-index \(\alpha\), using the formula extension when \(k=n+1\). It is strictly Schur-convex on each fixed-sum slice: majorization of \(a\) increases it strictly unless the two coordinate lists differ only by permutation. In particular on every round hemisphere the intrinsic diagonal increases strictly all the way from the pole to the equator, for all times.

## 1. Spherical chambers and the full one-dimensional case

Let \(H_n(t,u)\) denote the full-sphere heat kernel as a function of \(u=x\cdot y\). The classical dimension recurrence is
\[
   \partial_uH_n(t,u)=2\pi e^{-nt}H_{n+2}(t,u), \quad -1\le u\le1. \tag{2}
\]
For completeness, for \(n\ge2\) put \(\gamma=(n-1)/2\). The degree-\(l\) zonal projector as a polynomial in \(u\) is \(\lvert S^n\rvert^{-1}(l+\gamma)C_l^\gamma(u)/\gamma\). Use \((C_l^\gamma)'=2\gamma C_{l-1}^{\gamma+1}\), \(\lvert S^{n+2}\rvert/\lvert S^n\rvert=2\pi/(n+1)\), and \(l(l+n-1)-(l-1)(l+n)=n\). For \(n=1\) the projector is \(2T_l(u)/|S^1|\) for \(l\ge1\), and \(T_l'=lU_{l-1}\) gives just the same identity. Termwise differentiation is justified uniformly on \([-1,1]\) at fixed positive time by exponential spectral damping against polynomial derivative bounds of the normalized projectors. Iterating (2) shows that every \(u\)-derivative is strictly positive everywhere in this interval, by positivity of the higher-dimensional full-sphere heat kernels.

The positive first eigenfunction of the chamber is \(c\prod_{i=1}^kx_i\), where \(c>0\) normalizes the \(L^2\) norm: the homogeneous product is harmonic and its spherical restriction has eigenvalue \(k(k+n-1)\), while its positivity in the connected chamber identifies the eigenfunction as the first. Coordinate reflections give the antisymmetric kernel, by odd extension in the reflecting hyperplanes (the sum solves the heat equation, vanishes at the walls, and has the required initial condition on the chamber). In particular the diagonal is
\[
   \sum_{J\subseteq[k]}(-1)^{|J|}
       H_n\Big(t,1-2\sum_{j\in J}a_j\Big).
\]
Iterated fundamental theorem of calculus and cancellation of \(\phi_1^2\) show
\[
 I_{C_{n,k}}(t,a)=\frac{2^k}{c^2}\int_{[0,1]^k}
       \partial_u^k H_n\Big(t,1-2\sum_i a_i v_i\Big)\,dv.
 \tag{3}
\]
For \(k=n+1\) only \(\sum a_i=1\) is geometric, but (3) defines the extension to \(\sum a_i\le1\). The derivatives at boundary faces can be taken as limits of the formal derivatives under the integral; the spherical zonal series in fact extends analytically in \(u\) to a neighborhood of \([-1,1]\), by exponential spectral damping against at most exponential polynomial growth on fixed complex neighborhoods. Strict (1) follows from (2). The Hessian of (3) tests strictly positively on each nonzero \(h\in\mathbb R^k\), since it integrates \((h\cdot v)^2\) against a strictly positive factor. Symmetry and strict convexity give the claimed strict Schur-convexity by the permutahedron characterization of majorization. The hemisphere \(k=1\) has \(a_1=\cos^2 r\), where \(r\in[0,\pi/2]\) is distance from the pole, and the strict derivative conclusion follows. A semicircle is a one-dimensional Euclidean interval, giving the full \(d=1\) case by scaling.

## 2. An exact radial boundary condition in a Euclidean ball

Let \(D=B^d\), \(d\ge2\), and \(\phi_1(r)=\phi(r)\) be radial. For any Dirichlet eigenfunction \(\psi\), smooth boundary regularity gives on \(r=1\)
\[
   \psi_{rr}=-(d-1)\psi_r,
\]
since \(\psi=0\) there and the spherical tangential Laplacian of its boundary restriction vanishes. The same holds for \(\phi\); \(\phi'(1)<0\) by the Hopf lemma. Thus \(\psi/\phi\) extends smoothly in a collar of the boundary with zero radial derivative at \(1\), by Taylor expansion and division by \(1-r\). It follows that
\[
  \frac{d}{dr} I_D(t,re)=0\quad\text{at }r=1\quad(t>0), \tag{4}
\]
for any fixed unit vector \(e\). One can apply the same argument separately in both heat kernel variables at fixed positive time (the time derivative of the boundary restriction is zero), or use the normally convergent normalized spectral expansion. For the latter, standard global boundary elliptic estimates give each \(L^2\)-normalized eigenfunction a \(C^j(\overline D)\) bound polynomial in its eigenvalue, and the collar division requires only one extra derivative. This also ensures smoothness after normalization at every fixed positive time. Radial symmetry gives derivative zero at the center.

## 3. Uniform strict increase for short times in every dimension

Use \(t=\epsilon^2\), boundary point \(e=e_d\), and \(D_\epsilon=\{z:e-\epsilon z\in D\}=\{2z_d>\epsilon|z|^2\}\). These domains increase to the half-space \(z_d>0\) as \(\epsilon\downarrow0\). On every fixed bounded neighborhood of the boundary axis, flatten the lower graph by
\[
 z_d=g_\epsilon(z')+u,\qquad
 g_\epsilon(z')=\frac{1-\sqrt{1-\epsilon^2|z'|^2}}{\epsilon};
\]
\(g_\epsilon\to0\) in every \(C^j\) on that neighborhood. The scaled kernel is \(p_{D_\epsilon}(s,z,w)=\epsilon^d p_D(\epsilon^2s,e-\epsilon z,e-\epsilon w)\).

We use the following local convergence, including boundary derivatives. For \(s=1\) and on any compact bounded region of both flattened half-space variables, the kernels converge in spatial \(C^4\) to the reflected Gaussian kernel of the half-space. Indeed free-kernel domination gives a uniform sup bound for \(1/4\le s\le2\). In the flattened chart the Dirichlet coefficients are uniformly smooth and elliptic, so local boundary and interior parabolic estimates give uniform derivative bounds of all fixed orders in the first spatial variable on smaller regions at positive times. Derivatives in that variable still solve the heat equation with homogeneous Dirichlet data in the second variable, whose chart is independent; applying the estimates there gives uniform mixed derivative bounds as well. Shrinking the time interval finitely often leaves a neighborhood of \(s=1\). Uniform bounds one order higher give compactness in \(C^4\). In the interiors, pointwise convergence for the unflattened fixed points follows from the free Brownian bridge representation (generator \(\Delta\)): every compact bridge trajectory staying in the open half-space lies in \(D_\epsilon\) for all sufficiently small \(\epsilon\); the events increase to that event. Flattened coordinates approach the identity and uniform derivative bounds transfer the pointwise limits. Thus all compactness limits agree with the half-space kernel by interior equality and continuity to the boundary, which proves the stated convergence.

On the boundary normal axis, put \(Q_\epsilon(u)=p_{D_\epsilon}(1,ue,ue)\). For each fixed \(A<\infty\), \(Q_\epsilon\to(4\pi)^{-d/2}(1-e^{-u^2})\) in \(C^4([0,A])\); the reflected displacement has length \(2u\). Both \(Q_\epsilon(0)\) and \(Q_\epsilon'(0)\) vanish by the Dirichlet condition in each variable. Thus \(Q_\epsilon(u)/u^2\) converges in \(C^2\), as is seen by writing it as \(\int_0^1(1-v)Q_\epsilon''(v u)\,dv\). Also \(\phi(1-\epsilon u)/(\epsilon u)\to-\phi'(1)>0\) in \(C^2\) after the same smooth division. Consequently the rescaled intrinsic diagonal
\[
       J_\epsilon(u)=\epsilon^{d+2} I_D(\epsilon^2,(1-\epsilon u)e)
       \longrightarrow c\,\frac{1-e^{-u^2}}{u^2}
\quad\text{in }C^2([0,A]),\qquad c>0. \tag{5}
\]
The limit equals \(c\int_0^1e^{-v u^2}\,dv\), whose derivative is at most \(-c_A u\) for \(0\le u\le A\), with \(c_A>0\). Both the limit and \(J_\epsilon\) have derivative zero at \(0\) by (4). The \(C^2\) convergence therefore bounds their derivative difference by \(o(1)u\), proving strict outward monotonicity in the entire layer \(0<1-r\le A\sqrt t\).

We check the rest uniformly, and then choose \(A\) large. Let \(E(t,x,y)=p_{\mathbb R^d}(t,x,y)-p_D(t,x,y)\). For \(\delta_y=\mathrm{dist}(y,\partial D)\ge\sqrt t\), Hunt's formula and direct Gaussian differentiation imply, for each fixed multi-index \(\alpha\),
\[
  |\partial_y^\alpha E(t,x,y)|
     \le C_\alpha t^{-(d+|\alpha|)/2}e^{-c_\alpha\delta_y^2/t}. \tag{6}
\]
In the formula, the exit position lies on the boundary, so its distance to \(y\) is at least \(\delta_y\); the free Gaussian derivative at any remaining time \(0<s\le t\) is bounded by the right side after absorbing \((t/s)^{(d+|\alpha|)/2}\) in the Gaussian exponential. This also justifies differentiation under the expectation. The same direct bound with \(|\alpha|=0\) makes \(p_D(t,x,x)\) at least a fixed multiple of \(t^{-d/2}\) whenever \(1-|x|\ge A\sqrt t\), for \(A\) large.

For \(1/2\le r<1\), one has \(-\phi'(r)/\phi(r)\ge c/(1-r)\). Indeed \(\phi'(r)<0\) by the radial ground-state equation, and the bound near 1 follows from its simple zero; use compactness elsewhere. By symmetry of \(E\), its full diagonal radial derivative is twice the derivative in the second variable at \(x=y=re\). The free diagonal is spatially constant. Hence in \(1-r\ge A\sqrt t,\ r\ge1/2\),
\[
       |\partial_r\log p_D(t,re,re)|\le C t^{-1/2}e^{-c(1-r)^2/t}.
\]
For \(A\) sufficiently large this is smaller than \(-2\phi'(r)/\phi(r)\), proving positivity of \(\partial_r\log I_D\).

For \(0\le r\le1/2\), the same comparison needs a factor \(r\) at the center. The second radial derivative of the diagonal correction \(E(t,re,re)\) is at most \(Ct^{-(d+2)/2}e^{-c/t}\) in absolute value. For the pure kernel derivatives this is (6) and symmetry. For the mixed derivatives apply an interior parabolic first-derivative estimate in the first variable, on radius proportional to \(\sqrt t\) and times between \(t/2\) and \(t\), to \(\partial_y E\), whose sup is bounded by (6) and which solves the homogeneous heat equation in the first variable. Since the diagonal is radial its first derivative vanishes at the center, giving
\[
       |\partial_r\log p_D(t,re,re)|
         \le Cr\, t^{-1} e^{-c/t}
\]
on this region for sufficiently small \(t\). But \(-\phi'(r)/\phi(r)\ge c' r\), by the radial ground-state equation including \(\phi''(0)=-\lambda_1\phi(0)/d<0\). This proves the remaining strict sign. All regions jointly prove strict outward monotonicity at short times, including comparisons to the boundary endpoint by continuity.

## 4. Uniform strict increase for long times in every dimension

The lowest Dirichlet level above the radial ground state on \(B^d\) is exactly the first angular (\(l=1\)) level \(\lambda_a\). To recall the ordering, radial separation gives Bessel zeros \(j_{\nu+l,k}\) with \(\nu=d/2-1\). The \(l=1\) first zero lies before the \(l=0\) second zero by the interlacing of \(J_\nu,J_{\nu+1}\); the lowest zero is strictly increasing in the angular level by Rayleigh comparison of the increasing centrifugal potentials. Let \(u(r)>0\) be the first \(l=1\) radial factor on \(0<r<1\), and \(g=u/\phi\). Write \(m(r)=r^{d-1}\phi(r)^2\) and \(b=\lambda_a-\lambda_1\). The radial equations give
\[
   (m g')'=m\big((d-1)/r^2-b\big)g.
   \tag{7}
\]
Here \(b>d-1\), by testing the eigenfunction's radial energy: the ordinary radial energy term is at least \(\lambda_1\) times the norm, and the centrifugal term is strictly more than \(d-1\) times the norm since \(r^{-2}>1\) almost everywhere. Both endpoint limits of \(m g'\) are zero: \(g(r)\) is a positive constant times \(r+O(r^3)\) at zero, and it is smooth at one by the boundary division. Thus \(m g'\) increases from zero, and then decreases to zero after the unique sign change of the factor on the right. In particular \(g'>0\) for all \(0<r<1\).

In fact \(g(r)g'(r)\ge c r(1-r)>0\) uniformly. Near zero this follows from the regular Bessel factor. Near one \(m(r)\sim c_1(1-r)^2\), \(g(1)>0\) (the nonzero boundary derivative of the nontrivial radial factor), and backward integration of (7) gives \(g'(r)\sim (b-d+1)g(1)(1-r)/3\); use compactness of the intermediate interval.

By the spherical addition formula for the \(l=1\) space, the weighted intrinsic diagonal has expansion
\[
  e^{\lambda_1 t}I_D(t,r)=1+c_2 e^{-bt}g(r)^2+\mathcal R_t(r),\qquad c_2>0 .
\]
Let \(\lambda_b\) be the next *distinct* spectral level after \(\lambda_a\). The global elliptic estimates for the quotients described in §2, and the polynomial eigenvalue counting bound (for instance compare by domain monotonicity to an enclosing cube), yield
\(\|\mathcal R_t\|_{C^2([0,1])}\le C e^{-(\lambda_b-\lambda_1)t}\) for \(t\ge1\). More explicitly, average each squared quotient over the sphere, use its \(C^2\) bound polynomial in the eigenvalue, and factor out \(e^{-(\lambda_b-\lambda_1)t}\) from the exponentially summable tail. The derivative of every such averaged quotient square is zero at 0 by averaging directions, and zero at 1 by §2. Therefore
\[
  |\mathcal R_t'(r)|\le C'e^{-(\lambda_b-\lambda_1)t}\,r(1-r).
\]
The preceding lower bound for \(g g'\) and \(\lambda_b>\lambda_a\) prove the strict long-time sign uniformly over \(0<r<1\).

## Sources and limits

[Bañuelos–Kulczycki–Siudeja, *Neumann Bessel heat kernel monotonicity*, Conj. 5.7](https://www.math.purdue.edu/~banuelos/Papers/BanKulSiu.pdf#page=18) explicitly asks normalized Dirichlet monotonicity for Euclidean balls in all dimensions, all positive times. It also appears in the [AIM list, Problem 4](https://www.math.purdue.edu/~banuelos/Lectures/aim.pdf#page=23). [Pascu–Gageonea](https://doi.org/10.1016/j.jfa.2010.08.014) proved the other, Neumann heat kernel conjecture; that is not the result considered here. The spherical recurrence (2) and the boundary half-space model are standard ingredients; see [Nowak–Sjögren–Szarek](https://arxiv.org/abs/1802.09385) on spherical heat kernels and [Grieser, §3](https://web.math.ku.dk/grubb/notes/heat.pdf#page=17) on smooth-boundary parabolic scaling. Targeted searches did not find the spherical divided-difference/majorization theorem or an exact matching treatment of these Euclidean normalized short/long regimes. No assertion is made about intermediate Euclidean times in dimensions \(d\ge2\), arbitrary convex domains, or the spectrum of a different boundary condition.