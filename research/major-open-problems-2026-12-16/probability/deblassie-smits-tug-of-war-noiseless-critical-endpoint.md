# The fixed-length noiseless tug-of-war has infinite mean at the critical wedge

**Theorem.** At angle \(\eta_\infty=\pi(1-1/\sqrt2)\), in the literal fixed-length noiseless game of [DeBlassie–Smits, *The tug-of-war without noise and the infinity Laplacian in a wedge*, SPA 123 (2013), §§1–2](https://www.sciencedirect.com/science/article/pii/S0304414913001816), every positive step size admits a sufficiently deep axial start and **one deterministic Borel strategy** for Player I with infinite mean duration against every Player II. This is the equality at the sharp angle now established separately in the [strict threshold proof](deblassie-smits-tug-of-war-sharp-wedge-angle.md). It is not a statement about their prescribed max–min distance-strategy pair, about every starting point, or about exact asymptotic tails. The [finite-noise equality proof](deblassie-smits-tug-of-war-noisy-critical-endpoint.md) uses a smooth profile; its direct Taylor argument does not apply at the singular axis here.

Proposed proof; not externally refereed. The classical degree-two infinity-harmonic sector profile and the planar hodograph method are prior (Aronsson, [1968](https://doi.org/10.1007/BF02590989), [1986](https://doi.org/10.1007/BF01172152)). The new estimates below are for the fixed-radius **discrete** midrange at and near its cusp and under a slowly varying radial perturbation. Searches for the original problem and exact critical noiseless duration found no matching theorem.

## 1. An angular envelope for the critical profile

Scale space so the step length is one. Write \(x=(X,Y)=r(\cos\theta,\sin\theta)\), \(\phi_*=\pi/(2\sqrt2)\), \(\theta_*=\pi/2-\phi_*\), and \(W=\{|\theta|<\theta_*,r>0\}\). In this wedge \(X\asymp r\). Put \(e_\phi=(\cos\phi,\sin\phi)\), \(c_\phi=\cos(\sqrt2\phi)\), and define
\[
 U(x)=\min_{|\phi|<\phi_*}\frac{(x\cdot e_\phi)^2}{c_\phi}.
 \tag{1}
\]
All these scalar products are positive; their infimum is the distance \(d(x)=\operatorname{dist}(x,\partial W)\). For any fixed interior \(x\), the ratio tends to infinity at the two angular endpoints. The ordinary first-order equation is
\[
 \tan(\phi-\theta)=T(\phi),\qquad T(\phi)=2^{-1/2}\tan(\sqrt2\phi).
\]
Indeed, \(c_\phi'/c_\phi=-2T\). The map \(\phi\mapsto\phi-\arctan T(\phi)\) has derivative \(-T^2/(1+T^2)\), is strictly decreasing, and maps the two ends to \(\theta_*\) and \(-\theta_*\), respectively. Thus there is just one optimizer. At it,
\[
 \nabla U=\frac{2r}{s_\phi}e_\phi,\qquad
 \frac{U}{r^2}=\frac{c_\phi}{s_\phi^2},\qquad
 s_\phi=\sqrt{1-\tfrac12\sin^2(\sqrt2\phi)} .
 \tag{2}
\]
These follow by differentiating the minimum in \(x\), using \(\cos(\phi-\theta)=1/\sqrt{1+T^2}\). They hold at the axis as well: the unique minimizing angle is continuous, and the two envelope comparisons with the optimizing angles at \(x\) and \(x+h\) give the derivative there. In particular \(U\) is \(C^1\), is smooth off the axis, satisfies \(0<U\le X^2\) (use \(\phi=0\)), and \(U\asymp r\,d(x)\). For the last comparison, \(c_\phi\) vanishes linearly at either end and \(|d\theta/d\phi|\) tends to one there, while all factors are bounded on the remaining compact angular interval.

Here are the derivative estimates we will use, with \(\rho=|Y|/r\):
\[
 U_X\asymp r,\quad |U_Y|\lesssim r\rho^{1/3},\quad
 |U_{XX}|\lesssim1,\quad |U_{XY}|\lesssim \rho^{1/3},\quad
 |U_{YY}|\lesssim \rho^{-2/3}\quad(Y\ne0).
 \tag{3}
\]
Near the axis, \(\theta=-\phi^3/3+O(\phi^5)\), so \(|\phi|\asymp|\theta|^{1/3}\) and \(|d\phi/d\theta|\lesssim|\theta|^{-2/3}\). The horizontal factor \(2\cos\phi/s_\phi\) in (2) equals \(2+O(\phi^4)\) with derivative \(O(\phi^3)\), while the vertical factor is \(O(\phi)\) with bounded derivative. Differentiating in \(X,Y\) gives (3); away from the axis the same bounds follow on the compact angular ranges, including by the smooth one-sided extension at each side from (2). Near the axis, integration of \(U_Y\) gives \(|X^2-U|\lesssim r^2\rho^{4/3}\), and (2) gives \(|2X-U_X|\lesssim r\rho^{4/3}\).

## 2. Exact discrete subharmonicity of the unsmoothed profile

We prove that for \(r\) sufficiently large and \(d(x)\) larger than a fixed constant,
\[
 \tfrac12\left[\max_{|\xi|=1}U(x+\xi)+\min_{|\xi|=1}U(x+\xi)\right]\ge U(x).
 \tag{4}
\]
For \(-1\le s\le1\), let
\[
 F_x(s)=\min_{|\phi|<\phi_*}\frac{(x\cdot e_\phi+s)^2}{c_\phi}.
\]
The expressions being squared are positive. The sphere minimum is \(F_x(-1)\): take the minimum jointly in \(\xi,\phi\), and for fixed \(\phi\) minimize \(e_\phi\cdot\xi\) by taking \(-e_\phi\). The sphere maximum is \(F_x(1)\): it is at most this quantity, and if \(\phi_+\) is a minimizing angle for \(F_x(1)\), take \(\xi=e_{\phi_+}\). The angular objective at \(x+\xi\) has the same value and first derivative at \(\phi_+\) as the one for \(F_x(1)\). Since (1) has a unique stationary angle for every interior point and \(x+\xi\) is inside \(W\), equality follows.

By reflection take \(Y\ge0\). If \(Y>0\), all minimizing angles of \(F_x(s)\) are strictly negative: compare \(\phi\) and \(-\phi\) and then differentiate at zero. Set \(t=-\phi>0\), \(T=2^{-1/2}\tan(\sqrt2 t)\), \(c=\cos(\sqrt2 t)\), and \(a=X\cos t-Y\sin t+s\). Any critical angle on this side solves
\[
 aT=X\sin t+Y\cos t,\qquad
 Y=\frac{X(T\cos t-\sin t)+sT}{\cos t+T\sin t}.
 \tag{5}
\]
Here \(a\ge d(x)-1\). First suppose \(Y\sqrt X\ge K\), with \(K\) a sufficiently large fixed constant. Every solution to (5) then satisfies
\[
 aT^2>1+3T^2 .
 \tag{6}
\]
For \(t\) smaller than a fixed sufficiently small positive \(t_0\), (5) gives \(Y\le C(Xt^3+t)\), while \(a\asymp X\), \(T\asymp t\). Large \(K\) forces \(\sqrt X\,t\) large and gives (6) on that interval. For \(t\ge t_0\), \(T\) is bounded below, so the fixed lower bound on \(d(x)\) gives (6). All constants here are uniform over \(s\in[-1,1]\). The \(t\)-derivative of the difference between the two sides of the first equation (5) at a zero is \(s+aT^2>0\). It starts negative at zero and tends to \(+\infty\) at \(\phi_*\). There is only one zero, since every zero is simple and crossed from negative to positive. Thus the minimizing angle is smooth in \(s\). Implicit differentiation gives \(t'(s)=-T/(s+aT^2)\), and the envelope formula gives
\[
 F_x''(s)=\frac{2s}{B(s)},\qquad B(s)=c(s+aT^2),\qquad
 \frac{B'(s)}c=\frac{(1+3T^2)s-aT^2}{s+aT^2}.
 \tag{7}
\]
For example, for \(m(s)=a/\sqrt c\) at the optimizer, \(m'=1/\sqrt c\), \(m''=-T^2/(\sqrt c(s+aT^2))\), giving the displayed \(F_x''\). Equation (6) makes \(B\) positive and decreasing, so \(F_x''(s)+F_x''(-s)\ge0\) for \(0\le s\le1\). Integration with weight \(1-s\) proves (4) in this range.

Now \(0\le z:=Y\sqrt X\le K\). Every minimizing angle is \(O_K(X^{-1/2})\), including at \(Y=0\) by reflection and allowing zero. To see this for a nonzero critical angle on the nonpositive half, the coefficient of \(X\) in the second equation (5) is \(\tan(\arctan T-t)\), increasing and positive for \(t>0\). On \(t\ge t_0\) it is bounded below, and the coefficient of \(s\) is bounded by \(1/\sin t_0\), impossible for all sufficiently large \(X\). For \(t<t_0\) equation (5) gives \(Y\ge c_1 Xt^3-C_1t\), which proves the bound. Set \(\phi=v/\sqrt X\). The Taylor expansion, uniform for bounded \(v,z\) and \(|s|\le1\), gives
\[
 F_x(s)=X^2+2sX+s^2+J_s(z)+O_K(X^{-1}),\qquad
 J_s(z)=\min_{v\in\mathbb R}\left(\frac{v^4}{6}+s v^2-2zv\right).
 \tag{8}
\]
Indeed the scaled unoptimized expansion has \(+2zv\) instead of \(-2zv\), with the same minimum; both its true minimizing scaled angles and the quartic minimizers lie in bounded ranges, so the uniform error transfers to the minima.

The limiting midrange increment \(D(z)=1+(J_1(z)+J_{-1}(z))/2-J_0(z)\) is strictly positive at every finite \(z\ge0\). For \(z>0\) the minimizing \(v_s>0\) satisfies \(v_s^3/3+s v_s=z\). Write \(v_1=\sqrt3\,b_-\), \(v_{-1}=\sqrt3\,b_+\), and \(v_0=\sqrt3\,q^{1/3}\), so \(b_-^3+b_-=q=b_+^3-b_+\) and \(q=z/\sqrt3\). If \(m=(b_-+b_+)/2\) and \(h=(b_+-b_-)/2\), the difference and sum of these equations give \(h(3m^2+h^2)=m\) and \(m^3-q=h^4/m>0\). Hence \(D'(z)=2v_0-v_1-v_{-1}<0\). As \(z\to\infty\), \(v_s=v_0-s/v_0+O(v_0^{-3})\) for \(s=\pm1\), and substitution in the objective gives \(J_s=J_0+s v_0^2-s^2+o(1)\). Therefore \(D\to0\), so \(D(z)>0\); also \(D(0)=1/4\). Its minimum on \([0,K]\) is positive. This and (8) prove (4) for all large \(r\), including the axis.

## 3. Stability under a small radial-linear perturbation

For \(0\le b\le c_0r\) with \(c_0>0\) fixed sufficiently small, define
\[
 J_b(\xi)=U(x+\xi)-b\,e_r\cdot\xi,\qquad
 M_b=\tfrac12(\max_{|\xi|=1}J_b+\min_{|\xi|=1}J_b),\qquad e_r=x/r .
\]
We claim \(M_b\ge M_0-Cb/r\) uniformly at the positions used in (4). To prove it, for any optimizing \(\xi_\pm\) at the signs max and min put \(P=\nabla U(x)-b e_r\), \(Q_\pm=\nabla U(x+\xi_\pm)-b e_r\). In the full unit ball \(\nabla U\) differs from \(\nabla U(x)\) by \(O(r^{2/3})\): integrate the estimates (3), using \(\int_I |Y|^{-2/3}\,dY\le C\) for intervals of length at most two. This can be done along horizontal and vertical segments in the two-step ball, which is still in the wedge. Thus \(J_b=U(x)+P\cdot\xi+O(r^{2/3})\) uniformly. Since \(P_X\gtrsim r\), comparison with \(\pm P/|P|\) gives the respective signs of the dot products with \(P\) and \(Q_\pm\). Stationarity on the circle, using \(U\in C^1\), therefore gives
\[
 \xi_\pm=\pm Q_\pm/|Q_\pm|.
 \tag{9}
\]
We show \(|e_r\cdot(\xi_++\xi_-)|\le C/r\). Away from a fixed small axis angle, the Hessian is bounded, so \(Q_\pm/|Q_\pm|\) differ from \(P/|P|\) by at most \(C/r\). Near the axis, write \(\xi_{\pm,Y}\) for the vertical component. Using (3) in (9) and \(|Q_\pm|\gtrsim r\) gives
\[
 |\xi_{\pm,Y}|\le C\left[\left(\frac{|Y|+|\xi_{\pm,Y}|}{r}\right)^{1/3}+\frac{|Y|}r\right]
 \le C'\left[\rho^{1/3}+r^{-1/2}\right].
\]
The last inference follows by separating whether \(|\xi_{\pm,Y}|\) is at most \(|Y|\) or larger and using the cubic inequality in the larger case. For \(|Y|\sqrt r\le K'\), each of \(Q_\pm/|Q_\pm|\) has vertical component \(O_{K'}(r^{-1/2})\), so its horizontal component is \(1+O_{K'}(r^{-1})\), which proves the desired cancellation. For \(|Y|\sqrt r>K'\), take \(K'\) sufficiently large so that each vertical displacement is at most \(|Y|/2\). Then (3) on these straight steps bounds the horizontal component of \(Q_\pm-P\) by \(C\) and the vertical component by \(C\rho^{-1/3}\). The unit vectors \(Q_\pm/|Q_\pm|\) and \(P/|P|\) have vertical components \(O(\rho^{1/3})\), and their difference is \(O(r^{-1}\rho^{-1/3})\). Their horizontal components therefore differ by at most \(C/r\) (take the difference of the positive square roots of one minus the squared vertical components). Dotting their difference with \(e_r\), whose vertical component is at most \(\rho\), again gives \(C/r\). This proves the asserted cancellation in all cases.

The max and min defining \(M_b\) are Lipschitz in \(b\). At points of differentiability their derivatives are the respective \(-e_r\cdot\xi_\pm\): compare the optimizing controls at \(b\) and \(b+h\), or use any fixed optimizer at \(b\) on the two sides. Integrating their derivative sum gives
\[
 M_b\ge M_0-Cb/r .
 \tag{10}
\]

## 4. A logarithmic test which is smoothed only near its distant cutoff

Choose a small \(\delta>0\) and an even smooth angular cutoff equal to one on \(|\theta|\le\delta\) and zero for \(|\theta|\ge2\delta\). Use it to interpolate from \(U\) to \(X^2\), calling the result \(U_s\). It is homogeneous of degree two, smooth up to the sides, equals \(U\) near the sides, and satisfies \(U\le U_s\le X^2\). Also \(|U_s-U|\lesssim\delta^{4/3}r^2\) from (3). Fix a large constant \(M\). Put \(\ell=\log(R/r)\). Let \(\omega_R\) be a smooth function of \(\ell-M\) equal to zero for \(\ell\ge M+2\), one for \(\ell\le M+1\), and between zero and one elsewhere; its spatial derivatives of order \(j=1,2\) are \(O(r^{-j})\). Set
\[
 U_R=(1-\omega_R)U+\omega_R U_s,\quad
 f(u)=u-A\sqrt u,\quad
 w_R=f(U_R)-Dr-r_0^2,\quad
 g_R=\chi(r/R)\log(R/r),\quad G_R=w_R g_R .
 \tag{11}
\]
Here \(\chi\) is a nonnegative smooth cutoff equal to one on \([0,1/2]\) and zero on \([3/4,\infty)\), so \(g_R\ge0\) and \(|D^j g_R|\lesssim r^{-j}\) for \(j=1,2\). Choose \(D\) large for the side margins, \(A\) sufficiently larger than \(D\), and \(r_0\) large relative to the preceding choices. The test is active where \(w_R>0,\ g_R>0\). There \(r>r_0\), \(U_R>Dr\), and \(d(x)\) exceeds the fixed margin of (4): off the small axial smoothing sector \(U_R=U\asymp r d(x)\), while in that sector \(d(x)\gtrsim r\). All unit step segments lie inside \(W\). On each one-step ball \(U_R\) is comparable to its center value, because \(|\nabla U_R|\lesssim r\) uniformly and \(D\) is large. Increase \(r_0\) so \(1/2\le f'(U_R)\le1\) there. Also \(|w_R|\lesssim r^2,\ |\nabla w_R|\lesssim r\) on those balls.

We show that a deterministic full-length strategy gives conditional expected increment of \(G_R\) at least \(-C\), uniformly in \(R\) and in the opposing move.

**Core region \(\ell\ge M+3\).** Throughout the step ball \(U_R=U\) and \(g_R=\log(R/r)\). Write \(u=U(x)\), \(w=w_R(x)\), \(\mu=f'(u)\). Radial first-order expansions with \(|\xi|=1\) give
\[
 G_R(x+\xi)-G_R(x)=
 \ell\,[f(U(x+\xi))-f(u)]-(D\ell+w/r)e_r\cdot\xi+O(1+D\ell/r).
 \tag{12}
\]
Indeed the remainder in \(\ell(x+\xi)-\ell(x)\) is \(O(r^{-2})\), the change in \(w_R\) is \(O(r)\), and the remainder in \(r(x+\xi)-r\) is \(O(r^{-1})\). Set \(b=(D+w/(r\ell))/\mu\). Since \(0<w\le u\le r^2\), large \(M\) and \(r_0\) give \(0\le b\le c_0r\) as in §3. Have Player I choose a maximizer of \(J_b\) on the unit circle. By convexity,
\[
 f(U(x+\xi))-f(u)
 \ge \mu\,[U(x+\xi)-u]+ c A u^{-3/2}[U(x+\xi)-u]^2,
\]
since all \(U\) values used are comparable to \(u\). At the maximizing \(\xi_+\), \(U(x+\xi_+)-u\gtrsim r\): use \(\widehat{\nabla U(x)}\) as a comparison, the uniform \(O(r^{2/3})\) linearization from §3, and \(b\le c_0r\) with \(c_0\) small. Combining the resulting positive squared term on an I win with the linear worst move on an II win, (4), (10), and (12) gives drift at least
\[
 c_2\ell A r^2 u^{-3/2}-C\bigl(1+D\ell/r+\ell b/r\bigr)\ge-C'.
\]
Indeed \(\ell b/r\lesssim D\ell/r+1\) and \(r^2u^{-3/2}\ge1/r\), so \(A/D\) large absorbs the \(\ell/r\) cost. The maximizing unit vector can be chosen Borel, for instance by the smallest maximizing angle in a compact parametrization of the circle.

**Smoothed cutoff and nonaxial points with bounded logarithm.** If \(\ell\le M\), the entire step ball uses \(U_s\). If \(M<\ell<M+3\) but \(|\theta|\) is bounded away from zero by a fixed small constant, \(U_R\) likewise has bounded Hessian throughout the step ball. In either case \(g_R\) is bounded, \(f'\) is bounded and \(f''\ge0\), so \(D^2G_R\succeq-C\,\mathrm{Id}\) there. The product-rule cross terms are bounded by \(|\nabla w_R||\nabla g_R|+|w_R||D^2 g_R|\lesssim1\). Choosing the gradient direction (or a fixed unit direction if it vanishes) guarantees a nonnegative average linear increment against any opponent, while the one-sided Hessian loses at most a constant.

**Axial smoothing transition.** In the remaining case \(M<\ell<M+3\) and \(|\theta|\) is sufficiently small that all step positions have \(|\theta|\le\delta\), the smoothed profile is \(U_s=X^2\). The derivatives of (11), from (3), satisfy on the entire step ball
\[
 (G_R)_X\gtrsim r,\quad |(G_R)_Y|\lesssim r(|Y|/r)^{1/3},\quad
 |(G_R)_{XX}|+|(G_R)_{XY}|\lesssim1,\quad
 |(G_R)_{YY}|\lesssim1+r^{2/3}|Y|^{-2/3}\ (Y\ne0).
 \tag{13}
\]
To verify the first bound, the main contribution is \(g_R f'(U_R)\partial_X U_R\), of order \(g_R r\): \(\partial_X U\) and \(2X\) are positive of order \(r\), and the derivative of \(\omega_R\) times \(U_s-U\) is \(O(\delta^{4/3}r)\). The term \(w_R\partial_X g_R=O(r)\) is absorbed by large \(M\). For the other derivatives use the respective bounds (3), \(|X^2-U|=O(r^2(|Y|/r)^{4/3})\), radial cutoff derivative bounds, and \(U_R\asymp r^2\) in this angular interval. In particular the rank-one term \(f''(U_R)\nabla U_R\otimes\nabla U_R\) is bounded there. The \(Y\) derivatives of radial cutoffs have a factor \(|Y|/r\) wherever needed in the first-derivative bound. In the nonaxial case of the preceding paragraph one may use \(|\theta|\ge\delta/2\) so these two regimes cover all centers once \(r_0\) is large enough.

Have I play the gradient direction at the center. For the worst opposing move choose a global minimizer on the unit circle. By the first-order stationary condition at its endpoint, its direction is parallel or antiparallel to the endpoint gradient; the magnitude bound on its vertical component is the same in either case. For the two moves \(\xi\), (13) thus yields
\[
 |\xi_Y|\lesssim (|Y|/r)^{1/3}+r^{-1/2},
\]
by the same cubic bound as in §3. The linear Taylor remainder of \(G_R(x+\xi)\) is bounded in absolute value along both moves. If \(|Y|\ge2|\xi_Y|\) and \(|Y|\sqrt r\ge1\), its possibly singular term is bounded by \(C r^{2/3}|\xi_Y|^2|Y|^{-2/3}\lesssim1\). Otherwise \(|\xi_Y|\lesssim r^{-1/2}\) (if \(|Y|<2|\xi_Y|\), use the cubic bound again), and integrability of \(|Y+t\xi_Y|^{-2/3}\) along the step bounds the remainder by \(C r^{2/3}|\xi_Y|^{4/3}\lesssim1\). This Taylor formula is legitimate across \(Y=0\) because the profile is \(C^1\) and the isolated second derivative singularity is integrable along a step with nonzero vertical component. Horizontal steps on the axis are smooth and are immediate from (13) and (11). The fair-coin average of the linear terms is nonnegative. This finishes the drift bound without ever applying a bounded-Hessian estimate to the unsmoothed cusp at a possible zero gradient.

## 5. Stopping and one strategy

Take a fixed deep axial \(x_0\) where \(U-A\sqrt U-Dr-r_0^2\) is positive throughout \(B(x_0,3)\). For large \(R\), the test starts there with \(G_R\ge c\log R-C\) uniformly over that ball. Stop the above policy at active-set exit \(\sigma\), afterwards continuing by any legal strategy. All active moves (including the landing at stop) are inside the true wedge. At a finite stop \(G_R\le0\) because \(g_R\ge0\). The stopped test is bounded for each \(R\), since radii in its support are bounded and stay away from zero. The lower drift just proved implies
\[
 \mathbb E\tau\ge \mathbb E\sigma\ge (c\log R-C')/C'
\]
uniformly against every opponent and for the stated neighborhood of starts. To see this, stop first at \(\sigma\wedge n\) and apply the submartingale inequality to \(G_R+C'(\sigma\wedge n)\), then use bounded and monotone convergence if \(\sigma<\infty\) almost surely. If \(\sigma=\infty\) has positive probability, so does infinite duration and the bound is automatic.

Finally use the noiseless scale selector from the strict proof. Until the first observed II win, alternate two opposite full-length moves on I wins. Let \(N\) be the number of leading I wins; \(\Pr(N\ge n)=2^{-n}\), and the position just after the first II move is within distance two of \(x_0\), uniformly over the opposing strategy. Preset \(R_N\) so the last displayed expected-duration lower bound is at least \(4^N\), and then use the corresponding conditional policy. The permitted histories contain the preceding positions and coin outcomes, so this is one deterministic Borel strategy independent of the opponent. Its expected duration is at least \(\mathbb E4^N=\infty\). Scaling restores every positive step size.
