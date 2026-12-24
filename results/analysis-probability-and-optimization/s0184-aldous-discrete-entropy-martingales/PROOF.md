# The critical mesh-to-time phase of Aldous's entropy martingale

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed. Companion to the [joint fine-grid limit](aldous-max-entropy-martingale-joint-fine-grid.md) and [joint coarse-grid limit](aldous-max-entropy-martingale-joint-coarse-grid.md) for [Aldous's 2019 exact discrete Shannon-entropy model](https://www.stat.berkeley.edu/~aldous/Research/OP/ent-MG.pdf). This gives the remaining positive finite mesh-to-time regime, not a new derivation of either previously known continuum endpoint optimizer.

Let
\[
 Q(w)=\sum_{j\in\mathbb Z}e^{-w j^2/2},\quad
 F(w)=\log Q(w),\quad
 a(w)=\frac{\sum_j j^2 e^{-wj^2/2}}{Q(w)},\qquad w>0 .
\]
Thus \(F'(w)=-a(w)/2\), and \(F:(0,\infty)\to(0,\infty)\) is strictly decreasing onto. Let \(U\) solve the forward, remaining-time equation
\[
 U_\tau=F(-U_{xx})\quad(\tau>0,\ -1<x<1),\qquad
 U(0,x)=0,\quad U(\tau,\pm1)=0 .
 \tag{1}
\]
We use its continuous viscosity formulation below, and prove that \(U\) is classical and \(U_{xx}<0\) throughout the interior. In this theorem **\(\tau\)** measures grid-scaled time remaining, not the running time \(t\) of the match.

**Theorem.** Suppose \(T,N\to\infty\) with \(T/N^2\to\theta\in(0,\infty)\). Aldous's exact entropy-optimizing lattice martingale, scaled to \([-1,1]\) over \([0,1]\) and linearly interpolated, converges in law in \(C([0,1])\) to the bounded martingale
\[
 dX_t=\sqrt{\theta\,a\!\left(-U_{xx}(\theta(1-t),X_t)\right)}\,dB_t,
 \qquad X_0=0,
 \tag{2}
\]
with absorption at \(\pm1\) and \(X_1\in\{-1,1\}\) almost surely. Its maximum raw Shannon path entropy divided by \(N^2\) converges to \(U(\theta,0)\). More generally the discrete remaining-value functions converge to \(U\) uniformly on each bounded \(\tau\)-strip including the spatial and time boundaries.

The critical coefficient is a discrete-Gaussian variance, not the continuous Gaussian approximation used in the very fine grid limit. With the two companion regimes this identifies every convergent mesh-to-time ratio. The family of path laws in (2) is continuous in positive \(\theta\), and tends at \(\theta\downarrow0\) to the fixed-horizon cosine diffusion of Backhoff-Veraguas–Beiglböck and at \(\theta\uparrow\infty\) to the scaled neutral Wright–Fisher diffusion of Backhoff–Zhang. These statements concern limits of Aldous's discrete optimizer; no priority is claimed for the two continuum diffusions themselves.

## 1. Critical value convergence

Let \(e_m^N(x)\) be the raw optimal entropy for \(m\) unrestricted steps and the final Bernoulli step on \(N^{-1}\mathbb Z\cap[-1,1]\). As in the base proof, \(e_0^N(x)\) is bounded binary entropy, and
\[
 e_{m+1}^N(x)= \inf_{\lambda}\log\sum_{y} e^{e_m^N(y)+\lambda(y-x)}.
 \tag{3}
\]
Each value is concave in \(x\): the right side is the infimum of affine functions of \(x\), also yielding its claimed endpoint values. Use linear interpolation in \(x\) and in \(\tau=m/N^2\) for \(e_m^N(x)/N^2\).

These interpolants are equicontinuous on bounded strips in the limit. On any finite length of \(k\) unrestricted steps, the sum of expected squared integer jumps is at most \(N^2 v(x)\), \(v(x)=1-x^2\), by the martingale identity. For any \(\lambda>0\) the entropy of an integer jump is at most \(\lambda E J^2+\log\sum_j e^{-\lambda j^2}\). This bounds the total normalized entropy from above by
\[
             \lambda v(x)+(k/N^2)\log\sum_j e^{-\lambda j^2}
                    +N^{-2}\log2 .
\]
For \(0<v(x)\le e^{-1}\) take \(\lambda=\log(1/v(x))\), giving the uniform spatial boundary modulus \(v\log(1/v)+C_S v+N^{-2}\log2\) on \(\tau\le S\). The values are nonnegative, and uniform spatial Lipschitz bounds on strictly interior compacts follow from concavity and boundedness. Also \(e_{m+k}^N-e_m^N\ge0\) by waiting \(k\) deterministic steps. Its upper bound is just the maximum entropy of \(k\) unrestricted steps, since the expected continuation value \(e_m^N\) at any martingale state after them is no greater than \(e_m^N(x)\), by Jensen. Thus its normalized upper bound is \(\lambda+(k/N^2)\log\sum_j e^{-\lambda j^2}\). Taking \(\lambda=\sqrt{k/N^2}\) for small \(k/N^2>0\) gives a vanishing time modulus. Grid interpolation and the \(N^{-2}\) endpoint error are harmless. Subsequence limits are continuous, spatially concave and have the boundary and initial values of (1).

Write
\[
 K(z)=
 \begin{cases}
       1/\sum_j e^{zj^2/2}, & z<0,\\
       0, & z\ge0 .
 \end{cases}
\]
This is continuous nonincreasing. The proper continuous viscosity formulation of (1) is
\[
                         K(U_{xx})-e^{-U_\tau}=0 .
 \tag{4}
\]
For completeness the local test argument for (3) is as follows. At an interior strict local upper touch by a smooth \(\phi\) of a limit, take maximizing grid points of \(e_m^N/N^2-\phi\) in a small spacetime neighborhood. Denote their values of that difference by \(M_N\), their time by \(\tau\), and the previous grid time by \(\tau^-=\tau-1/N^2\). If \(\phi_{xx}<0\) at contact, choose the dual multiplier \(-N^2\phi_x(\tau^-,x)\) in (3). For a local displacement \(j/N\), the resulting exponent after subtracting \(N^2[M_N+\phi(\tau^-,x)]\) is bounded above by the tangent-subtracted increment of \(N^2\phi\), with a Gaussian summable bound \(e^{-c j^2}\). For distant displacements use concavity of \(e_{m-1}^N\): the normalized previous value at \(x\) is within \(o(1)\) of \(M_N+\phi(\tau^-,x)\) by the time modulus. At a fixed small distance on either side its corresponding tangent-subtracted value is at most \(-c\) by strict local curvature of the upper test. Secant slopes then extrapolate a negative linear bound on each remaining side of the interval. In the scaled sum this is exponentially small, and also implies a bound \(e^{-c' j^2}\) since \(|j|\le2N\). For each fixed \(j\), Taylor expansion gives the upper exponent \(\phi_{xx}j^2/2+o(1)\). Dividing the Bellman comparison by its unit scaled step gives \(\phi_\tau\le F(-\phi_{xx})\), by dominated summation. If \(\phi_{xx}\ge0\) the subsolution inequality of (4) is automatic.

For a lower touch, in the primal Bellman formula use any mean-zero symmetric law on the jumps \(|j|\le R\), with weights proportional to \(\exp(\phi_{xx}j^2/2)\). These jumps are all available at an interior contact for large \(N\). The previous lower test, Taylor expansion and cancellation of the linear term give \(\phi_\tau\ge\log\sum_{|j|\le R}\exp(\phi_{xx}j^2/2)\). Send \(R\to\infty\), obtaining precisely the supersolution inequality of (4), including when its right-hand-side lower bound diverges for nonnegative second derivative.

Comparison for bounded continuous sub- and supersolutions with the ordered time-zero and spatial boundary data follows by the usual doubled-variable maximum lemma (see [Crandall–Ishii–Lions, Theorem 3.2](https://arxiv.org/abs/math/9207212)). To spell out the sign in this singular setting, double both time and space and impose a strictly increasing time penalty so that the two temporal derivatives satisfy \(\alpha>\beta\); a penalty blowing up at a later time keeps the positive maximum away from that endpoint. The synchronized spatial vector in the matrix inequality gives \(X\le Y\) for the two spatial Hessians. Then
\[
               e^{-\beta}\le K(Y)\le K(X)\le e^{-\alpha}
\]
is impossible. This uses the continuous \(K\), including at zero; no a priori curvature bound on viscosity solutions is used. Standard boundary localization follows from continuity with the ordered data. Hence the entire interpolant sequence converges to the unique viscosity solution.

## 2. Interior regularity and two explicit barriers

There is a direct construction of this solution that gives the regularity required for the optimizer limit. Write \(A=U_\tau\), and put
\[
             b(A)=\tfrac12 a(F^{-1}(A)),\qquad A>0,\qquad b(0)=0.
\]
This is smooth increasing on \((0,\infty)\), as the derivative of the log partition in the curvature variable is increasing. There are positive absolute constants such that
\[
                       b(A)\asymp e^{2A}-1,\quad A\ge0 .
 \tag{5}
\]
At \(w\to\infty\), the terms \(0,\pm1\) give \(F(w)\sim 2e^{-w/2}\) and \(a(w)\sim2e^{-w/2}\). At \(w\downarrow0\), Gaussian Riemann sums give \(Q(w)\sim\sqrt{2\pi/w}\) and \(a(w)\sim1/w\). Continuity and positivity supply the bound between these regimes.

Consider the quasilinear equation
\[
                            A_\tau=b(A) A_{xx}.
 \tag{6}
\]
It has the following barriers with small \(c>0\) and large \(C>0\):
\[
 A^-(\tau,x)=\tfrac12\log(1+c(1-x^2)^2/\tau),
 \qquad
 A^+(\tau,x)=\tfrac12\log(1+C(1-x^2)/\tau).
 \tag{7}
\]
For the upper barrier put \(q=1-x^2\). Its time derivative is \(-Cq/[2\tau(\tau+Cq)]\), and its second spatial derivative is at most \(-C/(\tau+Cq)\). The lower bound in (5) gives the supersolution sign for large \(C\). For the lower barrier use \(q=(1-x^2)^2\). Both \(|q''|\) and \((q')^2/q\) are bounded in the interior. Its second spatial derivative is therefore bounded below by \(-C_0 c/(\tau+cq)\). The upper bound in (5), together with its time derivative \(-cq/[2\tau(\tau+cq)]\), gives the subsolution sign for small \(c\) (where the spatial derivative is nonnegative the sign is automatic). Adding a positive constant to the upper barrier preserves its sign because \(b\) increases and the upper barrier's second spatial derivative is negative.

To justify the infinite initial profile, for each large \(L\) solve (6) with boundary value \(1/L\) and smooth initial data between \(A^-(1/L,x)\) and \(1/L+A^+(1/L,x)\), and at least \(1/L\). These data can equal \(1/L\) near both endpoints: multiply the upper profile by a smooth cutoff there, choosing its support transition so close to the endpoints that the lower profile is at most \(1/L\) in the transition. For each fixed \(L\) the maximum principle bounds the solution in a compact positive interval, so this is an ordinary scalar uniformly parabolic quasilinear Dirichlet problem with smooth compatible data, to which classical existence applies. Compare it to the shifted-time subsolution and the shifted-time upper barrier plus \(1/L\). The comparison is just the scalar maximum principle on each bounded positive range (the lower barrier can be replaced by its maximum with \(1/L\)). Uniform interior bounds then make the approximating equations uniformly parabolic on every compact positive-time interior subcylinder. The interior [Krylov–Safonov estimate](https://www.mathnet.ru/eng/im1638) and Schauder estimates first give uniform Hölder bounds for \(A\), then uniform interior derivative bounds using the smoothness of \(b\) there. A diagonal limit gives a smooth interior solution \(A\) of (6) between (7), with \(A>0\), vanishing continuously at the spatial boundary for positive times, and \(A\to\infty\) uniformly on interior compacts as \(\tau\downarrow0\).

Set \(U(\tau,x)=\int_0^\tau A(s,x)\,ds\), convergent by the upper barrier. With \(w=F^{-1}(A)\), (6) gives \(w_\tau=-A_{xx}\), and the lower barrier forces \(w\to0\) locally uniformly at initial time. Integrating this identity against spatial test functions first from a positive lower time and then from zero proves \(U_{xx}=-w\) as distributions, hence classically by continuity of \(w\). This proves (1) with \(U_{xx}<0\) in the interior. The upper barrier gives continuous zero boundary data for \(U\) by dominated convergence. The comparison already proved identifies this solution with the lattice value limit.

## 3. Stop the entropy comparison on compact interior cylinders

Write \(h_m(x)=N^2 U(m/N^2,x)\), and use the exact mean-\(x\) lattice entropy optimizer of weight \(h_m\) as a reference for the step with \(m\) unrestricted steps remaining after it. On each fixed compact positive remaining-time spatial interior cylinder, uniformly in \(x,m\),
\[
 \mathcal T_N^{\rm raw}h_m(x)-h_{m+1}(x)=o(1),\qquad
 E_{\rm ref}J^2=a(-U_{xx}(m/N^2,x))+o(1),\qquad
 E_{\rm ref}e^{cJ^2}\le C .
 \tag{8}
\]
Here \(J=N(Y-x)\). Indeed first use the tangent-canceling tilt \(-N^2 U_x\). For each integer \(j\) the resulting exponent tends uniformly to \(U_{xx}j^2/2\) by smoothness; on a local fixed interval the curvature is uniformly strictly negative. Outside that interval global concavity gives a negative linear bound in spatial displacement by extrapolation of the interior tangent gap. Since \(|j|\le2N\), this gives a uniform Gaussian bound in \(j\) even in the tail. For an additional tilt \(e^{bj}\) with bounded \(b\), dominated summation then gives the matching Gaussian-on-the-integers moments. The limiting tilted mean has its unique zero at \(b=0\), uniformly when the strictly negative curvature ranges on a compact set, so the actual centering adjustment is \(o(1)\). This proves the entropy and variance statements in (8) by (1) and gives the exponential moment. No boundary-uniform smoothness or variance estimate is asserted.

Fix a spatial interior threshold \(1-\zeta\) and a positive remaining-time threshold, and stop the optimizing chain on its first exit from those conditions. At a step before this stop, the exact entropy-relative-entropy identity from the base proof compares true and reference transitions exactly; summing telescopes the difference \(e_m^N-h_m\) at the start and at the random stop. The uniform **global** value convergence of §1 bounds both such differences by \(o(N^2)\), even if the last step overshoots the spatial compact. By (8), the sum of local residuals is also \(o(N^2)\), since the number of steps is \(O(N^2)\). Thus the expected aggregate conditional relative entropy up to the stop is \(o(N^2)\).

The uniform exponential moment in (8) compares conditional \(J^2\) moments by \(C(\sqrt D+D)\) at one step, where \(D\) is that conditional relative entropy; a fixed exponential tilt on the tail gives \(E[J^2\mathbf1_{\{|J|>\epsilon N\}}]\le C(D+e^{-c\epsilon^2N^2})\). Divide by \(N^2\), sum, and use the relative entropy estimate and Cauchy–Schwarz. This is the expected Lindeberg bound and the bracket approximation by the sum of \(a(-U_{xx}(m/N^2,x))/N^2\). On the original running time this sum is the integral with rate \(\theta\,a(-U_{xx}(\theta(1-t),x))\) before the stop. The bounded-martingale tightness and smooth test expansion of the base proof now give convergence to the solution of (2) stopped at the same fixed threshold. More explicitly use tests supported in the open spatial compact; overshoots vanish by Lindeberg, so any limit stays in its closure and a bounded martingale at an extreme point stays there. Locally smooth interior coefficients give uniqueness of the stopped diffusion.

The spatial stop can be removed without classifying how the critical diffusion first hits its actual boundary. At an exit with \(1-|X|\le\zeta\), the signed distance to the nearer endpoint is a nonnegative martingale and has current value at most \(\zeta\). The conditional maximal inequality bounds its probability of ever exceeding \(\sqrt\zeta\) afterwards by \(\sqrt\zeta\). Thus replacing the process by its stopped path makes at most a vanishing uniform error in probability as \(\zeta\to0\), uniformly in the lattice. The same argument applies to the limiting bounded diffusion. It exists by interior localization and continuous absorption at a boundary; on any compact time interval before 1 the upper barrier makes the coefficient bounded, so the localized martingale extends continuously up to a boundary exit. This proves compact-time convergence to (2), with its absorbing convention.

By (5) and the lower barrier, on any spatial interior compact the variance in (2) is at least \(c/(1-t)\). The bounded diffusion has a limit at time 1 and finite total expected quadratic variation, so its limit cannot lie in the open interval. Hence \(X_1\in\{-1,1\}\) and the terminal Doob estimate of the base proof extends the convergence to the whole closed interval and to the linear interpolations.

Finally, to obtain continuity and the limits of the critical laws as \(\theta\) varies, choose for each prescribed \(\theta_j\) a sufficiently fine lattice approximation to its critical law, with \(T_j/N_j^2\) arbitrarily close to \(\theta_j\) and both \(N_j,T_j\) large. The just-proved critical theorem applies to these approximations if \(\theta_j\to\theta\in(0,\infty)\); the companion fine- and coarse-grid theorems apply if the ratio tends to \(0\) or \(\infty\), respectively. This proves the stated continuity and the endpoint limits without exchanging two unproved limits.