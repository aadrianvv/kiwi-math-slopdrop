# Exact critical Fujita lifespan outside a planar obstacle

Research draft, 17 December 2026. Complete proof, independently checked in this campaign. Literature screening is preliminary. No claim for damped waves, sign-changing data, time-dependent domains, or unbounded obstacles.

## Theorem and prior scope

Let \(\Omega\subset\mathbb R^2\) be the connected exterior of a nonempty compact obstacle with smooth boundary and nonempty interior. The obstacle need not be a disk, and no symmetry of \(\Omega\) or the data is assumed. Let \(h>0\) be the exterior harmonic function with zero Dirichlet boundary data and \(h(x)=\log|x|+O(1)\) at infinity, normalized with coefficient one (e.g. \(h=\log|x|\) outside the unit disk). Let \(S_t=e^{t\Delta_\Omega}\) be the zero-Dirichlet heat semigroup. Fix a nonzero \(0\le f\in C_c^\infty(\Omega)\), put \(m=\int_\Omega hf\), and let \(T_\varepsilon\) denote the bounded classical solution's maximal existence time for
\[
 u_t=\Delta u+u^2,\qquad u|_{\partial\Omega}=0,\qquad u(0)=\varepsilon f.
\]
Write \(\kappa=(4\pi)^{-1}\). The following integral converges absolutely:
\[
 {\cal C}_{\Omega,f}=\int_0^\infty
 \left\{\frac{\int_\Omega h(S_t f)^2\,dx}{m^2}
       -\frac{\kappa}{(t+e)\log(t+e)}\right\}\,dt.
\]
Then the leading constant is
\[
 \lim_{\varepsilon\downarrow0}\varepsilon\log\log T_\varepsilon
    =\frac{4\pi}{m},
\]
and, more sharply, there is a full additive correction on the double-log clock:
\[
 \boxed{\quad \log\log T_\varepsilon
   = \frac{4\pi}{\varepsilon m}-4\pi{\cal C}_{\Omega,f}+o(1).\quad}
\]
Equivalently \(\log T_\varepsilon\sim \exp(-4\pi{\cal C}_{\Omega,f})\exp(4\pi/(\varepsilon m))\). This is an equivalent for \(\log T_\varepsilon\), **not** an equivalent for \(T_\varepsilon\) obtained by exponentiating a relative error.

Ikeda–Sobajima, [arXiv:1711.00994](https://arxiv.org/abs/1711.00994), JMAA 470 (2019), Theorem 1.1 at \(\tau=0,\zeta=0,\lambda=1,p=2\), proves the upper bound \(\exp\exp(C/\varepsilon)\) on the exterior of the unit disk by a logarithmic test-function clock. Ikeda–Sobajima–Taniguchi–Wakasugi, [Calc. Var. 63, 240 (2024), DOI 10.1007/s00526-024-02847-w](https://link.springer.com/article/10.1007/s00526-024-02847-w), introduction (1.7)–(1.10), gives the matching parabolic double-exponential order via a supersolution; the explicitly open limit in their Remark 1.2 concerns the **damped wave** equation and is not solved here. Pinsky, JDE 246 (2009), [DOI link via publisher](https://www.sciencedirect.com/science/article/pii/S0022039608003410), is earlier critical-exponent context, not a phase formula. A targeted primary-source search for exact coefficient/limit and phase in the critical two-dimensional exterior parabolic problem (explicit \(4\pi\), harmonic mass, double logs, post-2024 preprints), plus the two comparison GitHub collections, did not find either stronger statement. This is a bounded search, not proof of priority.

Only the sharp linear kernel from Uchiyama is imported quantitatively. The scale integration in §4 is adapted from 2017 Lemma 2.2, but is proved here with a moving restart time and general \(h\).

## 1. Linear inputs

Use Brownian generator \(\Delta\), so its free density is \(G_t(x)=(4\pi t)^{-1}e^{-|x|^2/(4t)}\). Write \(K_t\) for the kernel killed at the obstacle. It is positive, symmetric, and bounded by \(G_t(x-y)\). Positivity and the boundary Hopf lemma give \(h\asymp\operatorname{dist}(x,\partial\Omega)\) in a fixed collar. The standard exterior harmonic expansion is \(h(x)=\log |x|+c_\Omega+O(|x|^{-1})\) and \(|\nabla h(x)|=O(|x|^{-1})\) outside a large ball: subtract \(\log|x|\) there, then invert in a circle and remove the bounded harmonic singularity. For Brownian motion stopped on the obstacle, \(h\) is preserved in expectation. Indeed, first stop in a big ball, use harmonicity, and then let the ball grow: for a fixed time horizon, the supremum of \(C+\log(2+|B_t|)\) is integrable. Thus \(S_t h=h\), and symmetry gives \(\int h S_t g=\int hg\) for nonnegative \(g\) with finite weighted integral.

For all \(t\ge1\),
\[
 \|S_t g\|_\infty\le \frac{C}{(2+t)\log(2+t)}\int h|g|. \tag{1}
\]
For completeness, write \(\sigma\) for the obstacle hitting time. First \(P_y(\sigma>1)\le C h(y)\) uniformly: the survival function at time 1 is bounded, vanishes on the smooth boundary, and has bounded gradient in a fixed compact collar by parabolic boundary regularity; away from the collar \(h\) is bounded below. For large \(t\), when \(|y|\ge R=t^{1/4}\), use \(h(y)\gtrsim\log t\). Otherwise the probability to exit the ball of radius \(R\) before the obstacle is \(\le h(y)/\min_{|z|=R}h(z)\), by optional stopping in the bounded punctured ball. The remaining survival event, with no ball exit, has probability \(\le C h(y)e^{-c(t-1)/R^2}\): condition at time 1 and use a fixed chance of leaving the ball during each subsequent interval of duration \(R^2\), uniformly in the initial point in the ball. Consequently \(P_y(\sigma>t)\le Ch(y)/\log t\) for large \(t\). Apply the kernel semigroup identity at time \(t/2\), the bound \(K_{t/2}\le G_{t/2}\le C/t\) in one factor, and integrate the other to get (1). Bounded \(t\in[1,t_0]\) can be treated by kernel splitting and the same collar argument at time \(1/2\).

Finally use [K. Uchiyama, arXiv:1603.03902v2](https://arxiv.org/abs/1603.03902), Theorem 3 and its subsequent smooth-boundary qualification (J. Theor. Probab. 31 (2018), 1380–1410, DOI 10.1007/s10959-017-0758-0). In standard Brownian clock the density is \(4h(y)h(z)(\log t)^{-2}p_t^{(2)}(z-y)\), with relative error \(O_M(\log\log t/\log t)\) and exponentially small additive terms supported on a fixed bounded set. Our clock is standard Brownian time \(2t\). Uniformly for \(h(y),h(z)\ge1\) and \(|y|\vee|z|\le 2\sqrt t\), this gives
\[
 K_t(y,z)=\frac{4h(y)h(z)}{(\log t)^2}G_t(z-y)
          \left[1+O\!\left(\frac{\log\log t}{\log t}\right)\right]. \tag{2}
\]
Here the coefficient-one harmonic function in the theorem is our \(h\). The additive terms are absorbed since the leading term on this restricted set is at least \(c/[t(\log t)^2]\); \(\log(2t)\) can be changed to \(\log t\) within the stated relative error. No uniformity as the kernel points approach the obstacle is needed in (2), and the parabolic range constant is fixed.

## 2. Bootstrap up to a growing mass

Set \(L(t)=\log(2+t)\), \(a(t)=[(2+t)L(t)]^{-1}\), \(M(t)=\int h u(t)\). There is a nonnegative smooth \(q\) equal to zero on a fixed neighborhood of the obstacle and to \(|x|^2\) outside a fixed large ball, with \(|\Delta q|\le C\), \(|\nabla q|^2\le C(1+q)\), and \(|\nabla h\cdot\nabla q|\le C h\). For example take \(q=(\chi(x)|x|)^2\) with smooth radial cutoff \(\chi\) zero on a ball containing the obstacle and one outside a larger ball. The last bound is trivial where \(\chi=0\), uses \(h>0\) on the compact cutoff annulus, and uses the exterior expansion elsewhere. Put \(\psi=1+q\asymp1+|x|^2\) and \(B(t)=\int h\psi u(t)\). The moment equations are
\[
 M'=\int h u^2,\qquad B'\le C M+\|u\|_\infty B. \tag{3}
\]
For the first one use Duhamel and \(S_t h=h\); the second follows by testing \(u_t\) with \(h\psi\) and \(\Delta(h\psi)\le Ch\). Standard local existence and the \(L^\infty\) blow-up alternative follow by Picard iteration in \(C_0(\Omega)\) and semigroup contractivity. On any closed finite subinterval before blowup the comparison \(u(t)\le \varepsilon e^{Ut}S_t f\), where \(U\) bounds the solution there, gives Gaussian spatial tails. This justifies weighted integrals, differentiations with cutoffs at infinity, and the zero boundary terms since both \(u\) and \(h\psi\) vanish there.

There are constants \(A,C_B\) depending only on the fixed \(\Omega,f\), and a sufficiently small fixed \(\delta>0\), such that, for all sufficiently small \(\varepsilon\), up to the **first** time with \(M(t)=\delta\sqrt{L(t)}\) or up to the end of the solution if it has no such time yet, one has
\[
 \|u(t)\|_\infty\le A a(t)M(t),\qquad B(t)\le C_B(2+t)M(t). \tag{4}
\]
For \(t\le2\), ODE comparison gives \(\|u(t)\|_\infty\le 2\varepsilon\|f\|_\infty\) after decreasing the data range. Since \(M(t)\ge\varepsilon m\), choose \(A\) so (4)'s first bound is strict there. For \(t\ge2\), restart Duhamel at \(t/2\), use (1) on its linear term and \(L^\infty\) contractivity on the recent Duhamel integral. At a putative first exit of the bound, the earlier values give
\[
 \|u(t)\|_\infty\le C_0a(t)M(t)+ A^2M(t)^2\int_{t/2}^t a(s)^2\,ds
 \le a(t)M(t)\left[C_0+C_1 A^2\frac{M(t)}{L(t)}\right].
\]
The integral bound uses \(a(s)\le C a(t)\) on the half-interval, not merely a uniform crude constant. First take \(A>2C_0\), then take \(\delta\) so \(C_1 A^2\delta/\sqrt{\log 2}\le A/4\). This gives a strict improvement and precludes that exit. For the second estimate, (3) and \(M'\ge0\) give \((B/M)'\le C + A a(t)M(t)(B/M)\). The function \(C_B(2+t)\) is an upper barrier for \(C_B\) large because \(A a(t)M(t)(2+t)\le A\delta/\sqrt{\log 2}\) can also be made \(<1/2\). The initial ratio is fixed. These constants are uniform even as the hypothesis \(M(t)\le\delta\sqrt{L(t)}\) permits \(M(t)\to\infty\) at large times.

## 3. Quantitative reaction rate and integrable error

Uniformly at sufficiently large times covered by (4),
\[
 \frac{M'(t)}{M(t)^2}=\frac{\kappa}{t\log t}
 \left[1+O\!\left(\frac{\log\log t}{\sqrt{\log t}}\right)\right]. \tag{5}
\]
Proof: abbreviate \(\ell=\log t\), \(r=t/\ell^4\), \(D_t=\{y\in\Omega: |y|\le\sqrt t/\ell,\ h(y)\ge1\}\), \(v=u(r)\mathbf 1_{D_t}\), and \(m_v=\int h v\). The discarded far spatial mass is \(O(M(r)\ell^{-2})\): use \(B(r)\le C(2+r)M(r)\) divided by the squared cutoff \(t/\ell^2\). The part \(h<1\) is contained in a fixed bounded set, and costs \(O(a(r)M(r))\) by (4). Since \(M'\le \|u\|_\infty M\), (4) also gives
\[
  0\le M(t)-M(r)\le A M(t)^2\int_r^t a(s)\,ds
       \le C M(t)^2\frac{\log\ell}{\ell}.
\]
In this application \(M(t)=O(\sqrt\ell)\). In consequence,
\[
 m_v=M(t)\!\left[1+O\!\left(\frac{\log\ell}{\sqrt\ell}\right)\right].
\]
Let \(w=S_{t-r}v\). By positivity and Duhamel, \(0\le w\le u(t)\) and \(\int h w=m_v\). No nonlinear \(L^\infty\) approximation of \(u-w\) is required:
\[
 0\le M'(t)-\int h w^2
   \le 2\|u(t)\|_\infty\left(M(t)-m_v\right)
   \le C\frac{M(t)^2}{t\ell}\frac{\log\ell}{\sqrt\ell}. \tag{6}
\]
By symmetry and the semigroup law,
\[
 \int w^2=\iint v(y)K_{2(t-r)}(y,z)v(z)\,dy\,dz
     =\frac{m_v^2}{2\pi t\ell^2}
         \left[1+O\!\left(\frac{\log\ell}{\ell}\right)\right]. \tag{7}
\]
Indeed, both integration variables are in \(D_t\), so the kernel hypothesis (2) uses its fixed parabolic range constant (not a growing one), and \(G_{2(t-r)}(z-y)=(8\pi t)^{-1}[1+O(\ell^{-2})]\) uniformly. Replace \(\log(2(t-r))\) by \(\ell\) at relative error \(O(\ell^{-1})\).

To replace \(h\) in \(\int h w^2\) by \(\ell/2\), use the annulus \(\sqrt t/\ell\le|x|\le\sqrt t\,\ell\). On it \(|h-\ell/2|\le C\log\ell\). Inside the inner radius the error is bounded by \(C\ell\, (t/\ell^2)\|u(t)\|_\infty^2\le C M(t)^2/(t\ell^3)\). Outside the outer radius, \(|h-\ell/2|\le C h\) and the error is bounded by \(C\|u(t)\|_\infty B(t)/(t\ell^2)\le C M(t)^2/(t\ell^3)\). For the middle annulus, apply (7) to the error \(C\log\ell\int w^2\). Equations (6) and (7) now give (5). In particular the absolute difference from \(\kappa/((t+e)\log(t+e))\) is bounded in this whole moving regime by
\[
 C\,\frac{\log\log t}{t(\log t)^{3/2}}, \tag{8}
\]
which is genuinely integrable at infinity. A uniform relative \(o(1)\) in (5) without (8) would not suffice for the constant \({\cal C}_{\Omega,f}\).

For the linear orbit \(z(t)=S_t f\), the same estimates prove
\[
 \frac{\int h z(t)^2}{m^2}
  =\frac{\kappa}{t\log t}\left[1+O\!\left(\frac{\log\log t}{\log t}\right)\right].
\]
To see this directly, (1) gives \(\|z(t)\|_\infty\le Ca(t)m\) for large \(t\) and \(B_z(t)\le B_z(0)+Cmt\) follows from \(\Delta(h\psi)\le Ch\). The entire mass is \(m\), so for \(v=z(r)\mathbf1_{D_t}\) the loss is \(O(m\ell^{-2})\), and the comparison with \(w\) follows by the same calculation with no aging loss. This proves absolute convergence of the defining phase integral; time zero is harmless since \(f\) is bounded and \(\int h S_t f=m\).

## 4. General scale test for the final time

Here the argument does not assume the previous bootstrap or any bound on the solution after the restart. Suppose at some restart time a nonnegative datum \(g\) has \(\int_{q\le R_1/2} h g\ge b>0\), where \(R_1\ge e^2\). Write \(T'\) for the remaining lifespan. If \(T'>R_1\), then
\[
 \log\log T'-\log\log R_1\le C/b. \tag{9}
\]
Otherwise no estimate is needed. This is uniform in \(g,R_1\), with \(C\) depending only on the spatial cutoff and the domain.

Indeed write \(s\) for time since restart, \(P_R=\{(x,s):s\ge0,\ q(x)+s<R\}\), take a smooth nonincreasing \(\eta:[0,\infty)\to[0,1]\) equal to one on \([0,1/2]\) and zero on \([1,\infty)\), and put \(\phi_R=\eta((q+s)/R)^4\), \(\phi_R^*=\mathbf1_{q+s\ge R/2}\phi_R\). From the cutoff bounds in §2, differentiation gives
\[
 |(\partial_s+\Delta)(h\phi_R)|\le C h R^{-1}(\phi_R^*)^{1/2}.
\]
The second spatial term has \(|\nabla q|^2/R^2\le C/R\) on its support; the cross term uses \(|\nabla h\cdot\nabla q|\le Ch\). The fourth power ensures that first and second derivatives are bounded by a constant times \(\eta^2\), and vanish below \(1/2\). For every \(R_1\le R<T'\) the weak test identity and Cauchy–Schwarz therefore give
\[
 b+\int hu^2\phi_R\le C \sqrt{\log R}\left(\int h u^2\phi_R^*\right)^{1/2};
\]
the integrals are over post-restart spacetime and we used \(\int_{P_R}h\,dx\,ds\le C R^2\log R\). Put \(y(R)=\int h u^2\phi_R^*\), \(Y(R)=\int_0^R y(r)\,dr/r\). Interchanging integrals gives \(Y(R)\le(\log2)\int h u^2\phi_R\): for fixed \(q+s=z>0\), the nonzero range with \(r\le R\) is within \([z,2z]\) and \(\eta(z/r)^4\le\eta(z/R)^4\). The case \(z=0\) contributes zero. Thus
\[
 (b+Y/\log2)^2\le C R\log R\,Y'(R)
\]
for a.e. \(R\in(R_1,T')\). Integrate the derivative of \(-1/(b+Y/\log2)\) to obtain (9). The weak test is valid up to the smooth Dirichlet boundary since \(u\) and \(h\phi_R\) vanish there, and at \(s=R\) the test is zero by construction.

## 5. Finish and control the error on the actual blowup clock

Let \(\tau_\varepsilon\) be the first time \(M(t)=\delta\sqrt{L(t)}\), where the preceding proof fixes \(\delta\) once and for all. This time exists strictly before blowup. In fact (4) excludes finite blowup before or at the possible first crossing, by the continuation alternative. If there is no crossing and the solution is global, (5) makes \(-d(1/M)/dt\ge \kappa/(2t\log t)\) for all sufficiently large times, impossible because the integral diverges. Also \(\tau_\varepsilon\to\infty\) as \(\varepsilon\downarrow0\): ODE comparison on every fixed time interval gives \(u\le \varepsilon e^{C\varepsilon t}S_t f\) for sufficiently small data, so \(M=O(\varepsilon)\) there. Thus \(M(\tau_\varepsilon)=\delta\sqrt{L(\tau_\varepsilon)}\to\infty\).

At the crossing, choose \(R_1=C_\Omega(2+\tau_\varepsilon)\) with a large fixed constant (which may depend on \(C_B\)). The bound on \(B\) and Markov's inequality give \(\int_{q\le R_1/2} h u(\tau_\varepsilon)\ge M(\tau_\varepsilon)/2\). Apply (9) with this \(b\). If the remaining lifespan \(T'\) is \(\le R_1\), then \(T_\varepsilon\le\tau_\varepsilon+R_1\), whose double-log difference from \(\tau_\varepsilon\) tends to zero. If \(T'>R_1\), use (9) and \(T_\varepsilon=\tau_\varepsilon+T'\le2T'\). Also \(\log\log R_1-\log\log \tau_\varepsilon=o(1)\). These inequalities give in either case
\[
 0\le\log\log T_\varepsilon-\log\log \tau_\varepsilon=o(1). \tag{10}
\]
In particular a fixed stopping mass would suffice for the leading \(\varepsilon\log\log T_\varepsilon\) constant (with an \(O(1)\) terminal interval), but not for the additive phase. The diverging permitted mass in (4) is what makes (10) an \(o(1)\) result.

For each fixed \(t\), the bounded-solution comparison \(S_t f\le u(t)/\varepsilon\le e^{C\varepsilon t}S_t f\) on any fixed compact time interval implies
\[
 \frac{M'(t)}{M(t)^2}\longrightarrow\frac{\int h(S_t f)^2}{m^2}.
\]
On a fixed bounded interval the left side is uniformly bounded, also from (4) and \(M'\le \|u\|_\infty M\). On the moving rest of \([0,\tau_\varepsilon]\) the **difference** from \(\kappa/((t+e)\log(t+e))\) has the fixed integrable majorant (8). Extend the difference by zero beyond \(\tau_\varepsilon\). Dominated convergence on \([0,\infty)\) yields convergence of its integral to \({\cal C}_{\Omega,f}\) with error \(o(1)\), not just an \(O(1)\) bound. Integrating \((1/M)'=-M'/M^2\) and recalling \(\log\log e=0\) now gives
\[
 \frac1{\varepsilon m}-\frac1{M(\tau_\varepsilon)}
  =\kappa\log\log(e+\tau_\varepsilon)+{\cal C}_{\Omega,f}+o(1).
\]
Since \(M(\tau_\varepsilon)\to\infty\), this proves the claimed phase by (10), and the leading limit follows.

## Notes for independent review

- The Brownian convention and factor 2 in the semigroup square are independent. In our generator convention \(\int G_t^2=(8\pi t)^{-1}\); combining \(2M/\log t\) for the diffusive profile and \(h\sim(\log t)/2\) gives the same \(\kappa=1/(4\pi)\).
- The time-dependent split at \(t/(\log t)^4\) is used only with monotone \(M\), weighted second moment, and time-\(t\) smallness bound; it does not assume the mass lies under a fixed cap. The integrable remainder (8) follows from \(M(t)=O(\sqrt{\log t})\). Allowing \(O(\log t)\) instead would invalidate this proof of the phase.
- The near-boundary inputs to (2) are removed on the **old** time slice, where the \(L^\infty\) bound multiplies a fixed finite volume. No part of the proof uses a heat-kernel asymptotic uniformly at two boundary points.
- The final lifespan test is restart-uniform and uses only weighted mass in a spatial ball at time \(\tau_\varepsilon\); the post-restart solution is never assumed to stay under the old cap.
