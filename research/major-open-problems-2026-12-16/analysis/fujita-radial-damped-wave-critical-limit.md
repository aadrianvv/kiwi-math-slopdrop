# Exact critical lifespan limit for the radial damped wave outside the disk

Research draft, 17 December 2026. **Independently proof-checked. Literature screening is preliminary.** This is the \(p=2\) branch of the limit asked in Ikeda–Sobajima–Taniguchi–Wakasugi, [Calc. Var. 63, 240 (2024), Remark 1.2](https://link.springer.com/article/10.1007/s00526-024-02847-w) (preprint [2305.05124](https://arxiv.org/abs/2305.05124)). Their subcritical range \(1<p<2\), nonradial data, other obstacles, signed initial velocities, and nonzero initial displacements are not covered. No phase correction is needed for this proof.

Let \(\Omega=\{x\in\mathbb R^2:|x|>1\}\), \(h(x)=\log|x|\). Let \(g\ge0\), \(g\not\equiv0\), be radial with \(g\in L^2(\Omega)\cap L^1((1+h)\,dx)\), exactly the positive data class in their Corollary 1.3. Consider the unique radial energy solution
\[
 u_{tt}-\Delta u+u_t=u^2,\quad u|_{\partial\Omega}=0,\quad
 (u(0),u_t(0))=(0,\varepsilon g).
\]
Its maximal lifespan \(T_\varepsilon\) obeys
\[
 \boxed{\quad\lim_{\varepsilon\downarrow0}\varepsilon\log\log T_\varepsilon
       =\frac{4\pi}{\int_\Omega h g}.\quad} \tag{D0}
\]
Equivalently, writing \(a_{24}(t)=[(1+t)(1+\log(1+t))]^{-1}\) as in that paper, the limit of \(\varepsilon\int_0^{T_\varepsilon}a_{24}(t)\,dt\) is the same, since the antiderivative is \(\log(1+\log(1+T_\varepsilon))\). Corollary 1.3 bounds its liminf and limsup by finite positive constants; Remark 1.2 explicitly leaves convergence open. Ikeda–Sobajima [arXiv:1711.00994](https://arxiv.org/abs/1711.00994), Theorem 1.1 at \(\tau=1,p=2\), gives the earlier coarse double-exponential upper bound. The parabolic exact constant for a different equation is not used as a nonlinear input here. The linear heat kernel input is Uchiyama [arXiv:1603.03902v2](https://arxiv.org/abs/1603.03902), Theorem 3, as in the companion [fujita-planar-exterior-exact-lifespan.md](fujita-planar-exterior-exact-lifespan.md).

## 1. Positivity, mass identities, and an operator diffusion estimate

Write \(P_t=e^{-tA}\), where \(A=-\Delta_\Omega\) is the nonnegative Dirichlet Laplacian, and \(S(t)\) for the radial damped wave solution operator from **initial velocity**, with displacement zero. Then
\[
 \tag{D1}
 0\le S(t)f,\quad \|S(t)f\|_\infty\le(1-e^{-t})\|f\|_\infty\quad(f\ge0).
\]
Here is a direct proof, specific to this radial problem; see also Proposition 3.2 and Lemma 3.3 of Ikeda–Sobajima–Taniguchi–Wakasugi for related positivity and weighted estimates. For the linear forced equation with zero displacement, set \(w=e^{t/2}\sqrt r\,u(t,r)\), \(r>1\). The transformed problem is
\[
 w_{tt}-w_{rr}=\left(\tfrac14+\tfrac1{4r^2}\right)w+e^{t/2}\sqrt r\,F,\qquad w(t,1)=0.
\]
The free one-dimensional Dirichlet velocity/forcing kernel on the half-line is nonnegative, by the difference of the direct and reflected characteristic intervals. Its Picard iterations on each finite propagation cone preserve nonnegativity for nonnegative initial velocity and forcing because the potential is nonnegative. Nonnegative boundary data are also allowed in this comparison: for the free half-line wave add the retarded boundary value \(b(t-(r-1))\mathbf1_{t\ge r-1}\), again nonnegative. For \(0\le f\le C\), compare the original equation with the spatially constant \(C(1-e^{-t})\), whose boundary value is nonnegative and whose initial velocity is \(C\). The transformed difference has nonnegative velocity and boundary trace, proving (D1). For smooth compact data these statements use only the d'Alembert formula with reflection. They extend to \(L^2_{\mathrm{rad}}\) by approximation: the spectral formula below bounds \(S(t):L^2_{\mathrm{rad}}\to H^1_{\mathrm{rad}}\) on bounded time intervals, and \(H^1_{\mathrm{rad}}(\Omega)\hookrightarrow L^\infty\) follows from the one-dimensional embedding on \(r>1\) (the physical radial measure \(2\pi r\,dr\) dominates a constant multiple of \(dr\)). Bounded approximants can preserve \(0\le f\le C\) when the sup assertion is used. Positivity also gives \(|S(t)f|\le S(t)|f|\).

For nonnegative compact velocity \(f\), including weak \(L^2\) data, finite propagation and testing against the harmonic \(h\) give
\[
 \int h S(t)f=(1-e^{-t})\int h f. \tag{D2}
\]
Indeed the weighted integral solves \(J''+J'=0\), \(J(0)=0,\ J'(0)=\int hf\). Both the solution and the harmonic test vanish on the obstacle; spatial localization can be placed beyond the finite support on the time interval under consideration. For general nonnegative \(f\in L^2_{\mathrm{rad}}\cap L^1(h\,dx)\) use monotone bounded compact truncations, approximation in \(L^2\), positivity, and monotone convergence in the weighted integral. In particular comparisons based on (D1)–(D2) do not require weighted absolute bounds on \(u_t\) for noncompact initial data.

Let \(a(t)=[(2+t)\log(2+t)]^{-1}\). The precise operator estimate needed here is, for \(t\ge1\) and radial \(f\in L^2\cap L^1(h\,dx)\) of either sign,
\[
 \|[S(t)-P_t]f\|_\infty
 \le C\frac{a(t)}t\,\|f\|_{1,h}+C e^{-c t}\|f\|_2 \tag{D3}
\]
where \(\|f\|_{1,h}=\int h|f|\).
For the killed heat kernel \(K_t\), the semigroup and \(P_y(\sigma>t)\le C h(y)/\log(2+t)\) give, for \(t\ge1\),
\[
 K_t(y,z)\le \frac{C h(y)h(z)}{t[\log(2+t)]^2}.
\]
For large \(t\), split in three pieces of size \(t/3\), bound the middle factor by \(C/t\), and integrate the two end factors to get the respective survival probabilities. At bounded times away from zero the same argument uses the smooth boundary collar bound at any fixed positive time. This survival estimate follows by the Brownian harmonic stopping argument in §1 of the companion, and also gives \(\|P_t f\|_\infty\le C a(t)\|f\|_{1,h}\). By symmetry and the semigroup-square identity the double survival estimate gives \(\|P_t f\|_2\le C [\sqrt t\log(2+t)]^{-1}\|f\|_{1,h}\). We also have \(\|P_t\|_{2\to\infty}\le C/\sqrt t\) from domination by the free heat kernel. Constant multiples of the time in these three estimates at \(t\ge1\) can be used after changing constants, by the same collar argument.

The velocity multiplier is \(S(t,\lambda)=e^{-t/2}\sinh(t\sqrt{1/4-\lambda})/\sqrt{1/4-\lambda}\), with its continuous or oscillatory interpretation when \(\lambda\ge1/4\). For \(0\le\lambda\le1/8\), set \(a_\lambda=(1-\sqrt{1-4\lambda})/2\), \(b_\lambda=1-a_\lambda\). We have \(a_\lambda-\lambda=O(\lambda^2)\ge0\), \(1/(b_\lambda-a_\lambda)=1+O(\lambda)\), and \(b_\lambda\) uniformly bounded away from zero. Expanding \((e^{-t a_\lambda}-e^{-t b_\lambda})/(b_\lambda-a_\lambda)\) therefore gives
\[
 |S(t,\lambda)-e^{-t\lambda}|\le C(\lambda+t\lambda^2)e^{-t\lambda}+C e^{-c_0t},
 \qquad
 \sup_{\lambda\le1/8}e^{t\lambda/2}|S(t,\lambda)-e^{-t\lambda}|\le C/t.
\]
The latter inequality uses \(b_\lambda-1/16>0\) in the second term. Factor the low-frequency difference as \(P_{t/4}L_t(A)P_{t/4}\) with \(\|L_t(A)\|_{2\to2}\le C/t\) by this inequality. The two heat smoothing bounds give the first part of (D3). On \(\lambda>1/8\), the exact spectral formula gives \((1+\lambda)^{1/2}|S(t,\lambda)-e^{-t\lambda}|\le Ce^{-ct}\): near the repeated characteristic root \(1/4\) use the bound \(t\) for the sine difference divided by the root spacing; for large \(\lambda\) use the inverse square-root factor. The corresponding \(L^2\to H^1\) estimate and radial embedding give the second part of (D3). The same high-frequency formula on bounded times, together with the bounded low-frequency part, proves the bounded-time \(S(t):L^2_{\rm rad}\to H^1_{\rm rad}\) norm used above.

The energy solution is given by \(u(t)=\varepsilon S(t)g+\int_0^t S(t-b)u(b)^2\,db\), and hence is nonnegative. Local existence, continuous dependence, and the energy blowup alternative are the standard ones used in 2024 Proposition 1.1; alternatively they follow here by local contraction since \(H^1_{\rm rad}\hookrightarrow L^\infty\) makes the source locally Lipschitz into \(L^2\). Bounded \(\|u\|_\infty\) on a bounded time interval prevents blowup in energy by the linear energy estimate and \(\|u^2\|_2\le\|u\|_\infty\|u\|_2\), with Grönwall.

Define the effective mass as the nonnegative expression
\[
 M(t)=\varepsilon m+\int_0^t\int h u(b)^2\,dx\,db,\qquad
             m=\int h g,\quad M'=\int h u^2,\quad \int h u(t)\le M(t). \tag{D4}
\]
For compact data (D2) applied to Duhamel gives the last bound, and \(M(t)=\int h(u+u_t)\). For arbitrary noncompact data use increasing nonnegative compact truncations and continuous dependence on every closed interval in the energy lifespan. Comparison for the quadratic source follows from (D1) and monotone Duhamel iteration starting at zero, or from the positive part of the Duhamel difference and a sup-norm Grönwall estimate. On each closed interval, the truncation solutions have bounded sup norms (by energy continuous dependence and radial embedding), and their \(\int h u\) are uniformly bounded by \(\varepsilon m+\int_0^t U(b)\int h u(b)\,db\), where \(U\) bounds their sup norms. Grönwall and monotone convergence then establish finiteness of both terms in (D4). No weighted derivative integrability is presumed.

## 2. A priori control through a fixed effective mass, and a uniform coarse lower bound

Let \(E(t)=\varepsilon\|g\|_2+M(t)\). There are absolute constants \(A_0,\delta_0>0\) (depending only on the disk) for which, until a first \(E(t)=\delta_0\),
\[
 U(t):=\|u(t)\|_\infty\le A_0 a(t) E(t). \tag{D5}
\]
Assume initially \(\varepsilon(\|g\|_2+m)\) small. On \(0\le t\le2\) use bounded-time \(L^2_{\rm rad}\to L^\infty\) for the linear term and (D1) for the nonlinear term to give \(U\le C\varepsilon\|g\|_2\) by scalar ODE comparison. For \(t\ge2\) split Duhamel at \(t/2\), and argue at a putative first exit of (D5). For \(b\le t/2\), (D3) and the ordinary heat bound control the linear and old nonlinear sup by
\[
 C a(t) E(t)+ Ce^{-c' t}\int_0^{t/2}\|u(b)^2\|_2\,db.
\]
The weighted old forcing integral is \(M(t/2)-\varepsilon m\); the initial high-frequency term \(\varepsilon e^{-ct}\|g\|_2\) was absorbed into the first bound. Positivity, \(h\) bounded below outside a fixed compact collar, and (D4) imply \(\|u\|_1\le C(M+U)\). It follows that
\(\|u(b)^2\|_2\le U(b)^{3/2}\|u(b)\|_1^{1/2}\le C_{A_0}a(b)^{3/2} E(t)^2\) for \(b\le t/2\). Its integral is \(O_{A_0}(E(t)^2)\). The recent part is at most \(\int_{t/2}^t U(b)^2\,db\le C A_0^2 a(t)E(t)^2/\log(2+t)\) by (D1). Choose \(A_0\) large first, then \(\delta_0\) small to absorb the quadratic contributions after dividing by \(a(t)E(t)\). This yields a strict improvement and proves (D5).

From \(E'=M'\le U M\le A_0 a(t)E^2\), (D5) and continuation, one obtains the uniform bound
\[
 \log\log(e+T_\varepsilon(g))\ge
             \frac{c_*}{\varepsilon(\|g\|_2+\int hg)} \tag{D6}
\]
for \(\varepsilon(\|g\|_2+\int hg)\) sufficiently small, with \(c_*>0\) independent of the particular nonnegative data. Indeed until \(\int_0^t a(b)\,db\le 1/(2A_0 E(0))\) we have \(E(t)\le2E(0)<\delta_0\), and \(\int_0^t a\le C[1+\log\log(e+t)]\). This is the norm dependence needed below; it also follows from the estimate in 2024 Proposition 4.6 by its bootstrap. We prove it directly to avoid relying on a choice of constants from that proposition.

## 3. Compact radial velocity: nonlinear diffusion and the exact rate

For now assume \(g\) is compactly supported radial nonnegative \(L^2\), with support allowed to meet the boundary in the \(L^2\) sense. Its weighted moments are finite, and finite propagation gives all weighted moments before each finite time. Since \(m>0\), \(\varepsilon\|g\|_2\le(\|g\|_2/m)M\), so (D5) implies \(U\le C_g a(t)M(t)\) until \(M\) first reaches a small fixed \(\delta\) (chosen depending on the fixed data). In this argument \(\delta\) need **not** tend to infinity or vary with time.

Define \(q,\psi=1+q\) as in the heat companion: \(q=0\) in a fixed collar, \(q=|x|^2\) far away, \(\psi\asymp1+|x|^2\), \(|\Delta q|\le C\), \(|\nabla q|^2\le C(1+q)\), and \(|\nabla h\cdot\nabla q|\le Ch\). Put \(J(t)=\int h\psi u(t)\). Testing the damped equation against this weight yields
\[
 J''+J'=\int \Delta(h\psi)u+\int h\psi u^2\le C M+U J,\qquad
          J(0)=0,\quad J'(0)=\varepsilon\int h\psi g .
\]
This is valid weakly with cutoffs outside the finite support; both test and solution satisfy zero boundary values. The scalar resolvent \(1-e^{-(t-b)}\) is nonnegative and at most one, so
\[
 J(t)\le C_g\varepsilon+C\int_0^t M+\int_0^t U(b)J(b)\,db .
\]
Using \(U\le C_g aM\), the barrier \(C_J(2+t)M(t)\) gives \(J(t)\le C_J(2+t)M(t)\): inserting it in the last integral up to a putative first exit has cost at most \(C_g C_J\delta\, t M(t)/\log2\), absorbed by decreasing \(\delta\) once, and the other terms are \(O_g((2+t)M(t))\).

The **inhomogeneous** heat proxy (it uses the actual nonlinear forcing) is
\[
 z(t)=\varepsilon P_t g+\int_0^t P_{t-b}u(b)^2\,db,\qquad \int h z=M(t).
\]
It is nonnegative. The weighted second moment of \(z\) obeys
\[
 \frac{d}{dt}\int h\psi z(t)\le C M+\int h\psi u^2
       \le C M+U J\le C_g M ,
\]
using the bound just proved, so \(\int h\psi z(t)\le C_g(2+t)M(t)\). To estimate the diffusion error for the proxy, apply (D3) to the initial term and to \(u(b)^2\) on \(b\le t/2\). The low-frequency error is at most \(C_g[a(t)/t]M(t)\), by exact effective mass. The high-frequency error is \(O_g(e^{-ct/2}[\varepsilon+M(t)^2])\) by the same \(L^2\) integral as in §2. For the late part \(b\ge t/2\), use positivity contraction for both propagators to bound it by \(2\int_{t/2}^t U(b)^2\,db\le C_g a(t)M(t)^2/\log(2+t)\). Thus, uniformly in the whole bootstrap interval and at \(t\ge2\),
\[
 \|u(t)-z(t)\|_\infty\le C_g a(t)M(t)
             \left[t^{-1}+ M(t)/\log(2+t)\right]. \tag{D7}
\]
Here the exponentially small term is absorbed into the \(t^{-1}\) correction since \(M(t)\ge\varepsilon m\) and \(M(t)\le\delta\). Consequently \(\|z(t)\|_\infty\le C_g a(t)M(t)\) and, using the weighted masses of both nonnegative functions,
\[
 |M'(t)-\int h z(t)^2|\le 2M(t)\|u(t)-z(t)\|_\infty. \tag{D8}
\]

For clarity the heat Gaussian calculation for \(z\) uses no separate nonlinear heat equation. Let \(\ell=\log t\), \(r=t/\ell^4\), \(v=z(r){\bf1}_{\{|x|\le\sqrt t/\ell,\ h\ge1\}}\), and \(w=P_{t-r}v\). The lost spatial weighted mass of \(z(r)\) is \(O_g(M(t)/\ell^2)\): outside the growing ball use its second moment, and in the fixed set \(h<1\) use its sup. Aging loses only
\[
 M(t)-M(r)=\int_r^t\int h u^2\le C_g M(t)^2\frac{\log\ell}{\ell}
\]
since \(M'\le UM\). As \(0\le w\le z\), \(\int h(z^2-w^2)\le2\|z\|_\infty[M(t)-\int hv]\). The killed heat kernel symmetry and the quantitative Uchiyama estimate give
\[
 \int w^2=\iint v(y)K_{2(t-r)}(y,z)v(z)\,dy\,dz
         =\frac{(\int hv)^2}{2\pi t\ell^2}
                   \left[1+O\!\left(\frac{\log\ell}{\ell}\right)\right].
\]
Both points are in the fixed parabolic range and away from the boundary in this estimate. Replacing the harmonic weight \(h\) by \(\ell/2\) in \(\int h w^2\) costs \(O_g(M(t)^2\log\ell/(t\ell^2))\): on the annulus \(\sqrt t/\ell\le|x|\le\sqrt t\,\ell\) the error in the weight is \(O(\log\ell)\); the inner region uses the sup and its area \(O(t/\ell^2)\); the far region uses the sup and the weighted second moment of \(z\). With \(\kappa=1/(4\pi)\), combine these bounds with (D7)–(D8) to obtain the uniform sharp rate
\[
 \frac{M'(t)}{M(t)^2}=\frac{\kappa}{t\log t}
          \left[1+O_g\!\left(\frac{\log\log t}{\log t}\right)\right] . \tag{D9}
\]
In particular the error in the integrated double-log clock is bounded, because \(\int^\infty \log\log t/[t(\log t)^2]\,dt<\infty\). This conclusion follows from explicit diffusion and age estimates for the growing nonlinear source, not a linear-data diffusion statement inserted without a uniform bound.

The cap \(M=\delta\) is reached at a finite time \(\tau_\varepsilon<T_\varepsilon\), which tends to infinity as \(\varepsilon\) tends to zero. A finite end before or at the cap is excluded by (D5) and continuation, and a global solution forever below the cap is excluded by integrating (D9). On bounded time intervals \(M=\varepsilon m+O_g(\varepsilon^2)\) by the sup estimate and \(M'\le UM\); hence no early cap for small data. Integrating \((1/M)'=-M'/M^2\) using (D9) gives
\[
 \log\log \tau_\varepsilon=\frac1{\kappa\varepsilon m}+O_g(1). \tag{D10}
\]

## 4. Compact radial velocity: a restart-uniform hyperbolic test, without controlling the sign of \(u_t\)

Let \(\eta:[0,\infty)\to[0,1]\) be smooth nonincreasing, equal to one on \([0,1/2]\) and zero on \([1,\infty)\), and \(\phi_R(x,s)=\eta((q(x)+s)/R)^4\). Write \(\chi_R(x)=\phi_R(x,0)\), and \(\tau=\tau_\varepsilon\). The marginal \(M(\tau)\) alone cannot be inserted as a truncated velocity mass, since \(u_t(\tau)\) need not be nonnegative. Instead integrate the equation from 0 to \(\tau\) against the time-independent \(h\chi_R\):
\[
 \int h\chi_R(u+u_t)(\tau)=\varepsilon\int h\chi_R g
   +\int_0^\tau\left[\int h\chi_R u^2+\int \Delta(h\chi_R)u\right]\,db . \tag{D11}
\]
For all \(R\ge C_g(2+\tau)\), the initial datum lies where \(\chi_R=1\) once \(\varepsilon\) is small. The missing forcing mass is at most \(C/R\int_0^\tau UJ\,db\), and the absolute diffusion error is at most \(C/R\int_0^\tau M\,db\) because \(|\Delta(h\chi_R)|\le C h/R\). Both are \(O_g(\tau M(\tau)/R)\) by the bounds in §3. Choose the coefficient in \(R_1=C_g(2+\tau)\) large enough to have \(\int h\chi_R(u+u_t)(\tau)\ge M(\tau)/2=\delta/2\) for **every** \(R\ge R_1\). Equation (D11) proves this signed truncated lower bound without any assumption on the derivative at the restart.

Now write \(s\) for physical time since \(\tau\). Testing the damped equation with \(h\phi_R(x,s)\) gives the initial contribution in (D11) with the extra term \(-\int h u(\tau)\partial_s\phi_R(0)\ge0\). The differential test weight satisfies
\[
 |(\partial_s^2-\partial_s-\Delta)(h\phi_R)|\le C h R^{-1}(\phi_R^*)^{1/2},
 \qquad \phi_R^*={\bf1}_{q+s\ge R/2}\phi_R,
\]
by the cutoff calculations of the heat companion; the extra second time derivative is \(O(h R^{-2}(\phi_R^*)^{1/2})\). Thus the Cauchy–Schwarz and scale integration of the heat companion §4 (or Ikeda–Sobajima 2017 Lemma 2.2) applies with \(b=\delta/2\) and lower scale \(R_1\). In detail, \(\delta/2+\int h u^2\phi_R\le C\sqrt{\log R}(\int h u^2\phi_R^*)^{1/2}\) since the weighted spacetime support has measure \(O(R^2\log R)\), and \(Y(R)=\int_0^R \int h u^2\phi_r^*\,dr/r\le(\log2)\int h u^2\phi_R\). Integrating the resulting inequality \((\delta/2+Y/\log2)^2\le C R\log R\,Y'\) gives, if the remaining lifetime \(T'\) exceeds \(R_1\),
\[
 \log\log T'-\log\log R_1\le C/\delta.
\]
If \(T'\le R_1\) no test is necessary. Since \(T_\varepsilon=\tau+T'\), in either case \(\log\log T_\varepsilon-\log\log \tau=O_g(1)\). Equation (D10) proves (D0) for compact data. Neither a phase limit nor a uniform estimate on arbitrary weighted spatial moments was used.

## 5. All nonnegative radial data in the published class

Choose \(g_k=g\,{\bf1}_{1+1/k<|x|<k,\ g\le k}\) (take \(k\ge2\)), and \(r_k=g-g_k\). These are nonnegative radial, \(g_k\) is bounded compact, \(\int h g_k=m_k\uparrow m>0\), and \(\|r_k\|_2+\int h r_k\to0\) by dominated convergence. No existence of nonzero smooth minorants of a merely measurable datum is assumed. By wave positivity and comparison for nonnegative solutions, \(T_\varepsilon(g)\le T_\varepsilon(g_k)\) whenever \(m_k>0\). First \(\varepsilon\downarrow0\) at fixed \(k\), and then \(k\to\infty\), give the upper limit \(\le1/(\kappa m)\).

For the lower limit, fix \(\eta>0\), take \(k\) large (fixed before \(\varepsilon\to0\)), and split the velocity into the two parts \(g_k,r_k\). Let \(U_1\) solve the same equation with source \((1+\eta)U_1^2\) and velocity \(\varepsilon g_k\), and \(U_2\) with source \((1+\eta^{-1})U_2^2\) and velocity \(\varepsilon r_k\), both with displacement zero. These solutions are nonnegative. Multiplication by their respective source coefficients reduces each equation to source \(u^2\), and scales its initial velocity by the same coefficient; its lifespan is unchanged by that multiplication. The elementary \((a+b)^2\le(1+\eta)a^2+(1+\eta^{-1})b^2\) for \(a,b\ge0\) and (D1) show \(U_1+U_2\) is a supersolution of the positive Duhamel equation with velocity \(\varepsilon g\). Monotone iteration or sup comparison followed by the energy continuation alternative gives \(T_\varepsilon(g)\ge\min(T(U_1),T(U_2))\). Equality of initial velocities of the sum is exact; no pointwise ordering on a time derivative after time zero is invoked.

By (D0) for compact data,
\(\lim_{\varepsilon\downarrow0}\varepsilon\log\log T(U_1)=1/[\kappa(1+\eta)m_k]\).
By (D6), the corresponding liminf for \(U_2\) is at least \(c_* /[(1+\eta^{-1})(\|r_k\|_2+\int h r_k)]\), with zero remainder interpreted as infinite lifespan. At fixed \(\eta\), this can be made larger than \(2/(\kappa m)\), with \(m_k\ge m/2\), by taking \(k\) large. Then the liminf for \(g\) is at least \(1/[\kappa(1+\eta)m_k]\ge1/[\kappa(1+\eta)m]\). Finally send \(\eta\downarrow0\). This establishes the full stated class for the **leading** limit.

## Audit priorities

1. Radial half-line positivity for the velocity operator, and why the same argument cannot be silently extended to arbitrary nonradial obstacles.
2. The low multiplier factorization \(P_{t/4}L_tP_{t/4}\), high radial \(H^1\) embedding, and the early/late inhomogeneous estimate (D7).
3. The lower bound (D11) for the truncated *effective* restart mass. It is not a positivity claim about \(u_t\), and it holds for every scale beyond a fixed multiple of the restart time.
4. Norm uniformity in (D6), source scaling in the supersolution decomposition, and the order fixed \(\eta\), large fixed \(k\), then \(\varepsilon\downarrow0\), then \(\eta\downarrow0\).
