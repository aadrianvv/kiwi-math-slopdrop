# Constant-coefficient Neumann Riccati corners at the radial gradient scale

Research proof, 18 December 2026. Independently checked within the project; not externally refereed.

**Theorem.** Let \(Q\) be any real symmetric \(2\times2\) matrix, \(0<\omega\le2\pi\), and let \(u\) solve
\[
 \Delta u+(Du)^TQDu=0,\qquad
 u_\vartheta(r,0)=u_\vartheta(r,\omega)=0,\qquad 0<r<r_0 .
\]
Use local \(H^2\) regularity up to the straight sides away from the vertex, and assume
\[
                                  \sup r|Du(r,\vartheta)|<\infty.         \tag{1}
\]
Put \(t=\log(1/r)\), \(A(\vartheta)=e_\vartheta^TQe_\vartheta\) with \(e_\vartheta=(\cos\vartheta,\sin\vartheta)\), and \(\overline A=\omega^{-1}\int_0^\omega A\). Precisely the following asymptotic types can occur (all estimates uniform in angle):
* Bounded: \(u=c+O(r^\delta)\) for some \(\delta>0\).
* Slow unbounded: \(u=(\overline A)^{-1}\log t+c+O(\log t/t)\). This type exists if and only if \(\overline A\ne0\).
* Fast: \(u=s t+\phi_s(\vartheta)+c+o(1)\) for a nonzero real \(s\). The exact criterion is (2) below, with a unique angular profile up to constants. When \(Q\ne0\), there is at most one such \(s\) at a given corner.

This is a scoped classification in the direction of [Maz'ya 2018 Problem 49, p.27](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=27), which asks asymptotics without positivity and in variable coefficients. The original question does not assume (1), and no automatic radial gradient bound for indefinite \(Q\), or classification without that bound, is asserted. [Kozlov–Maz'ya 1999, §1/Theorems 8.1–8.2](https://citeseerx.ist.psu.edu/document?doi=bc3981d7d88060b66b9da3e31fcf9bca884a10cc&repid=rep1&type=pdf) prove sharper expansions for positive definite coefficients without (1); their log-log leading coefficient in the constant case is already \((\overline A)^{-1}\). Their paper and the 2018 survey also supply the motivating contrast with the positive definite setting.

Define \(I=\{s:1+sA(y)>0\text{ on }[0,\omega]\}\) and \(\Theta_s(y)=\int_0^y[1+sA(q)]^{-1}dq\) for \(s\in I\). The exact fast criterion for \(s\ne0\) is
\[
 s\in I,\qquad J(s):=\Theta_s(\omega)=\omega,\qquad
           \max_{0\le y\le\omega}|\Theta_s(y)-y|<\pi/2.                   \tag{2}
\]
For \(Q\ne0\), the equality \(J(s)=\omega\) has a nonzero candidate precisely when \(A\) takes both signs and \(\overline A\ne0\), and then that candidate is unique and has the sign of \(\overline A\). The last condition in (2) is automatic for \(\omega\le\pi/2\), but not in general. For \(Q=0\) any nonzero \(s\) is possible and \(\phi_s\) is constant.

## 1. Stabilization on the logarithmic cylinder

In \((t,\vartheta)\) the equation is
\[
 u_{tt}+u_{\vartheta\vartheta}+A u_t^2+2B u_tu_\vartheta+C u_\vartheta^2=0,
 \quad B=-A'/2,\quad C=(Je_\vartheta)^TQ(Je_\vartheta),
\]
where \(J\) in \(Je_\vartheta\) is rotation by \(+\pi/2\) (unrelated to the scalar function \(J(s)\)); indeed the radial gradient is \(-u_t/r\). The two side conditions become homogeneous Neumann. Assumption (1) says the cylindrical gradient is bounded. Normalized translates of \(u\) are precompact in \(C^1\) on compact cylinders including the edges: their values are bounded there by their Lipschitz bound and normalization, their Laplacians are bounded by the equation, and local Poisson \(W^{2,q}\) estimates for \(q>2\) apply after even reflection at an edge. Such reflection is weakly valid because the normal derivative is zero; it changes the cross coefficient sign if the entire equation is extended. No smoothness of the reflected coefficient across the edge is needed.

We use an elementary cylindrical maximum lemma. Let \(g,Dg,b\) be bounded on a half strip with homogeneous Neumann sides and \(\Delta g+b\cdot Dg=0\), allowing measurable bounded \(b\). Then \(g\) converges uniformly to a constant as \(t\to\infty\). In fact on each finite cylinder the maximum/minimum are bounded by the values at the two end sections. This is the ordinary strong maximum principle after reflecting at a side, or maximum principle with the Neumann side condition. Thus \(M(t)=\max_\vartheta g(t,\vartheta)\) is quasiconvex on the ray: its middle value is bounded above by the larger end value of every triple. It has a limit, since either it is nonincreasing or any strict rise forces it to be nondecreasing from the upper endpoint of that rise. The minimum \(m(t)\) likewise has a limit. Translate a sequence to infinity and extract a convergent \(C^1_{\rm loc}\) subsequence by the Poisson estimates above (also take a local weak-* limit in \(b\), which may be reflected). The limit attains its global maximum on the compact middle section, since \(M\) has a limit and the extrema converge on each section. The strong maximum principle forces constancy, so the two limiting extrema agree. This proves the lemma.

For fixed \(\tau\in\mathbb R\), \(g_\tau=u(t+\tau,\vartheta)-u(t,\vartheta)\) has bounded value and gradient, and subtracting the equations gives a linear equation as in the lemma with bounded drift, by the quadratic form identity. Hence \(g_\tau\to c(\tau)\) uniformly. Addition of increments gives additivity of \(c\), and (1) gives its Lipschitz bound, so \(c(\tau)=s\tau\). Every subsequential limit of \(u(t_j+t,\vartheta)-u(t_j,0)\), \(t_j\to\infty\), therefore has the form \(s t+\phi(\vartheta)\): apply the increment identity first for rational \(\tau\), then by continuity. The profile has \(\phi(0)=0,\ \phi'(0)=\phi'(\omega)=0\), and solves
\[
                        h'=-A s^2-2B s h-C h^2,\qquad h=\phi'.
\]
Its initial condition \(h(0)=0\) determines it uniquely. Thus the entire gradient converges uniformly to \((s,\phi')\), and \(u=s t+o(t)\) uniformly by integration in \(t\) and the bounded angular oscillation.

If \(s\ne0\), let \(\zeta=\arctan(h/s)\in(-\pi/2,\pi/2)\) and \(y=\vartheta-\zeta\). Since \(-s e_\vartheta+hJe_\vartheta=-s e_y/\cos\zeta\), the angular equation becomes the autonomous \(y'=1+sA(y)\). Its endpoints are \(0,\omega\). It cannot cross an equilibrium, so it is strictly increasing and satisfies \(1+sA>0\) on the closed interval. Its inverse is exactly \(\Theta_s\). Conversely (2) permits the inverse and \(h=s\tan(\vartheta-\Theta_s^{-1}(\vartheta))\), giving the separated solution. If \(Q\ne0\), \(J(s)\) is strictly convex on \(I\), \(J(0)=\omega\), \(J'(0)=-\omega\overline A\). When \(A\) is one-signed, strict monotonicity precludes any other root. When it takes both signs, \(J\) diverges at both finite endpoints of \(I\): a Lipschitz bound on \(A\) near an extremal point gives an integral lower bound by the reciprocal of a positive constant tending to zero plus a constant times the distance to that point. Hence the claimed sign and uniqueness hold, including exclusion when \(\overline A=0\). When \(\omega\le\pi/2\), the difference in (2) is strictly smaller than \(\omega\) because the two variables are strictly increasing between the same endpoints and agree there.

For clarity the last gate really matters. If \(\omega=\pi\) and \(Q\) is indefinite with nonzero trace, the candidate is \(s=-\operatorname{tr}Q/\det Q\). Indeed \(M=I+sQ\) is positive definite and the integral over the half-turn is \(\pi/\sqrt{\det M}\); the nonzero solution of \(\det M=1\) is as stated. Rotate \(M^{1/2}\) in its range to make \(Le_0\) a positive multiple of \(e_0\), where \(L=R M^{1/2}\) has determinant one. Then \(\Theta_s(y)\) is the continuous argument of \(Le_y\) starting at zero, since its derivative is \(|Le_y|^{-2}\). The angular gate is equivalent to positive definiteness of the symmetric part of \(L\) (use the scalar products \(e_y\cdot Le_y\) and continuity of the argument difference). In an upper triangular \(L\) with positive diagonal and determinant one, this is exactly \(|L_{12}|<2\), that is \(|M_{12}|<2\sqrt{M_{11}}\). For \(Q=\left(\begin{smallmatrix}0&3\\3&9\end{smallmatrix}\right)\), the sole candidate is \(s=1\), and the gate fails.

## 2. The nonzero stable slope gives a convergent offset

The case \(Q=0\) is elementary harmonic separation, so assume \(Q\ne0\) and \(s\ne0\). Subtract \(s t+\phi\) and call the residual \(g\). It satisfies \(\Delta g+b(t,\vartheta)\cdot Dg=0\), homogeneous Neumann sides, and \(g=o(t)\). The drift converges uniformly to \(b_t^\infty=2As+2B h,\ b_\vartheta^\infty=2B s+2C h\). The limiting angular invariant density \(\rho\) is proportional to \(\exp(\int_0^\vartheta b^\infty_\vartheta)\). Its mean \(m=\int \rho b^\infty_t\) is strictly negative. To see this, vary the initial-value angular shooting parameter \(s\) but not the initial value \(h(0)=0\). The derivative \(j=\partial_s h\) then satisfies \(j'+b^\infty_\vartheta j=-b^\infty_t,\ j(0)=0\), so \(m=-\rho(\omega)j(\omega)\). On the other hand differentiating \(\Theta_s(y_s(\omega))=\omega\) and \(h_s(\omega)=s\tan(\omega-y_s(\omega))\) at the clamped profile gives \(j(\omega)=sJ'(s)/\Theta_s'(\omega)>0\), by strict convexity and the two equal values \(J(s)=J(0)\). These initial value solutions and derivatives are taken only locally near the profile; (2) keeps their angular tangent finite.

Solve \(G''+b^\infty_\vartheta G'=m-b^\infty_t\) with Neumann ends by multiplying by \(\rho\); the right-hand side has zero weighted mean. Then \(F=t+G(\vartheta)\) is strictly superharmonic for \(\Delta+b(t,\vartheta)\cdot D\) on a tail. On a large finite cylinder compare each of \(g,-g\) with its maximal value on a fixed initial slice \(t=T\) plus \(\epsilon(F-\min_\vartheta F(T,\vartheta))\). The far end comparison holds for all sufficiently large final slices since \(g=o(t)\). By the maximum principle, and then \(\epsilon\downarrow0\) at each fixed point, \(g\) is bounded on the tail. The cylindrical lemma of §1 gives \(g\to c\) uniformly.

## 3. Quantitative reduction for the zero slope

Now \(s=0\), so the angular profile is constant by the initial value equation. In particular \(D_{t,\vartheta}u\to0\) uniformly. Write \(z(t)=\overline{u_t(t,\cdot)}\), \(v=u-\overline{u(t,\cdot)}\), \(g(t)=\|D_{t,\vartheta}v(t,\cdot)\|_\infty\), and let \(\Pi\) subtract the angular mean. With \(T\) sufficiently large, \(z,g\) are uniformly small on \([T,\infty)\), \(v\) bounded there, and
\[
 z'=-\overline{\mathcal Q(z+v_t,v_\vartheta)},\qquad
 v_{tt}+v_{\vartheta\vartheta}=-\Pi\mathcal Q(z+v_t,v_\vartheta),
 \qquad \mathcal Q(X,Y)=AX^2+2BXY+CY^2.
\]

Here are details of the kernel estimate, including exponential localization. For any mean-zero forcing \(f\) in the equation for \(v\), the Neumann mode \(j\ge1\) has \(\nu_j=j\pi/\omega\) and
\[
 v_j(t)=e^{-\nu_j(t-T)}v_j(T)
       -\frac1{2\nu_j}\!\int_T^\infty
       [e^{-\nu_j|t-q|}-e^{-\nu_j(t+q-2T)}] f_j(q)\,dq.
\]
This is the bounded half-line solution of the mode ODE. After one derivative, the factor \(\nu_j^{-1}\) is canceled and the \(L^2\)-to-\(L^\infty\) mode bound is \(C(\sum_{j\ge1}e^{-2\nu_j \ell})^{1/2}\le C(1+\ell^{-1/2})e^{-c\ell}\) for each positive separation \(\ell\). This follows from Cauchy–Schwarz using bounded normalized cosine/sine modes. The image term is bounded by the same decreasing kernel at separation \(|t-q|\). The initial values contribute \(O(e^{-c(t-T)})\) for \(t\ge T+1\); in the first bounded window increase its constant if needed. For zero initial values there is no such term at all. Thus with \(K(a)=C(1+|a|^{-1/2})e^{-c|a|}\), one has
\[
                 g(t)\le C e^{-c(t-T)}+\int_T^\infty K(t-q)\|f(q)\|_\infty\,dq.
\]
The calculation applies to bounded continuous forcing by the integrable kernel and approximation; in particular the differentiated solution is continuous, its angular derivative vanishes at the sides, and Poisson estimates give the interior equation.

For small fixed \(\eta<c/10\) use \(Z_\eta(t)=\sup_{q\ge T}e^{-\eta|q-t|}|z(q)|\), and \(V_\eta\) defined the same way for \(g\). Write \(E_\eta=e^{-\eta(t-T)}\). If \(|z|+g\le\varepsilon\) throughout the tail, the kernel and \(\|f\|\le C(z^2+g^2)\) give
\[
 V_\eta\le C_\eta E_\eta+C_\eta\varepsilon(Z_\eta+V_\eta).
\]
Also \(|z'|\le C\varepsilon(|z|+g)\), so integrate between \(t\) and any \(q\) with the exponential weights to get \(Z_\eta\le |z(t)|+(C\varepsilon/\eta)(Z_\eta+V_\eta)\). Absorb (enlarge \(T\)) to obtain \(Z_\eta\le C(|z(t)|+E_\eta)\). The same is valid at exponents \(\eta/2,\eta/4\). Returning to \(z^2\) in the first bound improves it to \(V_\eta\le C E_\eta+C Z_{\eta/2}^2+C\varepsilon V_\eta\); hence \(g(t)\le C(z(t)^2+E_\eta)\).

Let \(\chi\) be the zero-mean solution of \(\chi''=-(A-\overline A)\) with Neumann ends. The forcing is \(z(t)^2\chi''+O(|z(t)|^3+E_\eta)\), while \(|(z^2)'|\le C(|z|^3+E_\eta)\). Freeze \(z(t)^2\) at the observation time \(t\) and apply the same kernel to \(v(q)-z(t)^2\chi\) as a function of \(q\). The forcing variation \(|z(q)^2-z(t)^2|\) is bounded by
\[
 C|q-t|e^{\eta|q-t|}
             \big(|z(t)|^3+e^{-c'(t-T)}\big)
\]
by integrating the derivative and using \(Z_{\eta/4}\); the cubic remainder has the same weighted control without \(|q-t|\). The integral against \(K\) converges. The changed initial value is uniformly bounded in \(L^2\) and contributes the same exponential error. Consequently
\[
                  Dv=(0,z^2\chi')+O(|z|^3+e^{-c'(t-T)}).
\]
Insert this into the mean equation. The cubic coefficient is
\[
 -2\overline{B\chi'}=\overline{A'\chi'}
     =-\overline{A\chi''}=\overline{A^2}-\overline A^{\,2},
\]
since \(\chi'\) vanishes at both ends. We have proved the quantitative scalar reduction
\[
 z'=-\overline A z^2+\operatorname{Var}(A)z^3
                    +O(z^4+e^{-c'(t-T)}).                               \tag{3}
\]

## 4. The slow branches and their existence

For \(\overline A\ne0\) use \(Y=\overline A z\), so \(Y'=-Y^2+O(|Y|^3+e^{-ct})\). Choose \(0<\alpha<c/4\) and \(q(t)=e^{-\alpha t}\), after absorbing \(e^{cT}\) into the constant. For all late \(t\) with \(|Y|\ge q\),
\(-2Y^2\le Y'\le-Y^2/2\). Entering \(Y\le-q\) there is impossible, since the inward crossing derivative at the moving line is strictly negative while \((-q)'>0\); remaining below would contradict \(Y\to0\). If \(Y\ge q\) ever occurs sufficiently late, it persists because \(Y'|_{Y=q}\ge-2q^2>q'\). On this positive branch \((1/Y)'=1+O(Y)+O(e^{-ct}/Y^2)\). First \(Y\sim1/t\), then \(Y=1/t+O(\log t/t^2)\) by integration (the exponential quotient is integrable by the threshold). Otherwise \(|Y|\le q\) eventually, including arbitrarily sign-changing solutions. For \(\overline A=0,\ Q\ne0\), \(\operatorname{Var}(A)>0\): a constant \(A\) on a sector would force a scalar matrix. Then (3) makes \(z'\) strictly outward at both moving thresholds and everywhere beyond them for all late \(t\). Any escape contradicts \(z\to0\). Thus \(z\) decays exponentially in this case. If \(Q=0\), \(z'=0\) directly. The estimates on \(v\) and integration of \(z\) now give the stated bounded and slow asymptotics, with the displayed remainders.

For completeness the slow unbounded branch actually exists for any \(\overline A\ne0\), even when \(Q\) is indefinite. Here is a construction on a sufficiently late cylinder, which suffices near the vertex. Write \(z=z_0+\eta\) with \(z_0=1/(\overline A t)\). Use the coupled iteration
\[
 \begin{split}
 v_{\rm new}&=\mathcal G_T[-\Pi\mathcal Q(z+v_t,v_\vartheta)],\\
 \eta_{\rm new}(t)&=t^{-2}\!\int_T^t q^2 R(\eta,v)(q)\,dq,\\
 R(\eta,v)&=-\overline A\eta^2-\overline{\mathcal Q(z+v_t,v_\vartheta)-Az^2},
 \end{split}
\]
where \(\mathcal G_T\) is the bounded mean-zero Neumann kernel of §3 with zero initial value. The second line enforces \(\eta'+2\eta/t=R\), the exact mean equation. Use the norms \(X=\sup_{t\ge T} t^2|\eta(t)|/(1+\log(t/T))\) and \(Y=\sup_{t\ge T}t^2\|Dv\|_\infty\) on continuous \(\eta\) and \(C^1\) mean-zero \(v\) with zero initial value and Neumann sides; the gradient norm controls \(v\) by its angular mean. The kernel bound gives \(\| \mathcal G_T f\|_Y\le C\sup q^2\|f(q)\|_\infty\) uniformly in \(T\ge1\), since \(t^2/q^2\le(1+|t-q|)^2\). On every pair of fixed balls,
\[
 Y_{\rm new}\le C_0+O(T^{-1}),\qquad X_{\rm new}\le C_1Y+O(T^{-1}).
\]
Indeed \(t^2 z_0^2=\overline A^{-2}\), \(t^3 |z_0||Dv|\lesssim Y\), while \(t^3\eta^2+t^3\|Dv\|^2\lesssim T^{-1}\) on those balls. The integrator maps \(\sup t^3|R|\) to \(X\) with norm at most one. The difference estimates are
\[
 \delta Y_{\rm new}\le C T^{-1}(\delta X+\delta Y),\qquad
 \delta X_{\rm new}\le C_1\delta Y+C T^{-1}(\delta X+\delta Y).
\]
They follow from expanding the quadratic differences, using \(\sup_{t\ge T}(1+\log(t/T))^j/t\lesssim_j T^{-1}\) for \(j=1,2\); the only unsmall term is \(z_0D(v-\tilde v)\) in \(R\). Fix first a sufficiently large \(Y\)-ball, then an \(X\)-ball, and take \(T\) large. The map preserves these balls and is a contraction in \(X+D Y\) for fixed \(D>4C_1+1\) and still larger \(T\). At its fixed point \(u(t,\vartheta)=\int_T^t z(q)\,dq+v(t,\vartheta)\) solves the equation with the Neumann data and bounded cylindrical gradient. Kernel continuity and local Poisson regularity justify the weak solution and then the classical interior equations. The correction \(\eta\) is integrable, so this solution has the unbounded log-log branch. Constants give the bounded branch, and the fast branches were constructed directly in §1.

**Priority.** Kozlov–Maz'ya 1999 already introduce the angular-average/mean-zero split in §3, give the exponential Neumann-strip inverse estimates in Theorems 6.1–6.2, and derive their sharper log-log asymptotics under positive definite coefficients in §§8–9 by first establishing decay on the cylinder. Their §10 supplies existence of the positive-definite unbounded branch. In particular their formulas (100) and the following mean correction already contain the angular quadratic correction and its cubic feedback when the positive-definite log-log branch exists. The new scope here is all constant indefinite and semidefinite matrices within (1), including exact nonzero-slope classification with a geometric gate, or a repelling cubic centered branch when \(\overline A=0\). The algebraic log profile displayed in the 2018 survey has angle-dependent coefficients; it does not give the constant-matrix criterion. A targeted search did not find the exact classification at this scope.
