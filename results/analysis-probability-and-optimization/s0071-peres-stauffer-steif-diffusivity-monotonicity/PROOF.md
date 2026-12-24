# Diffusivity is strictly increasing on independently refreshed dynamical percolation

**Status.** Research manuscript; not externally refereed. **Target:** both questions in §8 of [Peres–Stauffer–Steif, PTRF 2015, 162:487–530](https://purehost.bath.ac.uk/ws/portalfiles/portal/137195375/Random_Walks.pdf#page=35), also [author arXiv, PDF p.34](https://arxiv.org/pdf/1308.6193#page=34). Question 1 asks whether the unbiased walk's diffusivity increases with both the open density and the refresh rate. Yes, strictly. Question 2 asks whether dividing it by the refresh rate still gives an increasing function. No: the quotient is strictly decreasing. A compactly supported spectral representation gives the stronger complete-Bernstein/Stieltjes shape, and a constrained formula gives the exact subcritical slow-refresh slope.

The model is exactly the independent-bond model on \(\mathbb Z^d\), \(d\ge1\): each unoriented nearest-neighbor bond is independently resampled from Bernoulli \(p\) at rate \(\mu>0\). The walker attempts a uniformly chosen neighbor at total rate one, and jumps when the bond is open. We write \(D(p,\mu)\) for the *one-coordinate* Brownian variance rate, as in PSS Theorem 3.1. Thus the fast-refresh limit is \(p/d\). The \(p\) written in the §8 introduction instead corresponds to the total mean-square-displacement convention \(dD\); either normalization gives the identical two monotonicity answers.

**Priority boundary.** Kipnis–Varadhan's reversible variational/corrector method is classical. [Hermon–Sousi 2020](https://arxiv.org/abs/1902.02770) compare finite-graph mixing, hitting and functional-inequality constants; [Gu–Jiang–Peres–Shi–Wu–Yang, arXiv:2407.15162](https://arxiv.org/abs/2407.15162) prove regime-dependent displacement bounds; [Andres–Gantert–Schmid–Sousi 2024](https://arxiv.org/abs/2301.05208) study monotonicity in the **bias** of the biased velocity. None of those claims is the two-parameter strict statement proved here. There is also important earlier physics work: [Druger–Nitzan–Ratner 1983](https://doi.org/10.1063/1.446144) prove refresh-rate monotonicity in a *globally* renewed model, and related effective-medium calculations use independent renewals; see the primary exposition [Dürr–Volz–Dieterich–Nitzan 2002, p.441, eq.(1)](https://atto.tau.ac.il/~nitzan/223.pdf#page=1) for the exact-versus-approximate distinction. Section 6 below separates the two exact models at every parameter. A targeted search did not locate the exact independent-refresh conclusions in these or later sources.

## 1. The variance variational identity

Use the stationary product law \(\pi_p\) for the environment viewed from the walk. Let \(\tau_z\) translate the environment by the walk's spatial shift: \((\tau_z \eta)(e)=\eta(e+z)\). Write \(c_z=\eta(\{0,z\})/(2d)\) for \(|z|_1=1\), and put
\[
a=\pi_p\sum_z c_z z_1^2=p/d,\qquad
\phi=\sum_z c_z z_1=(\eta(\{0,e_1\})-\eta(\{0,-e_1\}))/(2d).
\]
On \(L^2(\pi_p)\), the negative shift-and-jump generator is \(Sf=\sum_z c_z(f-f\circ\tau_z)\); the negative refresh generator at rate one per edge is \(H=\sum_e(I-P_e)\), where \(P_e\) integrates coordinate \(e\) only. These are nonnegative self-adjoint, and the sum \(\mu H+S\) has domain \(\operatorname{Dom}H\). Indeed, translation plus reversal \(z\mapsto-z\) gives detailed balance for the shifts and
\[
\langle f,Sf\rangle=\tfrac12\pi_p\sum_z c_z(f\circ\tau_z-f)^2\le2\|f\|_2^2.
\]
Refresh is diagonal in the product Walsh decomposition with eigenvalue \(|F|\) on the component indexed by a finite bond set \(F\), so \(H\ge I\) on the mean-zero space and cylinder functions form an operator core. These identities also prove stationarity of \(\pi_p\).

For mean-zero real \(f\) in the refresh form domain \(\mathcal D=\operatorname{Dom}H^{1/2}\), define
\[
A_p(f)=\pi_p\sum_z c_z\big(z_1+f\circ\tau_z-f\big)^2,\qquad B_p(f)=2\|H^{1/2}f\|_2^2.
\]
Reversing the shift in the linear term yields
\[
A_p(f)+\mu B_p(f)=a-4\langle\phi,f\rangle+2\langle f,Sf\rangle+2\mu\|H^{1/2}f\|_2^2.
\]
There is a unique minimum \(f_\mu=(\mu H+S)^{-1}\phi\) in the mean-zero space. In fact,
\[
D(p,\mu)=\inf_{f\in\mathcal D}\big\{A_p(f)+\mu B_p(f)\big\}
       =a-2\langle\phi,(\mu H+S)^{-1}\phi\rangle.                 \tag{1}
\]
To identify it with the walk variance, write \(\omega_t=\tau_{X_t}\eta_t\). The process \(X^1_t+f_\mu(\omega_t)-f_\mu(\omega_0)\) is a square-integrable martingale, since the drift of \(X^1\) is \(\phi\) and the corrector has generator \(-\phi\). Its second moment is \(t[A_p(f_\mu)+\mu B_p(f_\mu)]\): the walker jumps contribute the \(A_p\) term, and independent coordinate refreshes contribute the \(B_p\) term since the squared difference across an independent coordinate resampling has expectation \(2\|f-P_e f\|_2^2\). For general \(f_\mu\) these claims follow by taking cylinder approximations in the graph norm of \(H\): the \(L^2\) difference of compensated test-function martingales has variance \(2t[\mu\|H^{1/2}(f-g)\|^2+\langle f-g,S(f-g)\rangle]\), and both the endpoint differences and integrated drifts converge in \(L^2\). The corrector difference itself has uniformly bounded second moment by stationarity, so the displayed martingale variance is the limit of \(t^{-1}\mathbb E[(X^1_t)^2]\).

This limit equals the variance named in PSS Theorem 3.1, not just some second-moment parameter: their integer-time regenerations have i.i.d. symmetric displacements and exponentially integrable numbers of attempts per cycle, and at most \(\lfloor t\rfloor\) cycles end by \(t\). Doob's fourth-moment bound on the centered i.i.d. displacement partial sums through \(\lfloor t\rfloor\) gives \(O(1+t^2)\); the fourth moment of the maximum of the attempted-step counts through cycle \(\lfloor t\rfloor+1\) is at most their summed fourth moments, \(O(1+t)\). This yields uniform integrability of \((X^1_t)^2/t\) for \(t\ge1\) in their CLT. We have kept the original rate-one clock and coordinate convention.

## 2. Strict monotonicity in open density

Put all the bond marks on \([0,1]^{E}\) with common product Lebesgue law and independent uniform-coordinate resampling. A mark \(U_e\) creates an open \(p\)-bond exactly when \(U_e\le p\). The variational infimum of (1) is unchanged by allowing arbitrary functions of the whole marks in the common refresh form domain. To see the reverse inequality to the obvious lift of binary functions, project \(f\) onto the sigma-field generated by the \(p\)-bits. That projection commutes with the spatial shifts and each coordinate integration \(P_e\), by Fubini and the product structure. Conditional Jensen therefore decreases each jump summand (its conductance is measurable in the bits) and each squared norm \(\|f-P_e f\|^2\) in the refresh form. For a bit-measurable function the latter really is the original Bernoulli refresh form.

Take \(0<p_1<p_2<1\). Test the \(p_1\) variational formula with \(f_2=f_{p_2,\mu}\) lifted from the \(p_2\)-bits. Given those bits, the conditional probability of an edge being a \(p_1\)-edge is \(p_1/p_2\) if its \(p_2\)-bit is one, and zero otherwise. The jump residual is a function of the \(p_2\)-bits, and the common-law refresh energy is independent of which sublevel is used in the jump cost. Consequently
\[
D(p_1,\mu)\le (p_1/p_2)A_{p_2}(f_2)+\mu B_{p_2}(f_2)
           = D(p_2,\mu)-(1-p_1/p_2)A_{p_2}(f_2).                \tag{2}
\]
If \(A_{p_2}(f_2)=0\), its first variation is zero in every form direction because all the weighted squared residuals vanish. The first variation of the other term on the direction \(f_2\) then forces \(B_{p_2}(f_2)=0\). The refresh gap forces \(f_2=0\), but \(A_{p_2}(0)=p_2/d>0\). Thus (2) is strict.

One also obtains joint real analyticity on \((0,1)\times(0,\infty)\). Identify the mean-zero Walsh basis indexed by all nonempty finite bond sets for each \(p\), using \((\eta_e-p)/\sqrt{p(1-p)}\) at each occupied coordinate. Shifts then permute indices, \(H\) is independent of \(p\), and multiplication by \(\eta_e\) on the two states of that index is the matrix with rows \((p,\sqrt{p(1-p)})\), \((\sqrt{p(1-p)},1-p)\). Hence \(S_p\) is locally analytic in operator norm and \(\phi_p\) analytic in the Hilbert space. Formula (3) below makes the inverse a bounded-operator inverse, analytic in both parameters wherever \(\mu>0\). Letting \(p_1\uparrow p_2\) in (2) also gives the strictly positive derivative bound \(\partial_pD(p,\mu)\ge A_p(f_\mu)/p\).

## 3. Refresh spectral representation and the second question

Work on the mean-zero space and set \(T=H^{-1/2} S H^{-1/2}\), \(v=H^{-1/2}\phi=\phi\) since the drift is in the first Walsh chaos. Then \(0\le T\le2I\), and
\[
(\mu H+S)^{-1}=H^{-1/2}(\mu I+T)^{-1}H^{-1/2}.                 \tag{3}
\]
This follows either by the closed form equation or by using the bijection \(f\mapsto H^{1/2}f\) from \(\mathcal D\) onto the mean-zero space. Let \(\nu\) be the spectral measure of \(T\) on \(v\). Its mass is \(\|\phi\|_2^2=p(1-p)/(2d^2)>0\). Since (1) is nonnegative, monotone convergence in
\[
D(p,\mu)= a-2\int_{[0,2]}\frac{\nu(ds)}{\mu+s}
\]
implies \(\nu(\{0\})=0\) and \(2\int s^{-1}\nu(ds)\le a\). Thus
\[
D_0(p):=a-2\int_{(0,2]}\frac{\nu(ds)}s\ge0,\quad
\rho(ds):=2s^{-1}\nu(ds),\qquad
D(p,\mu)=D_0(p)+\int_{(0,2]}\frac{\mu}{\mu+s}\rho(ds).           \tag{4}
\]
The finite measure \(\rho\) is nonzero. This is the complete Bernstein representation in \(\mu\), with strict alternating derivative signs of every positive order; explicitly for \(j\ge1\), \((-1)^{j-1}\partial_\mu^j D=j!\int s(\mu+s)^{-j-1}\rho(ds)>0\). Moreover \(D(p,\mu)/\mu=D_0(p)/\mu+\int(\mu+s)^{-1}\rho(ds)\) is a strictly decreasing Stieltjes function, the opposite of the second printed suggestion. The same formula gives the convergent expansion at \(\mu>2\)
\[
D(p,\mu)=\frac pd-2\sum_{j=0}^{\infty}
                \frac{(-1)^j\langle\phi,T^j\phi\rangle}{\mu^{j+1}}
       =\frac pd-\frac{p(1-p)}{d^2\mu}+O(\mu^{-2}).              \tag{5}
\]

## 4. What is the constant at zero rate?

Monotone decrease to zero of the penalty in (1), and density of \(\mathcal D\) in \(L^2\) for the bounded shift terms, give \(D_0(p)=\inf_{L^2(\pi_p)} A_p(f)\), with no penalty. This equals the directional annealed long-time variance rate in the **static** Bernoulli environment, with the same jump rates and including starts in finite clusters. To see this without an interchange of very long times, the generator of the frozen environment viewed from the particle is \(-S\). Set \(F(t)=\mathbb E[(X_t^1)^2]\) for that static walk. Its increment generator gives \(F'(t)=a+2\mathbb E[X^1_t\phi(\omega_t)]\); applying the generator to \(X^1_s(e^{-(t-s)S}h)(\omega_s)\), with bounded test \(h\) and then \(h=\phi\), gives
\[
\mathbb E[X^1_t h(\omega_t)]=-\int_0^t\langle\phi,e^{-uS}h\rangle\,du .
\]
Indeed the only uncanceled term is \(\pi_p\sum_z c_z z_1(e^{-uS}h)\circ\tau_z=-\langle\phi,e^{-uS}h\rangle\) by detailed balance; the bounded rates justify the product generator by localization. Therefore
\[
\frac{F(t)}t=a-2\int_0^\infty(1-u/t)_+\langle\phi,e^{-uS}\phi\rangle\,du .
\]
The integrand is nonnegative. Monotone convergence and the Laplace resolvent formula identify the limit with \(a-2\lim_{\lambda\downarrow0}\langle\phi,(\lambda+S)^{-1}\phi\rangle=\inf A_p\) (minimize \(A_p(f)+2\lambda\|f\|^2\) first). This conclusion concerns the annealed static variance, not a separately normalized walk conditioned on the infinite cluster.

## 5. Exact subcritical slow-refresh slope

If \(p<p_c\), the rate-zero constant is zero and
\[
\lim_{\mu\downarrow0}\frac{D(p,\mu)}{\mu}
        =\min\{B_p(f):f\in\mathcal D,\ A_p(f)=0\}\in(0,\infty). \tag{6}
\]
Indeed, the origin open cluster \(C\) is then finite with all size moments, by subcritical exponential decay (for example [Aizenman–Barsky](https://doi.org/10.1007/BF01008354)). The first-coordinate centroid of \(C\), measured from the root, defines an \(L^2\) function \(f_c\) with \(A_p(f_c)=0\): re-rooting across an open bond shifts its centroid by \(-z_1\). It belongs to \(\mathcal D\). A resampling can change the origin cluster only if the bond touches the cluster both before and after the change, since one endpoint belongs to the smaller cluster. Sum the bound on squared centroid differences by twice the two squared centroids on this event. The number of bonds touching \(C\) is at most \(2d|C|\), \(|f_c|\le |C|\), and stationarity of an independent edge resampling makes the summed expectation at most \(C_d\mathbb E|C|^3\). Testing with \(f_c\) gives \(D_0=0\) and bounded \(D(p,\mu)/\mu\). For the exact limit, \(B_p(f_\mu)\) is uniformly bounded and \(A_p(f_\mu)\to0\). Weak compactness in the mean-zero refresh form domain and weak lower semicontinuity of the two squared-norm functionals give a feasible limit having \(B_p\) no larger than the limiting quotient. The reverse bound follows by testing (1) against any feasible function. Positivity follows also from (4) and \(\rho\ne0\). Thus (6) sharpens the order-\(\mu\) bounds but does not assert an elementary evaluation of the constrained minimum.

## 6. Global simultaneous refresh does not give the same coefficient

In the comparison model that resamples *all* bonds globally at a single rate-\(\mu\) Poisson clock, the same corrector proof for its annealed long-time variance has \(H\) replaced in (1) by the identity on mean-zero functions. Since \(H\ge I\), the independent-refresh \(D\) is no smaller. If equal, its unique minimizing corrector would also minimize the global functional and have no Walsh components of degree \(\ge2\), by equality in the extra refresh cost. In that case the global equation \((\mu I+S)f=\phi\) says \(S f\) has only first-degree components too.

This is impossible for a nonzero first-degree \(f=\sum_e a_e(\eta_e-p)\) with square-summable coefficients. For a bond \(e\) not incident to the origin and a neighbor \(z\), the coefficient in \(S f\) of the product \((\eta_{\{0,z\}}-p)(\eta_e-p)\) is \((a_e-a_{e-z})/(2d)\): only the multiplication by the origin bond \(\{0,z\}\) can generate this unordered pair. Thus this coefficient vanishing for all \(e,z\) forces, for each bond orientation \(i\), \(a_{\{x,x+e_i\}}=a_{\{x-z,x-z+e_i\}}\) whenever \(x\notin\{0,-e_i\}\). These equalities connect all nearest-neighbor lattice pairs of \(x\)'s except possibly the single edge between \(0\) and \(-e_i\). All components after deleting that edge are infinite, even for \(d=1\). Square summability forces all \(a_e=0\), a contradiction to \(\phi\ne0\). Hence the local independent-refresh variance is strictly larger for every \(\mu>0\), \(0<p<1\).

The two leading refresh corrections agree, but the difference has the positive high-rate term
\[
D_{\rm independent}-D_{\rm global}
        =\frac{\|P_2 S\phi\|_2^2}{\mu^3}+O(\mu^{-4}),
\]
where \(P_2\) is the degree-two Walsh projection. This follows from (5), since \(H^{-1/2}\phi=\phi\), \(S\phi\) has degrees one and two only, and \(I-H^{-1}\) equals \(1/2\) on degree two. The coefficient is nonzero: the quadratic raw-coordinate product for the two successive bonds \(\{0,e_1\},\{e_1,2e_1\}\) has coefficient \(-1/(4d^2)\) in \(S\phi\). Thus a global-renewal formula (or a static formula shift derived using global renewal) is not an exact calculation of the independent-clock diffusivity.
