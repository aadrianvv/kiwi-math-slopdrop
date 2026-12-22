# Exact Brownian-bridge cone occupation, and the endpoint entrance laws

**Theorem.** Use the cone hypotheses, \(\rho>0\), and Brownian notation of the companion [*A Schur-estimate proof for Brownian cone occupation*](meyre-werner-brownian-cone-occupation-schur.md). Thus \(C\subset\mathbb R^d\), \(d\ge2\), is proper and closed and is either a finite union of full-dimensional closed convex cones or has compact \(C^2\) angular boundary and is the closure of its interior. Write \(\gamma\) for standard Gaussian measure, and \(\Phi_C\in L^2(\gamma)\) for the nonnegative, nonzero bottom Dirichlet OU vector obtained in the companion's logarithmic-time hardening limit, with its scale as fixed there. If \(\beta\) is a standard \(d\)-dimensional Brownian bridge from 0 to 0 of length one, and \(A^{\mathrm{br}}=\int_0^1\mathbf1_C(\beta_v)\,dv\), then
\[
 \mathbb P(A^{\mathrm{br}}<u)\sim
 k_{\mathrm{br}}(C)u^{2\rho},\qquad
 k_{\mathrm{br}}(C)=\frac{\|\Phi_C\|_{L^2(\gamma)}^2}{\Gamma(1+2\rho)}.
 \tag{1}
\]
In fact, as \(u\downarrow0\), both of the following convergences are in total variation:
\[
 \operatorname{Law}(B_1\mid A_1<u)\longrightarrow
 \frac{\Phi_C\,\gamma}{\langle 1,\Phi_C\rangle},\qquad
 \operatorname{Law}(2\beta_{1/2}\mid A^{\mathrm{br}}<u)\longrightarrow
 \frac{\Phi_C^2\,\gamma}{\|\Phi_C\|_2^2}.
 \tag{2}
\]
For connected \(D=\mathbb R^d\setminus C\), let \(h_C\) be the positive Dirichlet OU ground state with \(\|h_C\|_2=1\), extended by zero. The Brownian leading constant \(k(C)\) from the companion satisfies
\[
 \frac{k_{\mathrm{br}}(C)}{k(C)^2}
 =
 \frac{\Gamma(1+\rho)^2}
 {\Gamma(1+2\rho)\langle1,h_C\rangle^2}.
 \tag{3}
\]
For a planar sector \(C\) of angle \(\theta\), \(0<\theta<2\pi\), the right side is \(\pi^3/[4(2\pi-\theta)]\). This extension concerns small *time spent* in the cone, not bridge paths hard-conditioned to avoid a cone, nor pointwise density equivalents. The half-space test recovers the leading constant 1 of the classical uniform bridge sojourn-time law from the arcsine constant \(2/\pi\).

## 1. The OU bridge representation

Write \(X_s=e^{-s/2}B_{e^s}\) for the two-sided stationary reversible Ornstein–Uhlenbeck process and \(V(x)=\mathbf1_C(x)\). A standard bridge has the law of \((1-v)B_{v/(1-v)}\), \(0\le v<1\), extended continuously by 0. Substitute \(v=e^s/(1+e^s)\); by the conic property,
\[
 A^{\mathrm{br}}\overset d=\int_{\mathbb R}a(s)V(X_s)\,ds,\qquad
 a(s)=\frac{e^s}{(1+e^s)^2}=a(-s),\qquad 2\beta_{1/2}\overset d=X_0
 \tag{4}
\]
jointly in the displayed variables. Conditional on \(X_0\) the two half-paths are independent, with the same law after time reversal. For \(\lambda=e^b\), translate the left half by \(b\), and define the unnormalized endpoint density
\[
 f^{(b)}_v(x)=\mathbb E\!\left[
  \exp\!\left(-\int_{-\infty}^{v} c_b(s)V(X_s)\,ds\right)\,\middle|\, X_v=x
 \right],\quad
 c_b(s)=\frac{e^s}{(1+e^{s-b})^2},\quad v\le b.
 \tag{5}
\]
It follows that the joint bridge Laplace transform with any bounded Borel endpoint test \(H\) is
\[
 \mathbb E[e^{-\lambda A^{\mathrm{br}}}H(2\beta_{1/2})]
 =\langle H,(f^{(b)}_b)^2\rangle_{\gamma}.
 \tag{6}
\]

## 2. The two soft entrance waves agree to leading order

Let \(g_v\) be (5) with coefficient \(e^s\) instead of \(c_b(s)\). The companion shows \(e^{\rho n}g_n\to\Phi_C\) in \(L^2(\gamma)\) at positive integer times \(n\), and \(S_D(t)\Phi_C=e^{-\rho t}\Phi_C\) for \(t>0\). We prove \(e^{\rho b}f^{(b)}_b\to\Phi_C\) as \(b\to\infty\). Crucially, on its whole domain \(s\le b\) the truncated bridge coefficient still satisfies \(e^s/4\le c_b(s)\le e^s\).

Write \(V^{(b)}_{a,t}\) for the forward evolution associated to \(c_b\) with \(a+t\le b\), and \(U_{a,t}\) for that of \(e^s\), each with kernels relative to \(\gamma\). The companion's estimate compares any coefficient \(\ge e^a/4\) on a block to hard killing, by domination by the symmetric fixed potential \(e^a V/4\). In particular for any fixed \(0<\varepsilon<1\), uniformly \(\varepsilon\le t\le1\) and \(a+t\le b\),
\[
 \|V^{(b)}_{a,t}-S_D(t)\|_{2\to2}
 +\|U_{a,t}-S_D(t)\|_{2\to2}\le C_\varepsilon e^{-\eta a},
 \quad a\ \text{large}.
 \tag{7}
\]
The normalized unit-block products are uniformly bounded in norm since their factors have norm at most \(1+C e^{-\eta a}\). Also both families of integer-time normalized densities are uniformly bounded: they start at time 0 with \(0\le g_0,f^{(b)}_0\le1\). For a fixed positive integer \(m\) and \(b\ge m\), \(0\le e^s-c_b(s)\le2e^{2s-b}\) for \(s\le m\), so by pathwise integration and conditioning,
\[
 \|f^{(b)}_m-g_m\|_2\le e^{2m-b}.
\]
For \(n=\lfloor b\rfloor\ge m\), compare the normalized products on \([m,n]\) by telescoping: the discrepancy of the initial vectors, multiplied by a uniform product bound, plus at most \(C\sum_{j=m}^{n-1}e^{-\eta j}\). Letting first \(b\to\infty\) and then \(m\to\infty\) shows \(e^{\rho n} f^{(b)}_n\to\Phi_C\).

The final fractional block \(t=b-n\) satisfies (7) away from zero. If \(t\to0\), apply positivity and the kernel inequalities to \(\Phi_C\) to bound
\[
 \|V^{(b)}_{n,t}\Phi_C-S_D(t)\Phi_C\|_2
 \le \|S_0(t)\Phi_C-S_D(t)\Phi_C\|_2\longrightarrow0,
\]
where \(S_0\) is ordinary stationary OU, strongly continuous at zero. The same bound holds with \(U\) and yields \(e^{\rho b}g_b\to\Phi_C\) for every real \(b\to\infty\). At an exact integer the fractional operator is the identity. Thus (6) implies, with error uniform over \(\|H\|_\infty\le1\) by Cauchy–Schwarz,
\[
 \lambda^{2\rho}\mathbb E[e^{-\lambda A^{\mathrm{br}}}H(2\beta_{1/2})]
 \longrightarrow \langle H,\Phi_C^2\rangle_\gamma.
 \tag{8}
\]
The analogous Brownian transform is \(\lambda^\rho \mathbb E[e^{-\lambda A_1}H(B_1)]\to\langle H,\Phi_C\rangle_\gamma\): Brownian scaling preserves the joint law of \(A_t/t,B_t/\sqrt t\), and the same convergence for \(g_b\) applies.

## 3. Uniform Tauberian extraction and the planar factor

Here is a short uniform extraction. In either model call the occupation \(Y\), tested coordinate \(Z\), exponent \(\kappa\), and limiting finite spatial measure \(\sigma\). The preceding result at \(j\lambda\) gives, for every fixed \(j=1,2,\ldots\), convergence of
\(\lambda^\kappa\mathbb E(e^{-j\lambda Y}H(Z))\) to \(j^{-\kappa}\sigma(H)\), uniformly for \(\|H\|_\infty\le1\). These are the transforms of \(m_\kappa(dx)=x^{\kappa-1}dx/\Gamma(\kappa)\). A continuous compactly supported function \(F\) on \([0,\infty)\) is uniformly approximated with weighted error \(\delta e^{-x}\) by finite linear combinations of \(e^{-jx}\), \(j\ge1\): apply polynomial approximation to \(e^xF(x)\) in the coordinate \(e^{-x}\), continuously extended by zero at that coordinate's zero. The first transform bounds the errors uniformly in \(\lambda\) and \(H\). For \(0\le H\le1\), sandwich \(\mathbf1_{[0,1)}\) by such continuous functions whose \(m_\kappa\)-integrals approach \(1/\Gamma(1+\kappa)\). This yields uniform convergence of \(\lambda^\kappa\mathbb E[\mathbf1_{\{\lambda Y<1\}}H(Z)]\) to \(\sigma(H)/\Gamma(1+\kappa)\). Now use \(H=1\) and divide by the positive leading probabilities, proving (1) and (2).

For connected \(D\), simplicity of the ground state follows from the strictly positive killed heat kernel on connected \(D\), and \(\Phi_C=a_C h_C\) for \(a_C>0\). Substituting this into (1) and the Brownian constant gives (3). In the plane put \(\omega=2\pi-\theta\), \(p=\pi/\omega=2\rho\), and use unnormalized \(h(r,\phi)=r^p\sin(p\phi)\) for \(0<\phi<\omega\). Polar Gaussian integration gives
\[
 \langle1,h\rangle=\frac{2^{p/2}\Gamma(1+p/2)}{2\pi}\frac2p,\qquad
 \|h\|_2^2=\frac{2^p\Gamma(1+p)}{2\pi}\frac{\omega}{2}.
\]
In (3) this yields \(\pi p^2\omega/4=\pi^3/(4\omega)\).

**Priority calibration.** On Lipschitz angular domains, the Brownian-motion endpoint assertion in (2) also follows from the [earlier campaign conditional meander theorem](meyre-werner-brownian-cone-occupation-meander.md), which treats the whole path. Here the new claims are the exact bridge equivalent and midpoint law, with additional angular scope in the Brownian counterpart. Earlier literature cited in the companion treats Brownian-motion lower tails, not this Brownian-bridge leading constant. Searches on bridge occupation in cones, sectors, and wedges located the classical half-space bridge case and exact laws for one-dimensional level crossings, but no matching multivariate leading-constant or simultaneous soft-conditioning result. No first-proof claim is made for the time-change representation or hard-conditioned cone meanders and excursions.
