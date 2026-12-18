# Finite-time blow-up in Kiselev's higher-dimensional CLM model for every nonzero even kernel

Consider
\[
 \partial_t\omega=\omega\,C\omega
 \qquad\text{on }\mathbb R^d,\quad d\ge2 .
 \tag{1}
\]
Let \(C\) be a nonzero real even homogeneous convolution Calderón–Zygmund operator, with principal-value kernel \(K(x)=|x|^{-d}\Omega(x/|x|)\), \(\Omega\) real, even, smooth, and of spherical mean zero. More generally the argument applies to a real self-adjoint smooth homogeneous order-zero multiplier whose symbol is positive in some direction, allowing an identity term.

**Theorem.** There exist nonnegative \(C_c^\infty\) initial data, supported in any prescribed open ball, such that the maximal smooth solution of (1) has finite lifespan and its \(L^\infty\) norm is unbounded as that lifespan ends. In fact this holds for any nonnegative nonzero compactly supported smooth \(\omega_0\) with \(E_0=\int\omega_0 C\omega_0>0\). For \(M_0=\int\omega_0\), the lifespan is at most \(M_0/E_0\).

This is a **nonnegative compact-data strengthening** of the two-dimensional blow-up result for [Kiselev's Problem 6, in Grafakos et al., *Some Problems in Harmonic Analysis*, p.7](https://arxiv.org/pdf/1701.06637#page=7), not a new resolution of its unrestricted existential question. [Bianchini–Elgindi, arXiv:2407.16450 §2.1.3](https://arxiv.org/pdf/2407.16450#page=4) explicitly answered the latter for \(R_1R_2\) with sign-changing rapidly decaying data, using an adjoint-weight/Jensen criterion (Theorem 2.1), with a broad analytic-data consequence on the torus in Corollary 2.2. Their Theorem 3.1 also proves nonnegative compact-data blow-up for a distinct, mass-dissipative operator \(R_1^2\), outside the positive-symbol condition used here. The present result gives a simple uniform criterion \(\int\omega_0 C\omega_0>0\), quantitative lifespan, and nonnegative compactly supported examples for **every** nonzero smooth real-even homogeneous mean-zero CZ kernel, including \(R_1R_2\). The latter operator appears in [Constantin–Sun (2010), (257), (260), (262)](https://arxiv.org/pdf/1009.0249#page=31), but their scalar equation (274) uses \(C=-A^2\); that dissipative case or their coupled system is not addressed here. The mean-payoff calculation is standard for symmetric replicator equations; see [Kryven–Magnanini (June 2026), Theorem 3.8](https://arxiv.org/pdf/2606.22967#page=8) for Mercer integral kernels and gelation. This proof does not cover all non-self-adjoint kernels.

## 1. Mass curvature forces finite-time breakdown

For an integer \(s>d/2+1\), the right side of (1) is locally Lipschitz on \(H^s\), by the Sobolev algebra property and \(H^s\) boundedness of \(C\). The \(H^s\) solution is continuous in space and satisfies pointwise
\[
 \omega(t,x)=\omega_0(x)\exp\!\left(\int_0^t C\omega(u,x)\,du\right),
\]
so it remains nonnegative and supported in the same compact set. Define \(M=\int\omega>0\) and \(E=\int\omega C\omega\). Differentiating the compactly supported integral and using self-adjointness on \(L^2\),
\[
 M'=E,\qquad E'=2\int\omega(C\omega)^2,\qquad ME'\ge2E^2 .
 \tag{2}
\]
The last inequality is Cauchy–Schwarz with measure \(\omega\,dx\). Thus \((E/M^2)'\ge0\); if \(E_0>0\), then
\[
 \left(\frac1M\right)'=-\frac{E}{M^2}\le-\frac{E_0}{M_0^2}.
\]
A smooth solution consequently cannot exist beyond \(M_0/E_0\). This calculation also gives \(\omega\mapsto\omega/M\) as a symmetric replicator flow under the time change \(ds=M\,dt\), in which the mean payoff \(E/M^2\) is increasing. No pointwise lower bound on \(C\omega\) is used.

To verify the claimed blow-up norm, suppose \(\|\omega(t)\|_\infty\le A\) on the finite lifespan. For \(0<\gamma<\min(1,s-d/2)\), the near/middle/far decomposition of the kernel, using cancellation on spheres at small radii, gives
\[
 \|C\omega(t)\|_\infty
 \le C_1\Bigl(\delta^\gamma[\omega(t)]_{C^\gamma}
              + A\log(1/\delta)+\|\omega(t)\|_2+A\Bigr)
 \quad (0<\delta<1/2).
\]
Indeed use \(\omega(x-y)-\omega(x)\) for \(|y|<\delta\); use the \(L^\infty\) bound for \(\delta<|y|<1\), and Cauchy–Schwarz for \(|y|\ge1\) where \(K\in L^2\). The \(A\) term also covers any identity part. Fixed spatial support bounds \(\|\omega(t)\|_2\) by a fixed multiple of \(A\). By Sobolev embedding choose \(\delta\) proportional to \((e+\|\omega(t)\|_{H^s})^{-1/\gamma}\), obtaining
\(\|C\omega(t)\|_\infty\le C_{A,\omega_0}(1+\log(e+\|\omega(t)\|_{H^s}))\).
The usual tame Sobolev product bound for \(\omega\,C\omega\), together with \(\|C\omega\|_{H^s}\le C\|\omega\|_{H^s}\), bounds the derivative of \(Y=e+\|\omega\|_{H^s}\) above by \(C_{A,\omega_0}Y(1+\log Y)\). This cannot diverge at a finite time, contradicting the \(H^s\) continuation criterion. Thus the essential supremum is unbounded. Higher Sobolev norms obey the same continuation bound under bounded supremum (or by the tame estimate on any compact subinterval of the \(H^s\) lifespan), so smooth data and smooth lifespan are consistent.

## 2. Positive initial energy with nonnegative smooth data

For a real even nonzero homogeneous mean-zero kernel, its degree-zero multiplier \(m\) is continuous, real, even and nonzero on the sphere. Its spherical mean is zero: rotation-averaging the homogeneous principal-value distribution gives zero by the angular cancellation, and the Fourier transform commutes with this average. Hence \(m(e)>0\) for some unit vector \(e\). The following construction applies to any such direction, even without the mean-zero assumption.

Take nonnegative nonzero compact smooth functions \(\phi\) on \(\mathbb R\) and \(\psi\) on \(e^\perp\simeq\mathbb R^{d-1}\), and let
\[
 f_R(x)=\phi(x\cdot e)\,\psi\bigl((x-(x\cdot e)e)/R\bigr).
\]
After the transverse Fourier change of variables \(z=R\xi_\perp\), Plancherel gives
\[
 \frac{\langle f_R,Cf_R\rangle}{\|f_R\|_2^2}
 =
 \frac{\displaystyle\int m(\lambda e+z/R)|\widehat\phi(\lambda)|^2
                                       |\widehat\psi(z)|^2\,d\lambda\,dz}
      {\displaystyle\int|\widehat\phi(\lambda)|^2|\widehat\psi(z)|^2\,d\lambda\,dz}
 \ \longrightarrow\ m(e)>0 .
\]
For \(\lambda\ne0\) the integrand multiplier tends to \(m(\operatorname{sgn}(\lambda)e)=m(e)\), and dominated convergence applies. Translation and positive isotropic dilation preserve the sign of this quadratic form because the multiplier is homogeneous of order zero, so some such datum can be supported in any prescribed open ball. For \(R_1R_2\) specifically use \(e=(1,-1)/\sqrt2\), where its symbol \(-\xi_1\xi_2/|\xi|^2\) equals \(1/2\). The requisite positivity is stable under sufficiently small \(L^2\) perturbations within the nonnegative class.