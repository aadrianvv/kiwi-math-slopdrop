# Both fixed-shape Brownian Pascal principles fail on an open dense set of convex bodies

Same-package companion to [the sausage](peres-sousi-wiener-sausage-pascal-fails-near-ball.md) and [the uniform-start exit](drewitz-sousi-sun-exit-pascal-fails-near-ball.md) counterexamples. Let \(\mathcal C_d\) be the space of bounded smooth strictly convex bodies in \(\mathbb R^d\) with all principal curvatures positive, in the \(C^\infty\) topology on support functions. For every \(d\ge2\) there is an open dense subset of \(\mathcal C_d\) where **both** of the fixed-shape principles in [Drewitz–Sousi–Sun, §5](https://arxiv.org/pdf/1110.5592#page=17) fail, each at some finite time and for a smooth deterministic path. The perturbing paths and times are not required to be the same. This is a genericity conclusion in \(\mathcal C_d\), not a classification of all exceptional shapes.

## 1. Two nonzero-flux tests

Write \(n\) for the outward normal of the body. For the sausage, define
\[
 I_{\rm ext}(D)=\int_{\partial D} n\,\partial_n H_D\,dS ,
\]
where \(H_D\) is the exterior harmonic function zero on the boundary and tending to one at infinity for \(d\ge3\), or with \(H_D(x)-\log|x|\) bounded for \(d=2\). For exit, put
\[
 I_{\rm int}(D)=\int_{\partial D} n\,\partial_n\phi_D\,dS ,
\]
where \(\phi_D\) is the positive \(L^2\)-normalized first Dirichlet eigenfunction. The two linked companion manuscripts prove that the respective nonzero tests imply the failure with smooth paths, and they exhibit a member of \(\mathcal C_d\) passing each test. It suffices to show these vector functions are continuous and real-analytic along Minkowski interpolations.

## 2. Boundary parametrization and energy analyticity

Given \(D_0,D_1\in\mathcal C_d\), translate them separately so that the origin is in each interior (fluxes are translation invariant). Their Minkowski interpolation has support function \(h_t=(1-t)h_0+th_1\). Its boundary normal parametrization is
\(z_t(u)=h_t(u)u+\nabla_{\mathbb S}h_t(u)\) for \(u\) on the unit sphere; \(z_t\) depends affinely on \(t\), and the outward normal there is exactly \(u\). The support Hessians \(\nabla_{\mathbb S}^2h_t+h_tI\) are uniformly positive on \([0,1]\), and stay positive on a slightly larger interval. Fix \(t_0\) in this interval. In a tubular neighborhood of \(\partial D_{t_0}\), extend the displacement \(z_1(u)-z_0(u)\) as a smooth vector field \(V\), constant along the normal near the boundary and compactly supported after a collar cutoff. Then \(\Phi_t=\mathrm{Id}+(t-t_0)V\) is a global smooth diffeomorphism locally in \(t\), carrying \(D_{t_0}\) and its exterior onto the corresponding domains at \(t\), and carrying each boundary point with normal \(u\) to another point with that same normal. The pulled-back Dirichlet matrix
\[
 A_t=\det(D\Phi_t)\,(D\Phi_t)^{-1}(D\Phi_t)^{-\mathsf T}
\]
and Jacobian \(J_t=\det(D\Phi_t)>0\) depend real-analytically on \(t\) in the sup norm (by the matrix Neumann series) and the form remains uniformly coercive. The diffeomorphisms are the identity outside a common bounded neighborhood of the bodies. These constructions also give continuous, uniformly small coefficient perturbations for any \(C^2\)-small perturbation of a support function, by using the difference of the two normal parametrizations as the boundary displacement.

## 3. Exterior flux

On the fixed exterior \(\Omega=\mathbb R^d\setminus\overline{D_{t_0}}\), let \(\mathcal H\) be the completion of \(C_c^\infty(\Omega)\) with gradient norm. It embeds continuously into \(L^2\) on every fixed bounded region: extend functions by zero inside \(D_{t_0}\) and use Poincaré on a ball containing that region and a positive-volume subset of \(D_{t_0}\). For \(d\ge3\), take a fixed smooth compactly supported function \(q\) equal to one on a boundary collar. The hitting potential \(1-H_{D_t}\) pulled back to \(\Omega\) is \(q+w_t\), where \(w_t\in\mathcal H\) solves
\[
 \int A_t\nabla w_t\cdot\nabla v=-\int A_t\nabla q\cdot\nabla v\qquad (v\in\mathcal H).
\]
Coercivity and the analytic bounded-inverse theorem give analytic dependence in \(\mathcal H\). This weak solution is the classical hitting potential: it is harmonic with boundary value one and vanishes at infinity, the latter by the homogeneous Sobolev inequality and the exterior harmonic mean-value estimate.

In \(d=2\), instead take \(q\) zero on a large fixed neighborhood of every body and equal to \(\log|x|\) outside a larger ball. The support of \(\Delta q\) is outside the diffeomorphism collars. The pulled-back logarithmic harmonic function is \(q+w_t\), with
\[
 \int A_t\nabla w_t\cdot\nabla v=\int \Delta q\,v,
\]
a bounded compactly supported functional on \(\mathcal H\). This again depends analytically in energy. The solution really has the desired normalization at infinity: \(w_t\) is harmonic outside a fixed disk and has finite Dirichlet energy, so its exterior Fourier expansion has neither a logarithmic term nor a positive radial-power mode. It is consequently bounded and converges to a constant there. This is enough for the logarithmic harmonic function in the sausage test.

For the \(j\)-th component of \(I_{\rm ext}\), choose on \(\Omega\) a fixed smooth compactly supported extension \(g_j\) of the boundary normal component \(u_j\). As the normal parameter is preserved by \(\Phi_t\), the physical extension is \(g_j\circ\Phi_t^{-1}\). Green's formula writes the flux as
\[
 -\int_\Omega A_t\nabla(H_{D_t}\circ\Phi_t)\cdot\nabla g_j .
\]
The minus sign is the external domain's normal convention. This expression depends analytically by the energy result (the fixed non-finite-energy planar logarithm is paired only on the compact support of \(g_j\)). The same coercive comparison gives continuity under the small support perturbations of §2.

## 4. Interior flux and genericity

On the fixed interior, the pulled-back Dirichlet eigenproblem is \(\mathcal L_t\psi=\lambda J_t\psi\), where \(\mathcal L_t\) is the weak Dirichlet operator of \(A_t\). The compact self-adjoint positive operator
\[
 K_t=M_{\sqrt{J_t}}\mathcal L_t^{-1}M_{\sqrt{J_t}}\quad\text{on }L^2(D_{t_0})
\]
is analytic (the inverse taken from \(H^{-1}\) to \(H^1_0\), composed with the usual inclusions); its largest eigenvalue \(1/\lambda_1(t)\) is simple. A Riesz contour around it gives analytic local dependence of its eigenprojection, so choosing the positive normalized eigenvector gives an analytic pulled-back ground state in \(L^2\), and in \(H^1_0\) by its eigen-equation. With the fixed boundary extension \(g_j\) now on the interior, Green's formula is
\[
 (I_{\rm int})_j
 =\int_{D_{t_0}} A_t\nabla\psi_t\cdot\nabla g_j
       -\lambda_1(t)\int_{D_{t_0}} J_t\psi_t g_j .
\]
This yields analyticity and, by the same coefficient and simple-eigenvalue estimates, continuity.

For each flux choose \(D_1\) to be its explicit nonzero witness, and fix a scalar component nonzero at \(t=1\). For *every* \(D_0\), this component is a nontrivial analytic function of the interpolating parameter, so cannot vanish on any interval neighboring zero (indeed a zero there is isolated). Hence the set of bodies where the vector flux is nonzero is dense. By continuity it is open. Intersect the two open dense sets and apply the two flux tests. This proves the claimed simultaneous generic failure.