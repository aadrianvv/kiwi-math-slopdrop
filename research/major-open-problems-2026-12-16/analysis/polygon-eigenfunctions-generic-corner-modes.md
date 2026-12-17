# Generic excitation of every angular corner mode by an interior potential

Let \(\Omega\) be a bounded connected planar Lipschitz polygon. Assign Dirichlet or Neumann conditions to finitely many relatively open straight boundary segments, using the usual form realization. Include both geometric vertices and any boundary-condition switches along a straight side in the finite list of corners; each has local sector opening \(0<\omega_c<2\pi\), with \(\omega_c=\pi\) at a straight switch. Fix a reference real bounded potential \(V_*\) that is constant in a neighborhood of each corner. Fix **any** nonempty open ball \(U\Subset\Omega\), and let
\[
 \mathcal V=V_*+\{W\in L^\infty(\Omega,\mathbb R):W=0\text{ a.e. outside }U\}
\]
with the \(L^\infty\) norm topology.

**Theorem.** For a residual set of \(V\in\mathcal V\), every eigenvalue of \(H_V=-\Delta+V\) is simple, and in every nonzero eigenfunction every allowed angular Bessel coefficient at **every** corner is nonzero. Here allowed modes are the full separated angular modes for the corresponding boundary pair, including the constant mode at a Neumann–Neumann corner. Perturbations are supported only in \(U\); the domain, boundary conditions, and coefficients near every corner are unchanged. In particular each eigenfunction fails \(H^2\) locally at every corner that has an angular exponent in \((0,1)\), such as a reentrant Dirichlet corner or a straight Dirichlet–Neumann switch.

This addresses the role of corner singular functions for higher eigenstates in a generic fixed-domain setting, as raised in [Kříž's 2012 OTAMP problem](https://nsa.fjfi.cvut.cz/problems/02_OTAMP_2012/2012-04/2012-04_OTAMP_Kriz.pdf). The specific L-shaped waveguide ground-state question has the elementary affirmative clarification in §5. The theorem does not assert that the unperturbed Laplacian on every polygon has all corner modes nonzero.

## 1. Angular modes and the corner test

Near a corner \(c\), use local coordinates \(0<r<R_0,\ 0<\theta<\omega_c\), with local constant potential \(v_c\). This neighborhood can be chosen disjoint from \(\overline U\). Let \(\phi_\nu\) be one normalized angular eigenfunction of \(-d^2/d\theta^2\) on \((0,\omega_c)\) with the imposed endpoint conditions, of eigenvalue \(\nu^2\). These are the standard sines or cosines: positive integral multiples of \(\pi/\omega_c\) for Dirichlet–Dirichlet, nonnegative integral multiples for Neumann–Neumann, and positive half-integral multiples for a mixed pair. Each angular eigenvalue is simple. Define the regular radial solution by
\[
 B_\nu(\kappa,r)=r^\nu\sum_{\ell=0}^\infty
 \frac{(-\kappa r^2/4)^\ell}{\ell!\,(\nu+1)\cdots(\nu+\ell)}
 \tag{1}
\]
with the empty product understood as one. It solves the radial Bessel equation
\(B''+r^{-1}B'+(\kappa-\nu^2/r^2)B=0\) and has leading term \(r^\nu\), also for \(\nu=0\) and nonpositive \(\kappa\).

For an eigenfunction \(\psi\) at energy \(\lambda\), its angular projection \(u_\nu(r)=\int_0^{\omega_c}\psi(r,\theta)\phi_\nu(\theta)\,d\theta\) satisfies the same radial equation for \(\kappa=\lambda-v_c\). Derive this by the weak eigenfunction equation tested with an angular eigenfunction times a radially compactly supported test; in the angular integration by parts the boundary term vanishes from the eigenfunction's Dirichlet trace or the angular mode's Neumann derivative. The coefficient is characterized by
\[
 u_\nu(r)=C_{c,\nu}(\psi)\,B_\nu(\lambda-v_c,r). \tag{2}
\]
Indeed the \(H^1\) form membership implies \(\int_0^{R_0}|u_\nu'(r)|^2r\,dr<\infty\). The second radial solution has leading \(r^{-\nu}\) for \(\nu>0\), or \(\log r\) for \(\nu=0\), and is excluded by this energy condition. This gives (2) mode by mode without assuming pointwise convergence of a full angular series.

Fix a base energy \(\lambda_0\), choose \(0<\rho_1<\rho_2<R<R_0\), and choose a nonzero smooth nonnegative radial bump \(\chi\) supported in \((\rho_1,\rho_2)\). Define a real \(L^2\) test on the polygon by
\[
 a_c(r,\theta)=\chi(r)B_\nu(\lambda_0-v_c,r)\phi_\nu(\theta)
\]
in the corner neighborhood, zero elsewhere. By (2), for \(\lambda\) near \(\lambda_0\),
\(\langle a_c,\psi\rangle=J(\lambda) C_{c,\nu}(\psi)\), where
\[
 J(\lambda)=\int\chi(r)B_\nu(\lambda_0-v_c,r)B_\nu(\lambda-v_c,r)\,r\,dr,
 \qquad J(\lambda_0)>0 . \tag{3}
\]
The strict positivity follows from the nonzero radial solution, with isolated zeros, and continuity gives local persistence. Thus a **fixed** \(L^2\) test detects vanishing of the coefficient along an eigenbranch, even as the energy changes.

## 2. A simple eigenvalue cannot be stably missing any mode

Fix \(V\in\mathcal V\) and a simple eigenvalue \(\lambda_0\) with real normalized eigenfunction \(\psi\) whose chosen coefficient vanishes. By (3), \(a_c\perp\psi\). Let \(g\) be the reduced resolvent applied to \(a_c\); it is a real vector in the operator domain, orthogonal to \(\psi\), and satisfies
\[
 (H_V-\lambda_0)g=a_c. \tag{4}
\]
Under a real bounded perturbation \(W\) supported in \(U\), choose the real normalized eigenbranch with derivative orthogonal to \(\psi\). Analytic perturbation of a simple isolated eigenvalue gives
\[
 \left.\frac{d}{dt}\right|_0 \langle a_c,\psi(V+tW)\rangle
   =-\int_U W\,\psi\,g . \tag{5}
\]
The term from the eigenvalue derivative does not appear because \(a_c\perp\psi\) and the resolvent is reduced.

Suppose (5) were zero for every \(W\in C_0^\infty(U,\mathbb R)\). Then \(\psi g=0\) there. Interior elliptic regularity makes both vectors continuous locally (they are locally \(H^2\) away from the corner), and unique continuation for bounded real Schrödinger potentials ensures \(\psi\) is nonzero on some nonempty subball of \(U\). Hence \(g\) vanishes on that subball. We choose \(R\) above sufficiently small that \(\Omega\setminus\overline{B(c,R)}\) is connected: within the larger straight sector at the corner, any path across a smaller removed disk can be rerouted along a slightly larger circular arc within the sector. This outer domain contains \(U\) and avoids the support of \(a_c\). By (4) and interior unique continuation, \(g=0\) throughout the outer domain.

Now use the local homogeneous regular mode as a graph-domain test:
\[
 h(r,\theta)=\widetilde\chi(r)B_\nu(\lambda_0-v_c,r)\phi_\nu(\theta),
\]
where \(\widetilde\chi=1\) through radius \(R\), vanishes before \(R_0\), and changes only for \(r>R\). The vector \(h\) belongs to the mixed Laplacian form and operator domains. The regular mode has finite \(H^1\) energy at the vertex, including at \(\nu=0\), has the prescribed Dirichlet traces and Neumann side derivatives, and \(\Delta h\) is square integrable by its exact equation and the smooth cutoff away from zero. To justify the weak boundary identity at the vertex, first test away from it and then approximate in form norm: truncate a test function to bounded values and cut out the vertex by logarithmic cutoffs whose gradient \(L^2\) norm tends to zero. This preserves its Dirichlet traces. Thus no point-supported boundary functional appears. Since \(V=v_c\) in its support, \((H_V-\lambda_0)h\) is supported only for \(r>R\), where \(g=0\). Self-adjointness in (4) now contradicts (3):
\[
 0<J(\lambda_0)=\langle a_c,h\rangle
  =\langle g,(H_V-\lambda_0)h\rangle=0.
\]
Therefore some interior-supported smooth \(W\) makes (5) nonzero. An arbitrarily small perturbation along that direction produces a nonzero coefficient while the eigenvalue stays simple. This argument uses an arbitrary selected corner and angular mode; no independence of different coefficient derivatives is needed.

## 3. Baire argument and simplicity with local perturbations

The form embedding is compact on the bounded polygon, so the eigenvalues have finite multiplicities and can be ordered. Simplicity of any finite initial set is open by bounded perturbation theory and min–max. It is also dense under variations supported in \(U\). Indeed if a multiple eigenspace had scalar compression for every multiplication by a smooth real \(W\) supported in \(U\), take two orthogonal real eigenvectors \(u,v\) in it. Then \(\int Wuv=0\) for all such \(W\), so \(uv=0\) on \(U\); continuity and unique continuation for both eigenvectors contradict this. Thus a \(W\) exists with nonscalar compression, which splits the cluster at first order by finite-dimensional analytic perturbation of the isolated eigenspace. In a fixed finite spectral window containing all desired eigenvalues and ending in a gap, repeat with sufficiently small perturbations, never recombining already separated clusters. The sum of squares of cluster multiplicities strictly decreases at each step, so this requires finitely many steps.

At a simple eigenvalue, the condition that its given coefficient is nonzero is open: choose the fixed test (3), and use continuity of the eigenvalue and its one-dimensional eigenspace under norm perturbations. By §2 it is dense among the nearby potentials with simple eigenvalue. For each integer \(J\), impose simplicity of the first \(J\) eigenvalues and nonvanishing of the first \(J\) angular coefficients at every corner for each of those eigenvalues (order the modes starting with the constant mode when present). This is a finite set of open conditions, jointly dense by the preceding finite perturbations. Their intersection over all \(J\) gives the asserted residual set.

## 4. The singularity implication

If \(0<\nu<1\) occurs at a corner and \(C_{c,\nu}(\psi)\ne0\), the second radial derivative of the projected mode has leading term \(C_{c,\nu}(\psi)\nu(\nu-1)r^{\nu-2}\). It is not square integrable with weight \(r\,dr\). If \(\psi\) were \(H^2\) in a neighborhood of this corner, its radial second derivative would be square integrable on the sector (it is the unit radial quadratic form of the Hessian), and angular projection would preserve square integrability by Cauchy–Schwarz. Thus \(\psi\) cannot be locally \(H^2\). Smooth modes with integer exponents are included in the nonvanishing theorem but are not claimed singular on that account.

## 5. The L-shaped ground-state question and prior

In the standard Dirichlet L-shaped guide the discrete ground state can be chosen strictly positive by positivity of the first eigenfunction. The leading Dirichlet angular mode \(\sin(\pi\theta/\omega_c)\) is positive in the sector. Its angular integral against the ground state is strictly positive for small radii, and \(B_{\pi/\omega_c}(\lambda,r)>0\) there; hence the principal singular coefficient is positive. Also the ordinary Guseva test with a **nonnegative** nontrivial radial cutoff is pointwise nonnegative and positive on an open sector portion, so its scalar product with this ground state is strictly positive. If the cutoff is allowed to change sign arbitrarily on its transition annulus, the scalar product can instead be forced to vanish by adding a multiple of an annular bump; the intrinsic coefficient assertion is independent of this ambiguity.

The ground-state principal-mode fact is part of the local Dirichlet analysis in [Whitton, *Corner regularity of Laplacian eigenfunctions*, Theorem 1.2](https://arxiv.org/abs/2610.09095); it is not our novelty claim. That paper also gives examples of vanishing higher-state leading coefficients due to symmetry. The local separated modes and the classical corner-domain behavior are standard (compare Grisvard, *Elliptic Problems in Nonsmooth Domains*). The new assertion here is simultaneous generic nonvanishing of **all** corner coefficients for **all** eigenstates, on a fixed polygon, even allowing mixed boundary data and perturbing only in an arbitrarily small predetermined interior ball. Targeted searches for this form of generic corner excitation and the original OTAMP question did not locate a matching result.
