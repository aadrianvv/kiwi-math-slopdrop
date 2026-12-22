# Critical Moser–Trudinger extremals on periodic planar domains

Research draft, 17 December 2026. Independent proof audit passed; final priority checking remains separate. The problem addressed is critical exponential attainment, not attainment for every fixed finite power. Battaglia–Mancini proved the straight-strip result in 2013, and discussed in their last remarks the obstacles to using their proof under other symmetries.

## Theorem

Let \(\Omega\subsetneq\mathbb R^2\) be a connected nonempty open set invariant under a lattice of translations \(\Gamma\) of rank one or two. Suppose the quotient \(Q=\Omega/\Gamma\) is a \(C^2\) domain with compact closure and nonempty boundary in its flat cylinder or torus. Thus for rank one the domain is bounded in the transverse direction; for rank two the theorem includes smooth, doubly periodic perforated planes. No reflection, monotone cross-section, or simple connectedness is assumed.

Write
\[
 E(u)=\int_\Omega|\nabla u|^2,\qquad
 J(u)=\int_\Omega(e^{4\pi u^2}-1),\qquad
 S(\Omega)=\sup_{u\in H^1_0(\Omega),\ E(u)\le1}J(u).
\]
Then \(S(\Omega)\) is finite and attained. Every maximizing sequence has a subsequence converging strongly in \(H^1_0(\Omega)\) after translations by elements of \(\Gamma\).

## 1. The bottom of the spectrum and strict exclusion of diffuse tests

Let \(\lambda>0\) and \(\phi>0\) be the lowest Dirichlet eigenvalue and a positive eigenfunction on the connected compact quotient, and lift \(\phi\) periodically. The positivity of \(\lambda\) uses the nonempty Dirichlet boundary. For compactly supported smooth \(a\) (which need not vanish on the physical boundary), the eigenfunction identity gives
\[
 \int_\Omega|\nabla(\phi a)|^2
 =\lambda\int_\Omega\phi^2 a^2+\int_\Omega\phi^2|\nabla a|^2. \tag{1}
\]
This follows by expanding the gradient and testing the eigenfunction equation against \(\phi a^2\). Taking \(a=u/\phi\) for \(u\in C_c^\infty(\Omega)\) proves global Poincaré with constant \(\lambda\). Compact slow envelopes in the unbounded directions in (1) show that this \(\lambda\) is exactly the bottom of the Dirichlet spectrum (the test functions below do so explicitly). In particular \(E^{1/2}\) and the \(H^1_0\) norm are equivalent. The critical inequality \(S(\Omega)<\infty\) follows from [Battaglia–Mancini, Theorem 1.2](https://arxiv.org/abs/1307.0746).

In fact,
\[
 S(\Omega)>4\pi/\lambda. \tag{2}
\]
For rank one, use \(w_R(x,y)=\phi(x,y)\eta(x/R)\), where \(x\) is in the periodic direction and \(\eta\) is a nonzero compactly supported smooth envelope; this envelope can be multiplied by a transverse cutoff equal to one on the fixed strip. Periodicity implies \(M_R=\int w_R^2\asymp R\), \(N_R=\int w_R^4\asymp R\), and \(D_R=\int\phi^2|\nabla\eta(x/R)|^2=O(R^{-1})\), where the gradient acts on the rescaled envelope. Indeed whole cells on a fixed positive-length interval where \(|\eta|\) is bounded below supply the lower terms. For \(v_R=w_R/\sqrt{E(w_R)}\), expand only the first two nonnegative terms of the exponential:
\[
 J(v_R)\ge \frac{4\pi}{\lambda}
 -\frac{4\pi D_R}{\lambda E(w_R)}
 +\frac{8\pi^2 N_R}{E(w_R)^2}.
 \tag{3}
\]
The loss is \(O(R^{-2})\) and the gain is bounded below by \(c/R\).

For rank two, let \(m_j\) be the mean of \(\phi^j\) in a full Euclidean fundamental cell, extending \(\phi\) by zero in its complement. Then \(m_4>m_2^2\) by strict Jensen, since \(\phi^2\) is not constant (a positive constant in \(\Omega\) cannot be an eigenfunction of eigenvalue \(\lambda>0\)). Choose \(\eta\in C_c^\infty(\mathbb R^2)\) so that, with \(A=\int\eta^2\), \(B=\int|\nabla\eta|^2\), \(C=\int\eta^4\), one has \(2\pi(m_4/m_2^2)C>AB\). Such an \(\eta\) follows by cutting off \(e^{-|z|^2/2}\) at large radius: for that Gaussian \(A=B=\pi\), \(C=\pi/2\), giving equality \(2\pi C=AB\) before the strict factor \(m_4/m_2^2\). For \(w_R(z)=\phi(z)\eta(z/R)\), periodic averaging gives
\[
 R^{-2}M_R\to m_2A,\qquad R^{-2}N_R\to m_4 C,\qquad
 D_R\to m_2B .
\]
This averaging follows, for example, by partition into full period cells, uniform continuity of the compact envelopes, and the Riemann sum. In (3) the \(R^{-2}\) coefficient over \(4\pi/\lambda\) is
\[
 \frac{4\pi}{\lambda^2 A^2}
 \left(2\pi\frac{m_4}{m_2^2}C-AB\right)>0.
\]
Thus (2) also holds when both directions are periodic; no effective-mass estimate is used.

## 2. Interior concentration and a strict Green radius bound

Let \(x_0\in\Omega\). The positive Dirichlet Green function \(G(z,x_0)\) for \(-\Delta\) exists and has the usual local expression \(G(z,x_0)=-(2\pi)^{-1}\log|z-x_0|+H(z)\), with \(H\) harmonic near \(x_0\). Its positive superlevel sets are relatively compact. For clarity, write \(p_s\) for the Dirichlet heat kernel of \(\Delta\). The free heat bound gives \(p_s(z,x_0)\le(4\pi s)^{-1}e^{-|z-x_0|^2/(4s)}\). For \(s\ge2\), the semigroup and the Poincaré spectral gap give \(p_s(z,x_0)\le C e^{-\lambda(s-2)}\) using the uniform \(L^2\) norms of the unit-time kernels. Integrating the first bound until \(s=|z-x_0|\) and the second thereafter shows decay of \(G=\int_0^\infty p_s\,ds\) at infinity, uniformly away from the pole. Equivalently this Green function is the increasing limit of Dirichlet Green functions on bounded exhaustions. At each finite boundary point it tends to zero: a tangent exterior disk of positive radius exists by the \(C^2\) hypothesis, and comparison on the exhausting bounded domains bounds \(G\) by the Green function of the disk exterior. The latter is the disk Green function under inversion into the punctured unit disk, and vanishes at the point of tangency. Together these observations give the claimed compactness, including for rank two.

Put \(a_0=e^{2\pi H(x_0)}\). We prove two inequalities:
\[
 \limsup_n J(u_n)\le a_0^2 S(\mathbb D)\quad
 \text{if }u_n\rightharpoonup0,\ E(u_n)\le1,\ |\nabla u_n|^2\,dz\to\delta_{x_0},
 \qquad
 S(\Omega)>a_0^2 S(\mathbb D). \tag{4}
\]
Here and below concentration of the measures means full energy mass at that point, and \(\mathbb D\) is the Euclidean unit disk. These estimates work for multiply connected \(\Omega\).

For the first bound, given a sufficiently large regular \(T>0\), let \(D_T=\{G>T\}\) and \(\rho=e^{-2\pi T}\). A local complex coordinate \(w=(z-x_0)\exp(-2\pi(H(z)+i\widetilde H(z)))\), with a harmonic conjugate \(\widetilde H\) chosen around \(x_0\), maps \(D_T\) conformally onto the disk \(|w|<\rho\). Indeed \(|w|=e^{-2\pi G}\), the derivative at \(x_0\) is nonzero, and globally \(G\) is bounded off every neighborhood of \(x_0\). The inverse coordinate has derivative of modulus \(a_0\) at zero.

For any \(u\in H^1_0(\Omega)\) of energy at most 1, use \(u(w)=v(w)+h(w)\) on that coordinate disk, with \(h\) its harmonic trace extension and \(v\in H^1_0(B_\rho)\). Denote by \(E_o\) the energy outside \(D_T\), and by \(E_h,E_v\) the two interior energies, so \(E_o+E_h+E_v\le1\) by conformal invariance and harmonic orthogonality. Since the flux of \(G\) across every regular \(\{G=t\}\) is 1,
\[
 \int_{\Omega\setminus D_T}|\nabla G|^2=T,\qquad
 h(0)=\int_{\partial D_T}u|\nabla G|\,d\sigma
     =\int_{\Omega\setminus D_T}\nabla u\cdot\nabla G .
\]
The first identity is the coarea formula on \(0<G<T\). In the second the flux measure is normalized angular measure in the \(w\) coordinate, and the last identity is integration by parts on the exterior followed by density in \(H^1_0(\Omega)\). Thus \(|h(0)|\le \sqrt{T E_o}\). Harmonic Fourier expansion on the disk of radius \(\rho\) gives, for \(0<\epsilon<\rho\) and \(|w|\le\epsilon\),
\[
 |h(w)-h(0)|\le \sqrt{c_\epsilon E_h},\qquad
 c_\epsilon=\frac1\pi\sum_{k\ge1}\frac{(\epsilon/\rho)^{2k}}k\longrightarrow0.
\]
In fact the two real coefficients in the mode \(k\) have energy \(\pi k\) times their squared Euclidean norm; Cauchy–Schwarz gives precisely this sum. A second Cauchy–Schwarz yields \(|h(w)|\le M=\sqrt{(T+c_\epsilon)(E_o+E_h)}\) in that smaller disk.

On \(|w|<\rho\) replace \(u\) by \(|v|+M\) and extend it radially and harmonically from the boundary value \(M\) at \(\rho\) to zero at \(R_\epsilon=\rho e^{2\pi(T+c_\epsilon)}=e^{2\pi c_\epsilon}\). The extension has energy \(2\pi M^2/\log(R_\epsilon/\rho)=E_o+E_h\), so the entire new function in \(H^1_0(B_{R_\epsilon})\) has energy at most 1, and dominates \(|u|\) for \(|w|\le\epsilon\). Consequently
\[
 \int_{|w(z)|\le\epsilon}(e^{4\pi u(z)^2}-1)\,dz
 \le \left(\sup_{|w|\le\epsilon}|dz/dw|^2\right)R_\epsilon^2 S(\mathbb D).
 \tag{5}
\]
This inequality is uniform over all \(u\) with energy at most 1; in particular no renormalization above the critical exponent or estimates of the pointwise height of \(u_n\) are used.

For a concentrating \(u_n\) the mass of \(J(u_n)\) outside any fixed neighborhood of \(x_0\) tends to zero. To see it, choose a cutoff zero in a smaller neighborhood and one outside the fixed neighborhood. The cutoff sequence has energy tending to zero, by full concentration and strong local \(L^2\) convergence to zero on the fixed transition annulus. For any \(g\) with \(E(g)\le1\), convexity in the squared amplitude gives \(J(g)\le E(g)S(\Omega)\). Apply this to the cutoff. Passing \(\epsilon\downarrow0\) in (5) now proves the first inequality of (4).

For strictness in (4), let \(V(t)=|\{G>t\}|\). The flux identity and Euclidean isoperimetry give, for almost every \(t>0\),
\[
 -V'(t)=\int_{G=t}\frac1{|\nabla G|}\,d\sigma
 \ge \big(\operatorname{Per}(\{G>t\})\big)^2 \ge 4\pi V(t).
\]
The first inequality is Cauchy–Schwarz with \(\int_{G=t}|\nabla G|\,d\sigma=1\). These identities give local absolute continuity of \(V\) on positive levels by coarea; the critical points of the nonconstant planar harmonic function away from \(x_0\) have area zero. The local coordinate above gives \(e^{4\pi t}V(t)\to\pi a_0^2\) at infinity, so \(V(t)\ge\pi a_0^2e^{-4\pi t}\) for all \(t>0\). The inequality is strict on some whole interval of levels immediately above 0: since \(G>0\) everywhere in the connected domain, \(V(t)\uparrow|\Omega|=\infty\) as \(t\downarrow0\).

Take a nonnegative radial nonincreasing unit-energy extremal \(W\) on the unit disk, from Carleson–Chang and rearrangement. It has nonzero values out to radius 1: a function supported in a concentric subdisk of radius less than 1 could be dilated to increase its integral while preserving energy. The radial function \(F(r)=e^{4\pi W(r)^2}-1\) is nonincreasing with boundary limit zero, and its decrease has positive mass on every interval \((r_0,1)\). Transplant \(W\) to \(\Omega\) as \(U(z)=W(e^{-2\pi G(z,x_0)})\). Flux and coarea preserve its Dirichlet energy:
\[
 \int_\Omega|\nabla U|^2
   = \int_0^\infty (2\pi e^{-2\pi t})^2 |W'(e^{-2\pi t})|^2\,dt
   =2\pi\int_0^1 r|W'(r)|^2\,dr=1.
\]
This identity applies first to smooth compactly supported radial disk functions whose transplanted support is in a compact superlevel; \(H^1_0\) approximation of \(W\), together with global Poincaré, gives the assertion for \(U\). Integrating the layer-set area \(V(-\log r/(2\pi))\) against the decrease measure of \(F\) gives
\[
 J(U)>a_0^2\int_{\mathbb D}(e^{4\pi W^2}-1)=a_0^2S(\mathbb D).
\]
Indeed the area lower bound holds for every \(r\in(0,1)\), is strict close to 1, and the decrease measure of \(F\) charges that interval. This proves (4).

## 3. Boundary concentration and diffuse vanishing

Suppose \(u_n\rightharpoonup0\) has full energy concentration at \(b\in\partial\Omega\). Then \(J(u_n)\to0\). Use the same cutoff argument as after (5) to discard the part outside a small fixed neighborhood. A tangent exterior disk at \(b\) lies in the complement of \(\Omega\); extend by zero into the disk exterior and invert its exterior into \(\mathbb D\setminus\{0\}\). The functions transported lie in \(H^1_0(\mathbb D)\) with unchanged energy, by transporting compactly supported approximants and using the disk Poincaré inequality. The point \(b\) maps to \(p\in\partial\mathbb D\) and the inverse inversion has finite, nonzero derivative near \(p\). For each \(R>1\) extend these functions by zero to \(B_R\) and use a disk conformal map \(\psi_R:\mathbb D\to B_R\) with \(\psi_R(0)=p\). Its derivative at zero has modulus \(R(1-|p|^2/R^2)=R-1/R\). As the fixed neighborhood of \(b\) shrinks, its transformed integral is bounded by the supremum of the transformed Jacobian on the corresponding shrinking neighborhood times \(S(\mathbb D)\). This gives a limiting bound \(|(\mathrm{inv}^{-1})'(p)|^2(R-1/R)^2 S(\mathbb D)\). Letting \(R\downarrow1\) proves the boundary assertion. In particular it applies at the boundary of any hole, not just at an outer wall.

Here is the diffuse case. Suppose there is no nonzero weak limit along any subsequence of translates by \(\Gamma\). Zero extensions are understood. For each fixed \(r>0\),
\[
 \sup_z\int_{B_{2r}(z)} |u_n|^2\longrightarrow0.
 \tag{6}
\]
Otherwise move the centers into a bounded set modulo \(\Gamma\) and apply local Rellich compactness to a subsequence. In rank one the second coordinate of a center is bounded because the balls meet the fixed strip; in rank two a fundamental cell is bounded.

If for every \(r>0\) one has \(\limsup_n\sup_z\int_{B_{2r}(z)}|\nabla u_n|^2=1\), take a diagonal subsequence with \(r\downarrow0\) and move its centers by \(\Gamma\) into a bounded set. A further subsequence concentrates all energy at a single point of \(\overline\Omega\) and has weak limit zero. This case is governed by (4) or the boundary result. In the other case there exist \(r,\delta>0\) such that, for all large \(n\), each ball \(B_{2r}(z)\) carries energy at most \(1-\delta\). Cover the plane by balls \(B_r(z_i)\) whose doubles have bounded overlap and choose smooth cutoffs equal to 1 on the inner balls, supported in \(B_{2r}(z_i)\), with uniform gradient bounds. Write \(w_{n,i}\) for the cut-off zero extensions and \(a_{n,i}=\int|\nabla w_{n,i}|^2\). By (6), the estimate \(|A+B|^2\le(1+\varepsilon)|A|^2+(1+1/\varepsilon)|B|^2\) for a fixed sufficiently small \(\varepsilon\) gives \(a_{n,i}\le1-\delta/2\) uniformly for \(n\) large. Also \(\sum_i a_{n,i}\le C\) from overlap, Poincaré and the unit total energy bound.

Choose \(p>1\) with \(p(1-\delta/2)\le1\), and \(p'=p/(p-1)\). For \(a_{n,i}>0\), scale \(w_{n,i}=\sqrt{a_{n,i}}\,v_{n,i}\). The inequalities
\[
  e^{4\pi a_{n,i}v_{n,i}^2}-1
  \le p a_{n,i}(e^{4\pi v_{n,i}^2/p}-1),
  \qquad (e^{t/p}-1)^p\le e^t-1
\]
and the ordinary disk Moser–Trudinger inequality give
\(\|e^{4\pi w_{n,i}^2}-1\|_{L^p}\le C a_{n,i}\), also valid for \(a_{n,i}=0\). By (6), interpolation and the usual local Sobolev embedding into every finite \(L^s\) in dimension two, \(\sup_i\|w_{n,i}\|_{L^{2p'}}^2\to0\) (use a uniform bound for an exponent strictly larger than \(2p'\)). Finally \(e^t-1-t\le t(e^t-1)\) for \(t\ge0\). Summing Hölder on the covering balls yields
\[
 0\le J(u_n)-4\pi\|u_n\|_2^2
 \le C\left(\sup_i\|w_{n,i}\|_{L^{2p'}}^2\right)\sum_i a_{n,i}
 \longrightarrow0.
\]
Thus \(\limsup J(u_n)\le4\pi/\lambda\) in the diffuse case.

## 4. No splitting when a nonzero weak limit is present

Let \(u_n\) be a maximizing sequence with \(E(u_n)\le1\). The preceding alternatives and (2), (4) show that, after a subsequence and allowed translations, there is a weak limit \(u\ne0\). We may also assume almost-everywhere convergence by local Rellich and diagonalization. Put \(e=E(u)\in(0,1]\).

There is local \(L^1\) convergence of \(e^{4\pi u_n^2}-1\). Indeed \(v_n=u_n-u\) has \(\limsup E(v_n)\le1-e\). Use
\(u_n^2\le(1+\varepsilon)v_n^2+(1+1/\varepsilon)u^2\) with \(\varepsilon>0\) small. Choose the Hölder and uniform-integrability exponents strictly above one and sufficiently close to one so the coefficient multiplying \(v_n^2\), after those powers, times \(E(v_n)\) is at most 1 for \(n\) large. Then the global Moser–Trudinger bound controls the \(v_n\) exponential factor locally. The fixed \(u\) has all finite exponential moments on bounded sets: approximate \(u\) by a bounded compactly supported function with arbitrarily small energy of the remainder, and apply the same elementary square inequality and the critical bound. Hölder gives local uniform integrability, hence the asserted local convergence.

Let \(\chi_R\) be a smooth cutoff equal to zero on \(B_R\), one outside \(B_{2R}\), \(0\le\chi_R\le1\), \(|\nabla\chi_R|\le C/R\). Expanding the cutoff energy using global bounded \(H^1\) gives
\[
 \limsup_n E(\chi_R u_n)\le
 1-\int_{\Omega\cap B_R}|\nabla u|^2+O(R^{-1}).
\]
This is strictly below 1 when \(R\) is sufficiently large, since \(e>0\). Therefore the integral on \(\Omega\setminus B_{2R}\) is bounded by \(E(\chi_R u_n)S(\Omega)\). On the bounded remaining part we have just proved convergence. Let \(R\to\infty\) to obtain
\[
  S(\Omega)\le J(u)+(1-e)S(\Omega).
\]
For \(0<e<1\), strict convexity in the squared amplitude on the positive-measure set \(u\ne0\) implies \(J(u)<eJ(u/\sqrt e)\le eS(\Omega)\), a contradiction. Thus \(e=1\), \(J(u)=S(\Omega)\), and weak convergence with convergence of gradient norms gives strong convergence, also in \(H^1_0\) by Poincaré. This proves the theorem including compactness modulo the lattice.

## Prior and scope

- [Battaglia–Mancini, Remarks on the Moser–Trudinger inequality](https://arxiv.org/pdf/1307.0746), Theorems 1.2 and 3.2 and final remarks (PDF pp. 30–31), is the source of the global inequality on Poincaré domains and the straight-strip extremal. Their proof of strip attainment uses two axis symmetrizations and an explicit bottom spectral value. The present conclusion is the full smooth periodic rank-one/rank-two class; it does not assert attainment for an arbitrary unbounded domain with Poincaré inequality.
- [Carleson–Chang 1986](https://web.math.princeton.edu/~chang/papers.html) gives disk attainment, and [Flucher 1992](https://www.e-periodica.ch/cntmng?pid=com-001%3A1992%3A67%3A%3A34) and [Flucher's monograph](https://doi.org/10.1007/978-3-0348-8687-1) develop the classical Green/Robin concentration and harmonic transplantation mechanisms. We distribute credit to those ideas, and give directly the finite-energy harmonic-trace bound and strict Green-level comparison needed here.
- [Brasco–Briani–Prinari, arXiv:2511.20260](https://arxiv.org/abs/2511.20260), Theorems 6.1 and 7.1, treats exactly related periodic geometries for finite-power Poincaré–Sobolev embeddings. That theorem allows rougher geometric hypotheses but does not concern the critical exponential or its simultaneous diffuse and concentrating failures of compactness.
- Existing whole-plane inequalities with a full \(H^1\) constraint or subcritical gradient bound use a different functional setting. Targeted searches did not locate the full critical Dirichlet-gradient attainment statement on periodic planar domains above. Priority of the combined theorem is provisional; the bubble mechanisms and the straight-strip case are not claimed new.
