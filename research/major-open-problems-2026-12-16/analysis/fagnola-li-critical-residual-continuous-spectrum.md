# Residual and continuous trace-class spectra at critical Gaussian drift

## 1. Statement and priority

Let \((\mathcal T_t)_{t\ge0}\) be an irreducible finite-mode Gaussian quantum Markov semigroup on bosonic Fock space, in the real phase-space conventions of Franco Fagnola and Zheng Li, [*Trace-class spectra of irreducible Gaussian quantum Markov semigroups*, arXiv:2609.06957v2](https://arxiv.org/html/2609.06957v2). Write \(L_*\) for its trace-class generator and \(Z,C,\zeta\) for its drift, diffusion and displacement. Assume **critical drift**, \(s(Z)=0\), with no restriction on the Jordan blocks. Put \(E_t=e^{tZ}\). In the real stable–critical decomposition write \(Z_c=D+N\) on the critical subspace, with \(D\) semisimple of imaginary spectrum, \(N\) nilpotent, and \([D,N]=0\). The space and compact group in the answer are
\[
 W=\{z:\sup_{t\in\mathbb R}|E_tz|<\infty\}
   =\{z_s=0,\ Nz_c=0\},\qquad
 K=\overline{\{E_t|_W:t\in\mathbb R\}}.
\]
In particular \(W\ne0\). For \(z\in W\) define
\[
 q(z)=\int_K (kz)^TC(kz)\,dk,\qquad
 \ell(z)=\int_K\zeta^T kz\,dk,\qquad I(z)=-q(z)/2+i\ell(z).
\]
Here Haar measure has mass one, \(q\) is positive definite, and \(q,\ell\) are \(K\)-invariant. Given a character \(\gamma\) of \(K\), write \(\gamma(E_t|_W)=e^{i\omega_\gamma t}\). The stabilizer \(K_z\) consists of the \(k\) with \(kz=z\).

**Theorem.** The set of eigenvalues of the Banach adjoint of \(L_*\), with the complex-bilinear trace pairing, is exactly
\[
 \mathcal E=\left\{I(z)+i\omega_\gamma:\ z\in W,\ 
                  \gamma\in\widehat K,\quad \gamma|_{K_z}=1\right\}. \tag{1}
\]
At \(z=0\) the only permitted character is the trivial one; the corresponding dual eigenspace at \(\lambda=0\) consists exactly of scalar multiples of the identity. Let \(\mathcal S=\sigma(L_*)\) be the full spectrum in Fagnola–Li's Theorem 1.1, and put
\[
 \mathcal P=
 \begin{cases}
 \{\lambda:\operatorname{Re}\lambda<0\},&
 \text{if a stable subspace is present and }N=0,\\
 \varnothing,&\text{otherwise}.
 \end{cases}
\]
Then the exact point, residual and continuous spectra of the trace-class generator are, respectively,
\[
 \mathcal P,\qquad \mathcal E\setminus\mathcal P,\qquad
 \mathcal S\setminus(\mathcal P\cup\mathcal E). \tag{2}
\]
The residual convention is the authors': injective with nondense range. Approximate point spectrum is not asserted to be disjoint from these types.

**What is new and what is prior.** [Version 1, §6](https://arxiv.org/html/2609.06957v1#S6) posed the nonperiodic critical spectral problem. [Version 2, §1.1 and the sentence after Table 1](https://arxiv.org/html/2609.06957v2#S1.SS1), revised October 6, 2026, already determines the full spectrum in all drift regimes and the entire approximate spectrum for nonperiodic critical drift. It also proves emptiness of the point spectrum in purely critical drift, and identifies the entire zero-drift spectrum as residual. It explicitly leaves both mixed stable–critical point spectrum and the residual/continuous distinction at nonzero periodic drift unsettled. The former is the companion *Trace-class point spectrum for mixed critical Gaussian drift*; this note establishes the latter and the same distinction for every remaining critical drift. No new formula for the full or approximate spectrum is claimed. The periodic orbit construction of bounded dual eigenoperators is already in v2 Theorem 5.4 and Appendix D; the new issue is exact necessity including the boundary, and the restriction to bounded complete orbits in general.

## 2. Gaussian data, distributions and support on bounded complete orbits

The authors' Weyl evolution and Gramian give
\[
 \mathcal T_t(W(z))=\Phi_t(z)W(E_tz),\qquad
 \Phi_t(z)=\exp\!\left(\int_0^t\psi(E_sz)\,ds\right),\qquad
 \psi(z)=-z^TCz/2+i\zeta^Tz,\qquad
 S_1=\int_0^1 E_s^TCE_s\,ds>0. \tag{3}
\]
The strict real Gramian follows from irreducibility in their Proposition 2.2. Indeed the quantum Gramian is strictly positive and on real arguments the extra skew term has zero quadratic form. In particular \(C\) is real positive semidefinite. Averaging the equality defining \(S_1\) over \(K\) gives \(q(z)=\int_K (kz)^TS_1(kz)\,dk>0\) on \(W\setminus\{0\}\). The description of \(W\) follows from exponential backward growth on the stable subspace and polynomial two-sided growth on critical Jordan chains outside \(\ker N\); a fixed real splitting preserves uniform norm comparability.

For a Schwartz function \(f\) of real phase space, let \(A_f\) be the trace-class operator of characteristic function \(f\). The map \(f\mapsto A_f\) is continuous from Schwartz topology to trace norm by [v2, Lemma F.6](https://arxiv.org/html/2609.06957v2#A6). Its image is dense in trace class: it contains rank-one Hermite matrix units, whose characteristic functions are Gaussian times polynomials. In particular for a bounded operator \(X\) the distribution \(\mu_X(f)=\operatorname{Tr}(A_f X)\) is tempered and determines \(X\) injectively.

With this pairing, the adjoint eigenvalue equation is equivalent to \(\mathcal T_t X=e^{\lambda t}X\) for all \(t\ge0\). One direction follows by differentiating the \(C_0\) predual semigroup at zero on the generator domain. For the converse, if the adjoint generator equation holds, differentiate at each \(t\) against a predual vector in the generator domain, solve the scalar ODE, and use density. In terms of the tempered distribution, (3) gives
\[
 \mu_X\!\left(\Phi_t(f\circ E_t)\right)=e^{\lambda t}\mu_X(f)
 \qquad (f\in\mathcal S(\mathbb R^{2d})). \tag{4}
\]
For each fixed \(t\), the test on the left is Schwartz by the Gaussian formula and invertibility of \(E_t\).

We show that a distribution in (4) is supported on \(W\). Take \(f\in C_c^\infty\) with compact support \(L\) disjoint from \(W\). There is \(\delta>0\) such that for each \(y\in L\) either \(|y_s|\ge\delta\) or \(|Ny_c|\ge\delta\). For an integer \(J\le t\), split the backward attenuation into unit intervals:
\[
 \int_{-t}^0(E_s y)^TC(E_s y)\,ds
 \ge \sum_{j=1}^J (E_{-j}y)^T S_1(E_{-j}y)
 \ge c\sum_{j=1}^J |E_{-j}y|^2. \tag{5}
\]
If the stable component is large, \( |e^{-jZ_s}y_s|\ge c e^{\kappa j}|y_s|\) for some \(\kappa>0\), so the sum is at least \(c_\delta J^3\) for large \(J\). If the nilpotent component is large, \(e^{-jD}\) and its inverse are uniformly bounded, and
\[
 \sum_{j=1}^J|e^{-jN}y_c|^2\ge cJ\sum_{r\ge0}J^{2r}|N^ry_c|^2
 \ge c_\delta J^3.
\]
For the first inequality, expand the exponential as a fixed finite polynomial: the normalized Gram matrix of monomials on the grid \(j/J\) converges to their strictly positive \(L^2[0,1]\)-Gram matrix, and the same bound applies to each output coordinate. Norm equivalence for the stable–critical splitting prevents cancellation between the two estimates. Taking \(J=\lfloor t\rfloor\) gives
\(\sup_{y\in L}|\Phi_t(E_{-t}y)|\le e^{-c_Lt^3}\).

On \(E_{-t}L\), every prescribed coordinate weight grows at most exponentially in \(t\). Derivatives of \(\Phi_t\) are \(\Phi_t\) times polynomials in the argument with coefficients polynomial in the accumulated diffusion and displacement; these coefficients also grow at most exponentially since all matrix exponentials do. Chain-rule factors from \(f\circ E_t\) have at most exponential growth. Thus every fixed Schwartz seminorm of \(\Phi_t(f\circ E_t)\) is \(O(e^{-c_Lt^3+C_rt})\). Equation (4) and tempered continuity force \(\mu_X(f)=0\), proving the support assertion.

## 3. Boundedness excludes transverse jets

Let \(g_0(z)=e^{-|z|^2/2}\) be the vacuum characteristic function in the Weyl convention. For any real frequency \(\xi\), \(g_0(z)e^{i\xi\cdot z}\) is the characteristic function of a Weyl-displaced vacuum projector: the Weyl commutation form is nondegenerate, so the displacement realizes every \(\xi\). Consequently the ordinary Fourier transform of \(g_0\mu_X\) is a continuous function bounded by \(\|X\|\). The distributional identification follows by integrating the modulated tests against a Schwartz frequency test; their Schwartz seminorms grow only polynomially in the modulation. This bound works in any fixed real coordinates, including ones adapted to \(W\), without assuming \(W\) symplectic.

Here are the two distribution consequences used below.

1. In coordinates \((x,y)\) with \(W=\{y=0\}\), a tempered distribution supported on \(W\) is a finite sum \(\sum_\alpha U_\alpha(x)\partial_y^\alpha\delta_0(y)\), with tangential tempered \(U_\alpha\). To see this, take a finite-order Schwartz seminorm bounding it. A Schwartz test whose normal jets up to that order vanish on \(W\) has zero pairing: cut it down by a fixed smooth cutoff in \(y/\epsilon\) equal to one near zero, and use the Taylor remainder and the seminorm to get \(O(\epsilon)\). The removed part is zero by support, first for compact tests and then by Schwartz approximation. Fixed compactly supported-in-\(y\) jet extensions give the displayed decomposition. Apply this to \(g_0\mu_X\). After Fourier transformation, testing in the \(x\)-frequency variable by an arbitrary Schwartz function leaves a polynomial in the \(y\)-frequency variable. The bounded Fourier transform makes that polynomial bounded, so every coefficient with \(|\alpha|>0\) vanishes. Division by \(g_0\) on compact tests therefore shows that \(\mu_X\) is the pushforward of a distribution \(U\) on \(W\), with no normal derivatives.
2. If \(\mu_X\) is supported on finitely many points, it is a linear combination of plain point masses. Indeed \(g_0\mu_X\) then has Fourier transform a finite sum of polynomial factors times exponentials with those point frequencies. If a factor has positive degree, restrict to a generic line with distinct projected frequencies and a nonzero leading coefficient of maximal degree. After dividing by that power of the line parameter, boundedness would make a nonzero trigonometric polynomial tend to zero as the parameter tends to infinity. Its Cesàro mean squared modulus tends to a positive number, a contradiction. Undoing \(g_0\) preserves plain point masses.

The second consequence does not imply that every dual eigendistribution is a measure; we use it only when the geometry has already reduced its support to finitely many points.

## 4. Frequency decomposition and exact necessity

On \(W\), \(E_t\) is similar to a direct sum of rotations and identities, \(K\) is a compact torus (possibly trivial), and \(I\) is the Haar average of \(\psi\). On this finite-dimensional polynomial space the same elementary coboundary as in [v2, Lemmas F.2–F.5](https://arxiv.org/html/2609.06957v2#A6) gives a complex polynomial \(F\) with
\[
 \Phi_t(z)=e^{t I(z)+F(E_tz)-F(z)},\qquad z\in W. \tag{6}
\]
Indeed \(\psi(E_tz)\) has finitely many exponential Fourier terms; divide each nonzero-frequency term by \(i\) times its frequency to obtain \(F\), and integrate. This does not require any small-divisor argument.

By the conclusion of §3, (4) descends to tests on \(W\). Multiplying there as \(\nu(f)=U(e^{-F}f)\), it becomes
\[
 \nu\!\left(e^{tI}(f\circ E_t)\right)=e^{\lambda t}\nu(f).
\]
For \(\gamma\in\widehat K\), define \(P_\gamma f(z)=\int_K\overline{\gamma(k)}f(kz)\,dk\). This test transforms under \(E_t\) by the character \(e^{i\omega_\gamma t}\), and \(P_\gamma\) commutes with multiplication by the invariant \(I\). Differentiation of the last display at zero shows
\[
 \operatorname{supp}(\nu\circ P_\gamma)
 \subseteq \{z\in W:\ I(z)+i\omega_\gamma=\lambda\}. \tag{7}
\]
Indeed the distribution is annihilated by multiplication by \(I+i\omega_\gamma-\lambda\), which can be divided out locally wherever nonzero. The character frequencies are injectively parametrized by \(\widehat K\) because the flow is dense in \(K\). Fourier projections exhaust the distribution: torus Fejér means of \(k\mapsto f(k\cdot)\) at the identity converge to \(f\) in \(C_c^\infty(W)\), with all tests in a fixed compact set because \(K\) is compact. Convergence of every derivative is uniform by the approximate identity and the smooth compact group action. Thus if all projected supports lie in one closed set, so does \(\operatorname{supp}\nu\).

Write \(a=\operatorname{Re}\lambda\), \(v=\operatorname{Im}\lambda\), and \(G=\{\omega_\gamma:\gamma\in\widehat K\}\). This is the exact frequency subgroup, not its closure; it is either trivial, discrete cyclic, or dense. The support in (7) is empty when \(a>0\). When \(a=0\), it is at most \(\{0\}\) for every character. Section 3 gives \(\mu_X=c\,\delta_0\), which is exactly the functional of \(X=c\,\mathds1\). So only \(\lambda=0\) occurs on the imaginary axis.

For \(a<0\) set \(Q=-2a\). If \(\ell=0\), (7) requires \(v\in G\). Every such value allows the stated stabilizer criterion: choose on the sphere \(q(z)=Q\) a vector with nonzero projection to every rotation plane. Its stabilizer is trivial, since \(K\) acts faithfully as a closed subgroup of the product of those planar rotations (or is trivial). If \(\ell\ne0\) and \(\dim W=1\), \(K\) is trivial and (7) itself requires \(v=\ell(z)\) at one of the two points \(q(z)=Q\). These are also precisely the criterion in (1).

Suppose now \(\ell\ne0\) and \(\dim W\ge2\). Write \(\|\ell\|_{q,*}=\sup_{q(z)\le1}|\ell(z)|\) and \(M=\sqrt Q\|\ell\|_{q,*}>0\). We claim the exact positive-radius test is
\[
 |v|\le M
 \quad\text{or}\quad
 |v-\omega|<M\ \text{for some }\omega\in G. \tag{8}
\]
The inclusive unshifted interval is obtained on the \(q\)-sphere by the trivial character. For a strict shifted interval with nonzero frequency, split \(W\) orthogonally for \(q\) into the fixed and rotating subspaces; \(\ell\) vanishes on the latter. In the fixed subspace the minimum-\(q\) vector with \(\ell(z)=v-\omega\) uses strictly less than \(Q\); use the remaining positive quadratic budget on a vector in the rotating subspace with all planar components nonzero. This point has trivial stabilizer and realizes (1).

Conversely, if (8) fails, any nonempty locus in (7) has \(\ell(z)=\pm M\). The only such points on the \(q\)-sphere are its two maximizers in the two directions of the \(q\)-dual vector of \(\ell\); they are fixed by \(K\). All support is therefore in these two points, and §3 reduces \(\mu_X\) to a combination of their point masses. At a fixed point (3) is a pure exponential of \(I(z)\); testing separately near the points in (4) leaves only the unshifted values. Those are excluded here by \(|v|>M\). This proves necessity and also proves that shifted endpoints without an overlapping strict or unshifted interval cannot be saved by a distributional derivative. This argument uses no closure of \(G\).

## 5. Realization and the spectral types

If \((z,\gamma)\) satisfy the criterion in (1), form the bounded weak-* integral
\[
 X_{\gamma,z}=\int_K\overline{\gamma(k)}\,e^{F(kz)}W(kz)\,dk .
\]
It is bounded because the weight is continuous on a compact orbit and Weyl operators have norm one. Changing variables \(k\mapsto E_tk\) in (3)–(6) shows \(\mathcal T_t X_{\gamma,z}=e^{t(I(z)+i\omega_\gamma)}X_{\gamma,z}\). It is nonzero: its distribution is integration on the orbit against the pushforward of \(\overline{\gamma(k)}e^{F(kz)}\,dk\). The weight descends to a nowhere-zero continuous function on the orbit \(K/K_z\) because the character is trivial on \(K_z\). Smooth compact tests separate this nonzero finite measure. This establishes sufficiency, including nonfree orbits.

By Hahn–Banach, \(\lambda-L_*\) has nondense range exactly when its adjoint has a nontrivial null vector. The point spectrum \(\mathcal P\) comes from the companion in the mixed case and [v2, Theorems 5.3–5.4 and 6.2–6.3](https://arxiv.org/html/2609.06957v2#S5) in the purely critical case. For a spectral value outside \(\mathcal P\), we have injectivity, and the distinction between nondense and dense nonsurjective range is exactly (2).

For example, for nonzero periodic \(Z\) of least period \(\tau\), \(W\) is the full phase space and \(G=(2\pi/\tau)\mathbb Z\). Here \(q(z)=z^TS_\tau z/\tau\) and \(\ell(z)=b_\tau^Tz/\tau\) in the authors' notation. If \(b_\tau=0\), all the open horizontal half-lines in Theorem 5.4 and the origin are residual, while all nonzero imaginary vertices \(2\pi i n/\tau\) are continuous. If \(b_\tau\ne0\), the residual set is the whole unshifted closed parabola region and the union of the interiors of all shifted parabola regions, with no other points. Thus a shifted boundary point is continuous precisely if it lies in neither that unshifted closed region nor any shifted interior. In both cases these assertions refer to the already-known full periodic spectrum, and there is no predual point spectrum.

The one-dimensional exception is real for nonperiodic drift: take a one-mode Hamiltonian shear \(Z=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)\), \(C=\mathrm{Id}\) and \(\zeta=(1,0)^T\). This drift is symplectic, and the strict quantum diffusion \(C_Z=C>0\) gives an irreducible Gaussian semigroup. Here \(W=\mathbb R(1,0)\); the exact residual set is the parabola \(\{-x^2/2+ix:x\in\mathbb R\}\), not its filled interior. The remainder of the closed left half-plane is continuous, and all of it is approximate point spectrum by v2 Theorem 6.3.
