# A strict mobility cost among transient Poisson Brownian traps

Research manuscript, 19 December 2026. The proof was independently checked within this campaign.

[Mehmet Öz, *Subdiffusivity of Brownian motion among a Poissonian field of moving traps*, arXiv:1709.07618, §6(4), pp. 12–13](https://arxiv.org/pdf/1709.07618#page=12) conjectured that in dimensions \(d\ge3\) the annealed exponential survival rate equals that for an immobile particle, the benchmark given by the Pascal principle. It is strictly larger for every positive particle diffusivity. In fact the rate is strictly increasing with the diffusivity, has a linear-order gain at small diffusivity, and grows with a sharp power at large diffusivity. No exact general value or high-diffusivity leading constant is asserted. The named questions about the path conditioned on survival are different. [Peres–Sousi's Wiener-sausage inequality](https://arxiv.org/abs/1103.6059) gives the nonstrict benchmark without a strict exponential cost. Their paper credits Kesten–Spitzer–Whitman for the expected-sausage asymptotic used below; the finite-horizon Jensen and confinement comparisons are also classical. A targeted search did not find a transient strict rate of this form. The discrete soft-trap invariance principle of [Athreya–Drewitz–Sun](https://arxiv.org/abs/2401.10179) concerns a different question.

## 1. Statement

Let \(\nu>0\) be the intensity of a Poisson trap cloud on \(\mathbb R^d\), \(d\ge3\), with independent trap motions of generator \((\rho/2)\Delta\), \(\rho>0\). Let \(X\) be an independent Brownian particle from zero of generator \((\kappa/2)\Delta\), \(\kappa\ge0\). The particle is killed at its first distance at most \(a>0\) from a trap center. Let
\[
  \Lambda(\kappa)=\lim_{t\to\infty}-t^{-1}\log\mathbb P(\text{survival through }t),\qquad
  \Lambda_0=\nu\rho\,\operatorname{Cap}_{\Delta/2}(B_a).
\]
Here \(\operatorname{Cap}_{\Delta/2}(B_a)=\frac12(d-2)|S^{d-1}|a^{d-2}\), using the generator \(\Delta/2\). The limit exists, \(\Lambda(0)=\Lambda_0\), and \(\Lambda\) is strictly increasing on \([0,\infty)\) and concave. For constants depending on \(d,\nu,\rho,a\), it satisfies
\[
 c\min(1,\kappa)\ \le\ \Lambda(\kappa)-\Lambda_0
 \ \le\ \frac{\Lambda_0}{\rho}\,\kappa,\qquad
 \Lambda(\kappa)\asymp \kappa^{(d-2)/d}\quad(\kappa\to\infty).
 \tag{1}
\]
The sharp-order assertions are separate from the strict answer to the conjecture.

## 2. Positive semigroups and the two energies

Let \(\pi\) be Poisson measure of intensity \(\nu\). In the particle frame the environment has the product semigroup of independent trap Brownian motion and an independent common Brownian translation. The two constituent \(L^2(\pi)\) semigroups are symmetric, commute, and are strongly continuous. For independent motion use the configuration-space heat form, with smooth compactly supported cylinders as a form core and intrinsic gradient
\[
 {\cal E}(F)=\frac12\int \sum_{x\in\eta}|\nabla_x F(\eta)|^2\,d\pi(\eta).
\]
These facts, including the independent-particle realization, are [Kondratiev–Lytvynov–Röckner, *The heat semigroup on configuration spaces*, §2, (2.1)–(2.7), Proposition 2.1 and §8](https://arxiv.org/pdf/math/0211325#page=6), with the time and constant-intensity normalization here. The translation representation \(T_z F(\eta)=F(\eta-z)\) is strongly continuous unitary (first for smooth local cylinders, then by density). The common Brownian translation has form
\[
 {\cal S}(F)=\frac12\sum_{i=1}^d\|D_iF\|_2^2,\qquad
 \|T_z F-F\|_2\le |z|\sqrt{2{\cal S}(F)} ,
 \tag{2}
\]
where \(D_i\) is the infinitesimal generator of the \(i\)-th translation. The inequality follows by integration along a line, or from the joint Fourier spectral theorem for the representation. The commuting semigroups give the un-killed form \(\rho{\cal E}+\kappa{\cal S}\) on the intersection of its finite-energy domains for \(\kappa>0\); for \(\kappa=0\) use \({\cal E}\) only.

For a trap ball \(B_b\), kill on the event \(\eta(B_b)>0\). Equivalently take a bounded Feynman–Kac potential \(m\,\mathbf1_{\{\eta(B_b)>0\}}\) and let \(m\uparrow\infty\). Along the independent paths in the moving frame, a visit to the open ball entails a positive occupation interval; a hit of the boundary strictly before the terminal time is immediately followed by visits to the open ball almost surely, by regularity for the nondegenerate relative Brownian motion of each labeled trap. There are countably many labels, and at a deterministic terminal time the sphere has no points almost surely. Thus the limit is the intended hard survival semigroup, regardless of open or closed ball convention. The monotone convergence theorem for increasing closed nonnegative forms identifies the limit with the form \(\rho{\cal E}+\kappa{\cal S}\) restricted to functions \(F=0\) on \(\{\eta(B_b)>0\}\), on the closure of this finite-energy domain. The limit semigroup is set to zero on the perpendicular space. This conclusion needs no boundary trace assertion about the configuration space.

For any such positive semigroup \(K_t\), the rate of \(\langle1,K_t1\rangle\) is the bottom of its form. Indeed the limit for \(1\) exists and equals the bottom of the support of its scalar spectral measure. It is at least the overall bottom. Conversely for every bounded \(f\),
\[
  0\le \langle f,K_t f\rangle\le\|f\|_\infty^2\langle1,K_t1\rangle .
\]
By the spectral theorem its spectral measure can have no mass strictly below the rate for \(1\). Bounded functions are dense in \(L^2(\pi)\), so their projections to the form subspace are dense there, proving the reverse comparison. The form subspace is nonzero: a smooth product cutoff constructed below is an admissible nonzero function of both finite energies. This proves the claimed variational identification and existence for all the rates used.

At \(\kappa=0\) the Poisson formula for no trap hitting the ball gives survival \(\exp(-\nu\,\mathbb E|W^{b}(\rho t)|)\), where \(W^{b}\) is the standard Brownian Wiener sausage of radius \(b\). The classical expected-volume equivalent \(\mathbb E|W^{b}(u)|/u\to \operatorname{Cap}_{\Delta/2}(B_b)\) is recorded, with the original attribution, in [Peres–Sousi, p. 2](https://arxiv.org/pdf/1103.6059#page=2) and in [van den Berg–Bolthausen–den Hollander, Annals of Mathematics 159, §1](https://annals.math.princeton.edu/wp-content/uploads/annals-v159-n2-p06.pdf#page=2). Write \(\Lambda_0(b)=\nu\rho\,\operatorname{Cap}_{\Delta/2}(B_b)\). We have in particular the static form inequality
\[
   \rho{\cal E}(F)\ge \Lambda_0(b)\|F\|_2^2
   \quad\text{for every }F\in\operatorname{Dom}{\cal E}
      \text{ vanishing when }\eta(B_b)>0.
   \tag{3}
\]

## 3. The strict gap and its small-diffusivity bound

Fix \(R>a\), and choose \(\psi(x)=\cos(\pi u(x)/2)\) with smooth \(0\le u\le1\), \(u=1\) on \(B_R\) and \(u=0\) off \(B_{R+1}\). Put \(M(\eta)=\prod_{x\in\eta}\psi(x)\). This product is finite apart from factors equal to one, and \(|\nabla\psi|^2\le C_R(1-\psi^2)\). The intrinsic gradient thus obeys the pointwise bound
\[
 \sum_x|\nabla_x M|^2
 \le C_R\sum_x(1-\psi(x)^2)\prod_{y\ne x}\psi(y)^2
 \le C_R\mathbf1_{\{\eta(B_{R+1})>0\}} .
 \tag{4}
\]
The sum is at most one by viewing its terms as the probabilities of exactly one failure at respective indices in independent Bernoulli trials. To justify the product in the form, replace \(\psi\) by \(\epsilon+(1-\epsilon)\psi\) and exponentiate the finite pairing of its smooth compactly supported logarithm with \(\eta\). This is a bounded smooth cylinder, with the same bound in (4), and converges together with its intrinsic gradients pointwise on every locally finite configuration. Closability and bounded convergence extend multiplication to all \(F\in\operatorname{Dom}{\cal E}\), and give
\[
 \sqrt{\rho{\cal E}(FM)}
 \le \sqrt{\rho{\cal E}(F)}
      +C_R\|\mathbf1_{\{\eta(B_{R+1})>0\}}F\|_2 .
 \tag{5}
\]
Also the translation gradient of \(M\) is the sum of its intrinsic gradients, with squared norm at most \(C_R\eta(B_{R+1})\) by (4). This integrable bound applies to the approximating products as well, so \(M\) itself has finite translation energy and is nonzero, proving the earlier admissibility assertion.

Suppose \(\|F\|_2=1\) and \(F\) vanishes in the presence of a point in \(B_a\). The function \(T_zF\) vanishes in the presence of a point in \(B_a+z\). Cover \(B_{R+1}\) by finitely many such translates. By (2) and the union bound under the probability \(F^2\pi\),
\[
  \|\mathbf1_{\{\eta(B_{R+1})>0\}}F\|_2^2
       \le C_R{\cal S}(F).
  \tag{6}
\]
The same proof uses \(|F|^2\) if \(F\) is complex. Since \(FM\) vanishes in the presence of a point in \(B_R\), (3), (5) and (6) imply
\[
 \Lambda_0(R)(1-C_R{\cal S}(F))
       \le \big(\sqrt{\rho{\cal E}(F)}+C_R'\sqrt{{\cal S}(F)}\big)^2.
 \tag{7}
\]
For \(0\le\kappa_1<\kappa_2\), equality of the two variational rates would force a minimizing sequence at \(\kappa_2\) with \({\cal S}(F_j)\to0\): subtract the lower bound on \(\rho{\cal E}(F_j)+\kappa_1{\cal S}(F_j)\), valid also at zero. Then (7) for arbitrary \(R>a\) would force \(\liminf_j\rho{\cal E}(F_j)\ge\Lambda_0(R)\), whereas these energies are bounded and \(\Lambda_0(R)\to\infty\). This proves strict monotonicity. Concavity on the positive half-line follows by taking the infimum of affine form energies. At zero its continuous extension is concave as well, by the upper bound below and (3).

For a fixed \(R>a\), (7) implies that either \(\rho{\cal E}(F)\ge\Lambda_0+\Delta\) or \({\cal S}(F)\ge s_0\), for some fixed \(\Delta,s_0>0\): take \(0<\Delta<\Lambda_0(R)-\Lambda_0\) and then make \(s_0\) small. Using (3) at radius \(a\), the gap is at least \(\min(\Delta,\kappa s_0)\), proving the lower small-diffusivity bound in (1). For the upper bound, integrate out traps conditionally on the particle path and use Jensen. Averaging the expected moving sausage volume over the particle gives the expected volume for a relative Brownian motion of rate \(\rho+\kappa\), because the path and one trap driver are independent. The expected-sausage limit therefore gives \(\Lambda(\kappa)\le\nu(\rho+\kappa)\operatorname{Cap}_{\Delta/2}(B_a)\).

## 4. Palm differences and the sharp high-diffusivity order

For normalized \(F\in\operatorname{Dom}{\cal E}\), define
\[
 v_F(x)=\|F(\eta+\delta_x)-F(\eta)\|_{L^2(\pi)},\qquad
 q_*=\frac{2d}{d-2}.
\]
It is well-defined for almost every \(x\), independently of the representative, by Mecke's identity. For a smooth compactly supported cylinder \(F\), \(v_F\) is compactly supported and the Hilbert-space norm inequality bounds the local squared gradient of \(v_F\) by \(\mathbb E_\pi|\nabla_xF(\eta+\delta_x)|^2\). Mecke and the scalar Sobolev inequality give
\[
   \|v_F\|_{q_*}^2\le C_d\int|\nabla v_F|^2
          \le C_d\,\frac{2}{\nu}\,{\cal E}(F).
   \tag{8}
\]
This passes to the form domain: take a form-convergent cylindrical sequence and a subsequence converging \(\pi\)-almost surely. For each fixed compact \(D\), Mecke carries that almost-sure convergence over to \(F_j(\eta+\delta_x)\) for \(\pi\otimes dx\)-almost every \((\eta,x)\in\Gamma\times D\). Fatou first for the \(L^2(\pi)\) norm, then for the \(q_*\) norm, gives (8). No division by a possible small ground-state function is used.

Under the probability \(|F|^2\pi\), let \(p_i(A)\) be the probability of exactly \(i\) points in a fixed ball \(A\). Mecke with \(i=0\) after deleting the distinguished particle yields
\[
 |p_1(A)-\nu |A| p_0(A)|
   \le \nu\int_A v_F(x)(v_F(x)+2)\,dx .
 \tag{9}
\]
Indeed \(p_1(A)=\nu\int_A\mathbb E[|F(\eta+\delta_x)|^2\mathbf1_{\{\eta(A)=0\}}]\,dx\); subtracting the unchanged term and using Cauchy–Schwarz bounds the difference by \(v_F(x)(2+v_F(x))\). If a ball of radius \(a\) has \(|F|^2\pi\)-vacancy at least \(1-\varepsilon\), with fixed sufficiently small \(\varepsilon>0\) depending on \(\nu|B_a|\), the left side in (9) is bounded away from zero. By Hölder on the fixed-volume ball this forces \(\int_A |v_F|^{q_*}\ge c>0\).

Now let \(E=\rho{\cal E}(F)+\kappa{\cal S}(F)\), with \(F\) admissible for the radius-\(a\) trap. By the argument of (6), the ball \(B_a+z\) has nonvacancy at most \(2|z|^2{\cal S}(F)\le2|z|^2 E/\kappa\). Hence for all \(|z|\le L=c_1\sqrt{\kappa/E}\) every such translate meets the high-vacancy criterion, for \(c_1>0\) small enough. If \(L\) is bounded, \(E\ge c_2\kappa\), more than needed as \(\kappa\to\infty\). Otherwise one can pack at least \(c_3 L^d\) disjoint radius-\(a\) balls with centers in \(B_L\). Sum their lower bounds from (9) and use (8), getting
\[
   E\ge c_4 L^{d-2} = c_5(\kappa/E)^{(d-2)/2}.
\]
Thus every trial energy is at least \(c_6\kappa^{(d-2)/d}\) for large \(\kappa\). Conversely, constrain the particle to \(B_L\) and all traps to avoid \(B_{a+L}\); the two events are independent, with summed rates \(\kappa\lambda_1^{-\Delta/2}(B_1)L^{-2}+\Lambda_0(a+L)\) by the killed-ball principal eigenvalue and the immobile formula. Taking \(L=\kappa^{1/d}\) gives the other order in (1). This closes the signed comparison with Pascal's principle and the high-diffusivity power, not an exact leading constant.
