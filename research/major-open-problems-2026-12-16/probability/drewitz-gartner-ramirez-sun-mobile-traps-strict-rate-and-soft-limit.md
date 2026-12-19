# Strict mobility cost for lattice traps, and the soft-trap fast-particle limit

Research manuscript, 19 December 2026. The proof was independently checked within this campaign. A same-package companion to the [continuum hard-trap refutation](oz-transient-poisson-brownian-traps-strict-mobility-cost.md), but including the full soft-killing model and the corresponding older lattice question.

[Drewitz–Gärtner–Ramírez–Sun (DGRS), *Survival Probability of a Random Walk Among a Poisson System of Moving Traps*, Theorem 1.1 and §2.2](https://arxiv.org/pdf/1010.3958#page=2) give the exponential rate for \(d\ge3\), its exact immobile-particle value, and the nonstrict Pascal inequality. [Öz, §6(4)](https://arxiv.org/pdf/1709.07618#page=12) explicitly asks about the continuum equality and points to the unresolved analogous lattice comparison. [Athreya–Drewitz–Sun (2025), §1](https://link.springer.com/article/10.1007/s00220-025-05460-w) records the same survival asymptotic and proves a conditioned-path invariance principle in the weak-killing high-dimensional regime, not the strict rate comparison. We give strict dependence on the particle jump rate for every hard or soft killing strength and every \(d\ge3\), the fast-particle limit for soft killing, and the hard-killing sharp fast-particle order in the lattice. No conditioned-path conclusions are asserted.

## 1. Statement

In the DGRS lattice model, the particle and each trap are independent simple nearest-neighbor random walks on \(\mathbb Z^d\), with total jump rates \(\kappa\ge0\) and \(\rho>0\), respectively. The initial trap counts are independent Poisson of mean \(\nu>0\). For soft killing the instantaneous rate is \(\gamma\) times the number of traps at the particle, with \(0<\gamma<\infty\); \(\gamma=\infty\) means instantaneous killing at any co-location. Put \(\Lambda_\gamma(\kappa)=-\lim_{t\to\infty}t^{-1}\log\mathbb P(\text{survival through }t)\), and let \(G_d(0)\) be the total continuous-time return Green function of rate-one simple walk.

For every fixed \(d\ge3,\nu,\rho,\gamma\), \(\Lambda_\gamma\) is strictly increasing on \([0,\infty)\), concave and continuous, with
\[
 \Lambda_\gamma(0)=\frac{\nu\gamma}{1+\gamma G_d(0)/\rho}
 \quad(\gamma<\infty),\qquad
 \Lambda_\infty(0)=\frac{\nu\rho}{G_d(0)}.
 \tag{1}
\]
The increment above (1) is \(\Theta(\kappa)\) as \(\kappa\downarrow0\). As \(\kappa\to\infty\),
\[
 \Lambda_\gamma(\kappa)\longrightarrow \gamma\nu
       \quad(\gamma<\infty),\qquad
 \Lambda_\infty(\kappa)\asymp\kappa^{(d-2)/d}.
 \tag{2}
\]
For every finite \(\kappa\) the soft rate is strictly below \(\gamma\nu\).

The soft assertions hold also in the Brownian continuum model of the companion, with rate \(\gamma\) per trap in a fixed radius-\(a\) ball around the particle, and with \(\nu\) in the fast-particle limit replaced by the mean count \(m=\nu|B_a|\). The static soft rate there equals
\[
 \nu\gamma\int_{B_a}\mathbb E_x\exp\left(-\gamma\int_0^\infty
                    \mathbf1_{B_a}(Y_s)\,ds\right)dx,
 \tag{3}
\]
where \(Y\) has generator \((\rho/2)\Delta\).

## 2. Forms and their local Poisson control

Work on \(L^2(\pi)\), where \(\pi\) is the independent Poisson law on either underlying space. Define \(A=\{0\}\) in the lattice and \(A=B_a\) in the continuum, \(N_A=\eta(A)\), and \(m=\mathbb E_\pi N_A\). In the particle frame the independent trap semigroup commutes with the common-translation semigroup. As in §2 of the continuum hard companion, positivity and the spectral theorem identify the annealed exponent with the infimum of
\[
   \rho{\cal E}(F)+\kappa{\cal S}(F)+\gamma\mathbb E_\pi[N_A|F|^2],
              \qquad \|F\|_2=1 ,
 \tag{4}
\]
on the corresponding form domains. For finite \(\gamma\) use Feynman–Kac and monotone potential truncation. For \(\gamma=\infty\), impose \(F=0\) on \(N_A>0\) instead of the potential term, by increasing the killing rate. Lattice paths have a positive holding interval when a co-location occurs, almost surely apart from a deterministic endpoint where a jump has probability zero. The relevant occupied sites are locally finite at each time and the number of jumps into any finite set in a fixed time interval is almost surely finite (by its finite stationary mean); the particle also jumps finitely often. Thus the hard-limit representation has the intended meaning. The same positivity spectral-support argument works for unbounded nonnegative soft potentials: bounded trial functions span a dense subspace irrespective of whether they are in the form domain.

In the lattice, with \(p(x,y)=1/(2d)\) on nearest-neighbor edges and zero otherwise, the independent rate-one particle form and unit-rate translation form are
\[
 \begin{split}
 {\cal E}(F)&=\frac{\nu}{2}\sum_{x,y}p(x,y)
      \|F(\eta+\delta_x)-F(\eta+\delta_y)\|_2^2,\\
 {\cal S}(F)&=\frac12\sum_e p(0,e)\|T_eF-F\|_2^2 .
 \end{split}
 \tag{5}
\]
The first formula for finite-site cylinders follows by moving a particle at rate \(\eta(x)p(x,y)\) and applying Mecke's identity. To see the required form core, use the Poisson exponential vectors
\(\prod_x(1+u(x))^{\eta(x)}e^{-\nu\sum_x u(x)}\) for finitely supported \(u>-1\). Their mutual scalar products are \(\exp(\nu\langle u,v\rangle)\), so they identify Poisson space with the symmetric Fock space over \(\ell^2(\nu)\) (they are total by the one-site Poisson power series and products). The independent relocation semigroup maps each vector to that with parameter \(P_t u\), by independent marking and invariance of counting measure. The generator on the \(j\)-th chaos is thus the sum of \(j\) copies of the unit-rate walk generator, bounded there by \(2j\) in operator norm. Finite sums of finitely supported tensors are a form core and correspond to polynomials in finitely many Poisson counts. Formula (5) follows on the core and its closure. Bounded finite-site cylinders are also in the domain: for a cylinder on a finite set, expand it in the finitely many one-site Charlier coordinates. Equivalently, the finite sum of jump gradients in (5) for any such local function equals the closed Poisson form, by truncating the Poisson occupation and using the stationary finite total rate at its site's incident edges. For the vacancy indicator used below, one can directly take \(u(0)\downarrow-1\) in the one-site exponential vector, with bounded jump gradients in (5), which suffices. Telescoping along lattice translations gives \(\|T_zF-F\|_2\le C_d |z|_1\sqrt{{\cal S}(F)}\). In the continuum all of these form facts and (2) of the companion apply instead.

For \(F\) normalized, put \(v_F(x)=\|F(\eta+\delta_x)-F(\eta)\|_2\) and \(q_*=2d/(d-2)\). The key in both spaces is
\[
       \|v_F\|_{q_*}^2\le C(d,\nu)\,{\cal E}(F).
       \tag{6}
\]
For the continuum this is the Palm–Sobolev inequality (8) of the companion. On lattice cylinders \(v_F\) is finitely supported, and
\(|v_F(x)-v_F(y)|\le\|F(\eta+\delta_x)-F(\eta+\delta_y)\|_2\); apply (5) and discrete Sobolev. The latter follows from continuous Sobolev by multilinear interpolation on each unit cube: for nonnegative data the integral of the \(q_*\)-power controls the sum of \(q_*\)-powers by using a fixed subcube near its distinguished corner, while the integrated squared gradients are bounded by the squared edge differences. For arbitrary form-domain \(F\) use a form-convergent cylindrical sequence and a \(\pi\)-a.s. converging subsequence. Mecke transfers the almost-sure convergence after adding \(\delta_x\) for almost every \((x,\eta)\), or every fixed \(x\) on the lattice. Double Fatou proves (6).

Writing \(p_j(B)=\mathbb P_{|F|^2\pi}(\eta(B)=j)\) for any fixed translate \(B\) of \(A\), the count recurrence satisfies
\[
 \left|(j+1)p_{j+1}(B)-m p_j(B)\right|
    \le \nu \int_B v_F(x)(v_F(x)+2)\,dx,\qquad j\ge0 .
 \tag{7}
\]
The integral means a sum in the lattice. Indeed, delete a distinguished point from an \((j+1)\)-point configuration in the Mecke formula and compare \(|F(\eta+\delta_x)|^2\) with \(|F(\eta)|^2\) by Cauchy–Schwarz. Also \(\mathbb E_{|F|^2\pi}[\eta(B)]\le\nu\int_B(1+v_F(x))^2dx\), by Mecke and the triangle inequality. Thus if \(\|v_F\mathbf1_B\|_{q_*}\to0\) along trial functions and translates, the count laws are tight and every subsequential limit obeys the exact Poisson-\(m\) recurrence. In particular every bounded count observable has expectation tending to its Poisson-\(m\) value. Equivalently, a fixed separation from that value forces \(\int_B v_F^{q_*}\ge c>0\), uniformly over all translates. This consequence uses only fixed positive volume \(|A|\) and fixed \(\nu\).

We record a useful implication. **A sequence of normalized \(F_j\) with bounded \({\cal E}(F_j)\) and \({\cal S}(F_j)\to0\) cannot maintain a nonzero separation at \(A\) from the Poisson expectation of any one bounded count observable.** For each fixed translate \(A+z\), the difference of the expectations using \(F_j\) and its translate is at most \(2\|g\|_\infty\|F_j-T_zF_j\|_2=o(1)\). Hence a separation on a subsequence persists simultaneously on each member of any fixed finite disjoint family of translates. By (7), this forces the \(q_*\)-norm in (6) to be arbitrarily large, just by choosing a sufficiently large finite family, a contradiction.

## 3. Soft killing

For every finite \(\kappa\), the infimum (4) is strictly less than \(\gamma m\). At the constant function \(1\), perturb in the direction of a bounded, mean-zero cylinder \(g\) with \(\mathbb E_\pi[N_Ag]<0\). In the lattice take the centered vacancy indicator. In the continuum take the centered \(e^{-\eta(\phi)}\), where \(\phi\ge0\) is smooth, compactly supported in \(A\), and nonzero. Its covariance with \(N_A\) is
\(\nu\mathbb E[e^{-\eta(\phi)}]\int_A(e^{-\phi(x)}-1)dx<0\), by Mecke, and its two form energies are finite (for translations the local Poisson count has finite second moment). In both models the kinetic energies of \(1+\epsilon g\) are of order \(\epsilon^2\), the normalization changes only at order \(\epsilon^2\), and the potential drops linearly.

If two \(\kappa_1<\kappa_2\) gave the same exponent, take a normalized minimizing sequence in (4) at \(\kappa_2\). Subtract the lower bound for \(\kappa_1\), obtaining \({\cal S}(F_j)\to0\). Its \({\cal E}\) is bounded and \(\mathbb E_{|F_j|^2\pi}N_A\le m-\epsilon\) for some \(\epsilon>0\), since the common exponent is strictly below \(\gamma m\). Choose \(M\) so large that the Poisson-\(m\) expectation of \(N_A\wedge M\) exceeds \(m-\epsilon/2\). This bounded observable contradicts the implication at the end of §2. The same argument for a sequence \(\kappa_j\to\infty\) proves the limit \(\gamma m\): if bounded away below it, nearly minimizing functions again have vanishing translation energy and the same count separation.

For the small-\(\kappa\) lower bound, fix \(\Delta>0\) with \(\Lambda_\gamma(0)+\Delta<\gamma m\). Functions with \(\rho{\cal E}+\gamma\mathbb E[N_A|F|^2]\le\Lambda_\gamma(0)+\Delta\) must have \({\cal S}\ge s_0>0\), or a sequence contradicts the same implication. Thus the gap is at least \(\min(\Delta,\kappa s_0)\). For the upper small-\(\kappa\) bound, condition on the particle and use the exact Poisson Laplace functional, then Jensen over the particle motion. Averaging the resulting single-trap expected occupation penalty gives the static-target Poisson cost with a trap motion of rate \(\rho+\kappa\), since its difference from the independent particle is a walk or Brownian motion of that rate. Hence \(\Lambda_\gamma(\kappa;\rho)\le\Lambda_\gamma(0;\rho+\kappa)\), using a semicolon to indicate the trap rate. In the lattice the right side is DGRS's explicit formula (1), locally Lipschitz in \(\rho>0\). In the continuum for the static case, integration of
\(1-e^{-\gamma\int_0^t\mathbf1_A(Y_s)ds}
 =\gamma\int_0^t\mathbf1_A(Y_s)e^{-\gamma\int_0^s\mathbf1_A(Y_r)dr}\,ds\)
over all starting points and time reversal give \(\gamma\int_0^t ds\int_A\mathbb E_x e^{-\gamma\int_0^s\mathbf1_A(Y_r)dr}\,dx\). The Cesàro limit gives (3). Writing the infinite occupation in (3) as \(\rho^{-1}\) times rate-one occupation shows local Lipschitz dependence on \(\rho>0\): the derivative of \(e^{-\gamma u/\rho}\) is bounded by \(1/(e\rho)\) uniformly over \(u\ge0\). This proves the matching linear small-\(\kappa\) order. Concavity as an infimum of affine form energies on the common positive-\(\kappa\) domain, and continuity at zero by these comparisons, prove the remaining continuity and concavity assertions.

## 4. Hard lattice killing

On the hard domain use \(g(N_A)=\mathbf1_{\{N_A=0\}}\) in the implication of §2: its trial expectation is identically one instead of \(e^{-m}\). Equality of rates at \(\kappa_1<\kappa_2\) would again give a bounded-\({\cal E}\) sequence with \({\cal S}\to0\), impossible. Bounded environment form energies alone on normalized hard-domain functions therefore impose a positive lower bound on translation energy. In particular when \(\rho{\cal E}(F)\le\Lambda_\infty(0)+1\) use that positive bound; outside use the environment term. Jensen for the single-trap Poisson no-hit cost gives \(\Lambda_\infty(\kappa;\rho)\le\Lambda_\infty(0;\rho+\kappa)\). Together with (1) this proves the hard linear small-\(\kappa\) order, concavity and continuity.

For the large-\(\kappa\) lower bound with \(E=\rho{\cal E}(F)+\kappa{\cal S}(F)\), hard support gives nonvacancy at \(z\) at most \(\|T_zF-F\|_2^2\le C|z|_1^2 E/\kappa\). Thus (7) enforces \(v_F(z)\ge c>0\) on the lattice ball of radius \(c'\sqrt{\kappa/E}\). If that radius is bounded then \(E\ge c''\kappa\); otherwise (6) gives \(E\ge c_1(\kappa/E)^{(d-2)/2}\), yielding the lower power in (2). The upper bound follows by confining the particle in a lattice ball of radius \(L\) and requiring all traps to avoid that ball, independently. The killed-walk eigenvalue is \(O(L^{-2})\) at rate one, by a smooth cutoff in its Rayleigh quotient. For the static trap avoidance cost, the expected discrete sausage per step tends to the unit-rate walk capacity of the ball: sum over its sites the probability of no return through the remaining steps, according to the last visit. Poissonizing the walk jump count multiplies that asymptotic rate by \(\rho\). The capacity of the radius-\(L\) ball is \(O(L^{d-2})\), by testing its Dirichlet variational formula with a cutoff equal to one on the ball and zero at radius \(2L\), of edge differences \(O(L^{-1})\). Thus \(L=\kappa^{1/d}\) gives the upper power. This proves all of (1)–(2), with existence and the precise hard or soft benchmark (1) already in DGRS.
