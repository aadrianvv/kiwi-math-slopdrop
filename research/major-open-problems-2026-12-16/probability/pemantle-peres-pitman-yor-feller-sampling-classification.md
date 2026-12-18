# The sampling property characterizes Poisson refresh for stationary Feller Markov processes

**Theorem.** Let \((X_t)_{t\in\mathbb R}\) be a stationary càdlàg Markov process with a conservative, strongly continuous real Feller semigroup on a compact metrizable state space \(E\). Define the random probability measure
\[
 P_t=\int_{-\infty}^t e^{s-t}\delta_{X_s}\,ds.
\]
Suppose first that the stationary path law is ergodic and has marginal \(\pi\). Then
\[
 {\mathbb P}(X_0\in A\mid P_0)=P_0(A)\quad\text{for all Borel }A
 \tag{1}
\]
if and only if, on \(S=\operatorname{supp}\pi\), the stationary process replaces its state by an independent \(\pi\)-sample at the epochs of a rate-\(\lambda\) Poisson process, for some constant \(0<\lambda<\infty\); a constant single-state process is included separately. Equivalently, for \(x\in S\),
\[
 \mathcal P_s(x,\cdot)=e^{-\lambda s}\delta_x+(1-e^{-\lambda s})\pi\qquad(s\ge0).
 \tag{2}
\]
No restriction is asserted for the semigroup outside the stationary support. In the nonergodic case the exact assertion is that almost every stationary ergodic component must be such a refresh process on its own stationary support (or constant); conversely any such component-wise mixture satisfies (1).

**Exact scope and priority.** [Pemantle–Peres–Pitman–Yor, *Where Did the Brownian Particle Go?*, EJP 6 (2001), paper 10, Question 1.1 and §3](https://arxiv.org/pdf/math/0404097#page=3) ask for which processes the terminal mark is sampled from its whole occupation measure, their “sampling property.” For the zero-self-similar process \(\Theta_u=X_{\log u}\), \(0<u\le1\), their formula is exactly (1). Their Proposition 3.1 gives a general exchangeability characterization, and their Example 3.6 [pp. 11–12 of the arXiv PDF](https://arxiv.org/pdf/math/0404097#page=11) supplies the Poisson-refresh/Dirichlet examples, which are the sufficient direction here. The result gives structural necessity throughout the stated stationary compact-state Feller **Markov** class; it is not a classification of non-Markov zero-self-similar processes (the paper already has non-Markov examples). [Lippitt–Sethuraman, *On the use of Markovian stick-breaking priors*](https://archive.math.arizona.edu/sethuram/papers/MSB_WL_SS.pdf), and the Markovian stick-breaking work cited there, supply generator-based occupation priors and posterior/moment formulas; the necessity below is a tilt-commutation argument and does not assume a Dirichlet marginal. Targeted searches for the old sampling property and its Markov converse did not find the exact classification. Research manuscript. Independently checked internally; not externally refereed. This is a different question from planar angular occupation recovery in the same source.

## 1. Stationary integration by parts on probability measures

Let \(Q\) be the real Feller generator with dense domain \(\mathcal D(Q)\subset C(E;\mathbb R)\). Write \(m\) for the law of \(P_0\); for functions \(g\) and measures \(p\), write \(p(g)=\int g\,dp\). A smooth cylinder test is
\[
 f(p)=F\big(p(\phi_1),\ldots,p(\phi_k)\big),\qquad \phi_i\in C(E;\mathbb R),
\]
with \(F\) smooth on a neighborhood of the relevant compact range. For any real continuous \(g\), define the exponential tilt
\[
 T_t^g(p)(dx)=\frac{e^{tg(x)}p(dx)}{p(e^{tg})},\qquad
 V_gf(p)=\left.\frac{d}{dt}f(T_t^g(p))\right|_{t=0}.
\]
Thus \(V_gf=\sum_i (\partial_iF)[p(g\phi_i)-p(g)p(\phi_i)]\). The tilts commute for different \(g\), and both derivatives of a smooth cylinder along any two tilt flows exist; consequently \(V_gV_hf=V_hV_gf\).

Assume (1). For \(g\in\mathcal D(Q)\) let \(r_g(p)=p(Qg)\). Joint stationarity of \((X_t,P_t)\) gives
\[
 \int V_g f\,dm=-\int r_g f\,dm
 \tag{3}
\]
for each smooth cylinder test. Indeed \(P_t(\phi)\) is continuous, absolutely continuous on each finite time interval, with derivative \(\phi(X_t)-P_t(\phi)\) a.e. Apply the product identity to \(g(X_t)f(P_t)\) using the Markov generator martingale for \(g(X_t)\) and the finite-variation cylinder factor. The cross term is zero since \(f(P_t)\) is continuous and of finite variation, and all drift integrands are bounded. The two drift contributions conditioned on \(P_t=p\), using (1) by stationarity, give \(f(p)r_g(p)\) and \(V_g f(p)\), proving (3).

Two consequences are important. First, for a nonnegative smooth cylinder \(f\) and \(g\in\mathcal D(Q)\), put \(H(t)=\int f(T_t^g(p))\,dm\). The integrand is again a smooth cylinder, now using the finite list \(e^{tg}\) and \(\phi_i e^{tg}\); its positive denominator is uniformly bounded away from zero for \(t\) in compact intervals. Differentiate and use (3) for this test, because
\(V_g(f\circ T_t^g)(p)=\frac d{dt} f(T_t^g(p))\).
It follows that \(|H'(t)|\le \|Qg\|_\infty H(t)\), hence
\[
 e^{-|t|\|Qg\|_\infty}\int f\,dm
       \le \int f\circ T_t^g\,dm
       \le e^{|t|\|Qg\|_\infty}\int f\,dm .
 \tag{4}
\]
Cylinder polynomials are uniformly dense in continuous functions on the compact space \(\mathcal P(E)\) by Stone–Weierstrass. For a nonnegative continuous test, approximate by such polynomials and add their uniform error to keep nonnegativity. Thus (4) shows that the topological support of \(m\) is invariant under \(T_t^g\) (a homeomorphism with inverse \(T_{-t}^g\)). If \(g\) is any continuous function, take generator-domain approximants uniformly; the corresponding tilts converge in weak topology at every \(p,t\), so closedness of support preserves invariance. No bound on the generator norms of the approximants is needed for this last step.

In particular if \(p\in\operatorname{supp}m\) and \(S'=\operatorname{supp}p\), then **every** probability measure supported on \(S'\) also belongs to \(\operatorname{supp}m\). To see this first approximate any finite convex combination of point masses at \(x_i\in S'\) by densities relative to \(p\) built from nonnegative continuous bumps with positive \(p\)-integral in shrinking neighborhoods of \(x_i\), pooling each bump proportionally to the desired mass. Add and normalize an arbitrarily small constant to make the density strictly positive. Each such probability is \(T_1^{\log w}(p)\) for a positive continuous density \(w\). Take the weak limit, then use density of finite atomic laws. When the stationary law is ergodic, for every open set of positive stationary mass the past visits it for a positive amount of Lebesgue time almost surely, by the ergodic theorem applied to the past. A countable open basis shows \(\operatorname{supp}P_0=\operatorname{supp}\pi\) a.s. (the reverse inclusion follows by stationarity and Fubini). Thus in the ergodic case \(\operatorname{supp}m=\mathcal P(\operatorname{supp}\pi)\), without imposing an irreducibility/controllability assumption on the Markov semigroup.

Second, apply (3) to \(V_hf\) and to \(r_gf\), which are valid smooth cylinders for \(g,h\in\mathcal D(Q)\) because \(Qg,Qh\in C(E;\mathbb R)\). The product rule gives
\[
 \int V_gV_h f\,dm
    =\int (V_h r_g+r_hr_g) f\,dm .
\]
Swap \(g,h\) and use commutation. By density of cylinder tests and continuity of \(V_h r_g-V_g r_h\), this establishes on the entire support of \(m\)
\[
 p(h\,Qg)-p(h)p(Qg)=p(g\,Qh)-p(g)p(Qh)
 \qquad(g,h\in\mathcal D(Q)).
 \tag{5}
\]

## 2. Two-point measures force one reset rate

Let \(\pi'\) be a stationary marginal with support \(S'\) for which \(\mathcal P(S')\subset\operatorname{supp}m\); in the ergodic case take \(\pi'=\pi\). Apply (5) at \((\delta_x+\delta_y)/2\), for \(x,y\in S'\), \(x\ne y\). The difference evaluation \(g(x)-g(y)\) is not identically zero on the dense domain \(\mathcal D(Q)\). The resulting equality
\[
 (h(x)-h(y))(Qg(x)-Qg(y))=(g(x)-g(y))(Qh(x)-Qh(y))
\]
therefore implies \(Qg(x)-Qg(y)=c_{xy}(g(x)-g(y))\) for all domain functions. For three distinct points, write the difference from the first to the third as a sum of the other two differences. Those two difference evaluations on the domain are linearly independent: they are independent on \(C(E;\mathbb R)\) by point separation and remain so on the dense domain. Hence all three constants coincide, and a single \(c\) works throughout \(S'\). For a two-point support the single constant already suffices; for a singleton the process in that stationary regime is constant.

Integrate the difference identity in \(y\) with respect to \(\pi'\), using \(\pi'(Qg)=0\) by invariance. We obtain
\[
 (Qg)(x)=c\big(g(x)-\pi'(g)\big)\quad(x\in S',\ g\in\mathcal D(Q)).
\]
For \(g\) in the domain the semigroup \(\mathcal P_s\) preserves the domain with \(\frac d{ds}\mathcal P_sg=Q\mathcal P_sg\), and \(\pi'(\mathcal P_sg)=\pi'(g)\). Solve the resulting scalar ODE at each \(x\in S'\) and extend by density to all continuous tests. This gives (2) with \(\lambda=-c\), \(\pi=\pi'\). On a nonsingleton support \(\lambda\ge0\), since otherwise any nonzero \(g(x)-\pi'(g)\) grows exponentially in the formula, contradicting sup-norm contractivity. When \(\lambda=0\) the stationary path is constant (the two-time equality at rational times and càdlàg paths suffice), so in an ergodic stationary regime the support is a singleton. The nontrivial ergodic case therefore has \(0<\lambda<\infty\). The semigroup formula, not a claim about invisible self-refreshes, specifies the refresh process law.

## 3. Sufficiency, and ergodic components

The sufficient direction is the original source's Example 3.6 in log time; here is a short finite-partition verification. In a stationary Poisson refresh process, split the discounted past at its last refresh epoch before time zero. The resulting fixed-point relation for occupation vectors of a finite Borel partition is \(P\stackrel d=Ue_J+(1-U)\widetilde P\), where \(J\) (the current mark's cell) has probabilities \(\pi_i\), \(U=1-e^{-E}\) for an independent \({\rm Exp}(\lambda)\) variable \(E\), and \(\widetilde P\) is an independent copy of the past occupation vector. The fixed point is unique by iteration: the remaining mass is the product of independent \(e^{-E}\)'s and tends to zero. With \(\alpha_i=\lambda\pi_i\), the Dirichlet law of parameters \((\alpha_i)\) is that fixed point. Indeed, conditional on \(J=j\), the above beta mixing gives the Dirichlet law with parameters \(\alpha+e_j\) (add a shape-one independent gamma variable to the \(j\)-th independent gamma component before normalization). Its density relative to \(\operatorname{Dir}(\alpha)\) is \(p_j/\pi_j\); averaging over \(J\) yields \(\operatorname{Dir}(\alpha)\) and its posterior \(P(J=j\mid P)=P_j\) for the partition. Delete zero-mass cells. Refining over a countable generating family of Borel sets, including a desired set \(A\), and using martingale convergence gives (1) for the full random measure. Constant cases are immediate.

Finally use the usual stationary ergodic decomposition on the two-sided càdlàg path space. The invariant sigma-field lies in the past sigma-field modulo null sets: approximate an invariant event in probability by finite-window events and shift their windows into the past, preserving errors by stationarity and invariance. The same holds at each fixed time. Thus conditional on the invariant component the future retains the original Markov transition probabilities; this follows by testing the original Markov conditional expectation against past events and invariant events, then disintegrating on countably many determining tests and times and extending by right continuity. In particular each component's marginal \(\pi'\) is invariant for the original semigroup. For almost every ergodic component, \(P_0\) has support \(\operatorname{supp}\pi'\) by the past ergodic theorem, and belongs to \(\operatorname{supp}m\) since that event has unconditional probability one. Invariance of this full support under tilting then gives \(\mathcal P(\operatorname{supp}\pi')\subset \operatorname{supp}m\), so §2 applies to that component. The converse follows by applying the sufficient direction within components and conditioning back on \(P_0\); the component need not be recoverable from the occupation measure. This proves the stated classification.
