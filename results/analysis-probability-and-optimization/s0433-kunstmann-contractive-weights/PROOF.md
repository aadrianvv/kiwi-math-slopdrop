# Kunstmann’s contractive weights: a resolvent criterion and positive counterexamples

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

[Madou–Remizov–Vafadar, arXiv:2410.00416v2, §6, Problems 22–24, pp. 17–18](https://arxiv.org/pdf/2410.00416v2#page=17) ask whether equivalent contractive \(L^\infty\) weights always exist for the uniformly \(L^\infty\)-bounded analytic semigroups of Problem 21, how to characterize existence, and how to construct a weight. The corresponding Questions 9–11 occur in the [February 2022 OPSO problem sheet, pp. 12–13](https://nnov.hse.ru/data/2022/02/18/1747622322/Open_problems_in_OPSO_theory_part_2.pdf#page=12), communicated by Peer Kunstmann. [TrueTuring’s formalized damped-rotation example](https://www.trureturing.org/research/madou-remizov-vafadar-2024-linf-weight-contraction/) already answers literal Problem 22 negatively, and explicitly leaves open the positive case and the two following questions. The examples below preserve positivity even with substantial extra analytic and spectral structure. The criterion and construction apply to all the forms in Problems 23–24, not just positive semigroups. They are a resolvent criterion with a sharp weight budget, not a local coefficient criterion for the separate Problem 21.

## 1. Static criterion and the least normalized radius

Let \((\Omega,\mu)\) be a nonzero \(\sigma\)-finite measure space, \(a\) the closed sectorial form in the source and \(A\) its operator, so \(T(t)=e^{-tA}\) is \(L^2\)-contractive. Assume \(\|T(t)f\|_\infty\le M\|f\|_\infty\) for \(f\in L^2\cap L^\infty\), uniformly in \(t\ge0\). For \(\lambda>0\) let \(R_\lambda=\lambda(\lambda+A)^{-1}\), computed by solving \(a(v,w)+\lambda\langle v,w\rangle=\lambda\langle f,w\rangle\) for \(v=R_\lambda f\). This is an \(L^2\)-contraction and has \(L^\infty\) bound \(M\) on the intersection, since it is the \(L^2\) Bochner average of \(T(t)\) against the exponential density \(\lambda e^{-\lambda t}\), and the ball \(\{f\in L^2:|f|\le M\}\) is closed convex in \(L^2\).

For an extended nonnegative measurable \(b\) write \(\mathcal B(b)=\{f\in L^2:|f|\le b\ \mu\text{-a.e.}\}\). Starting with \(b_{\lambda,0}=1\), use only that one form resolvent at each iteration:
\[
 b_{\lambda,j+1}
   =b_{\lambda,j}\vee
    \operatorname*{ess\,sup}_{f\in\mathcal B(b_{\lambda,j})}|R_\lambda f|,
 \qquad H_\lambda=\sup_j b_{\lambda,j},\qquad H=\sup_{n\ge1}H_n .
 \tag{1}
\]
Every finite iterate is bounded by \(M^j\). Essential suprema do not require separability of \(L^2\): pass to an equivalent probability measure, maximize the integral over finite pointwise maxima of the bounded family, and take the countable supremum of a maximizing sequence. If a member exceeded the resulting supremum on positive measure, adjoining it to the finite maxima would strictly increase that integral in the limit. The infinite iteration limits in (1) may take \(+\infty\).

**Exact conclusion.** An equivalent contractive weight \(g\) exists if and only if \(\|H\|_\infty<\infty\). If it exists, take \(g=1/H\). Among all bounded reciprocal weights \(h=1/g\) normalized by \(h\ge1\) a.e., \(H\) is the a.e.-least. In particular the exact infimum of \(\|g\|_\infty\|1/g\|_\infty\), with value \(+\infty\) if no weights exist, is attained when finite and equals
\[
 \|H\|_\infty=\lim_{n\to\infty}\|H_n\|_\infty.
 \tag{2}
\]
For every fixed integer \(n\), \(\|H_n\|_\infty\) is the same sharp budget for the single resolvent \(R_n\). In the positive finite-measure case the essential supremum in (1) is just \(R_\lambda b_{\lambda,j}\). On a positive \(\sigma\)-finite space it is \(\sup_k R_\lambda(b_{\lambda,j}1_{E_k})\) for any increasing finite-measure exhaustion \(E_k\), by positivity, clipping, and \(L^2\) convergence. For complex or nonpositive operators (1) directly uses the modulus of each output over a prescribed order ball; no bounded regular modulus on \(L^2\) is assumed.

**Proof.** An order ball \(\mathcal B(b)\) is closed convex in \(L^2\), also when \(b=+\infty\) on a set. By induction every \(R_\lambda\)-invariant radius \(b\ge1\) dominates the finite iterates. Conversely, if \(|f|\le H_\lambda\), clip the modulus of \(f\) at \(b_{\lambda,j}\), retaining its complex phase. These truncations converge to \(f\) in \(L^2\) by dominated convergence. Their images have modulus at most \(b_{\lambda,j+1}\le H_\lambda\). The closed ball property gives \(|R_\lambda f|\le H_\lambda\). Thus \(H_\lambda\) is the least invariant extended radius above 1 for \(R_\lambda\).

For \(0<\mu\le\lambda\), write \(r=\mu/\lambda\). The resolvent identity and Neumann series give
\[
 R_\mu=\sum_{k\ge1}r(1-r)^{k-1}R_\lambda^k.
\]
The series converges in operator norm on \(L^2\) and its coefficients sum to one. So every \(R_\lambda\)-invariant order ball is \(R_\mu\)-invariant, and \(H_\mu\le H_\lambda\) a.e. Since the integer sequence increases, \(\mathcal B(H)\) is \(R_m\)-invariant for every integer \(m\): for \(n\ge m\) clip \(f\in\mathcal B(H)\) to \(H_n\), apply \(R_m\) inside \(\mathcal B(H_n)\), and take the strong limit. The Euler approximation \(R_n^{\lfloor nt\rfloor}f\to T(t)f\) in \(L^2\) now gives \(T(t)\mathcal B(H)\subseteq\mathcal B(H)\). Indeed the left side is the Bochner average of \(T(s)f\) over the sum of \(\lfloor nt\rfloor\) independent rate-\(n\) exponential variables, whose mean tends to \(t\) and variance tends to zero; strong continuity and the \(L^2\) bound imply convergence. Conversely, any \(T\)-invariant order ball is \(R_n\)-invariant by the Bochner average, and therefore its radius dominates \(H\) if normalized \(\ge1\).

A bounded radius \(h\ge1\) is \(T\)-invariant precisely when \(g=1/h\) gives \(\|gT(t)f\|_\infty\le\|gf\|_\infty\) for all \(f\in L^2\cap L^\infty\), by homogeneity. Scaling a weight lets us impose \(\operatorname*{ess\,inf}h=1\). If the least normalized radius \(H\) is bounded then its essential infimum is 1; otherwise division by a larger essential infimum would yield a smaller normalized radius. This proves the sharp constants and identical statement for each \(R_n\). Supremum in \(n\) commutes with the essential supremum, proving (2).

Classical positive obstacle iteration, for example [Bass, *Stochastic Processes*, §23, Prop. 23.4](https://www.cambridge.org/core/books/abs/stochastic-processes/optimal-stopping/8BB4C7094A511CD9989432B17173F2B7), constructs a least excessive majorant for a Markov process by maximum with the reward on discrete time grids. [Mugnolo, *Pointwise eigenvector estimates by landscape functions*, Rem. 3.7](https://arxiv.org/pdf/2301.06126#page=8) discusses resolvent moduli for eigenfunction bounds and explicitly distinguishes their possible nonexistence on the original Banach lattice. Here (1) uses order balls even without such a modulus; the exact directed resolvent comparison yields the least admissible radius and its norm. A targeted search did not locate the latter criterion for these named questions.

## 2. Positive, irreducible, strictly coercive counterexample

The obstruction can occur at any uniform \(L^\infty\) bound \(M>1\), even with exponential \(L^\infty\) decay, positivity improving at every positive time, self-adjointness, and compact resolvent. Fix \(b\in(0,1]\) with \(1+b\le M\). Take a set of pairs of atoms indexed by \(j\ge1\), give them positive weights \(2^{-j}\varepsilon_j/b^2\) and \(2^{-j}\), where \(\varepsilon_j=b/(j+1)\), and use the finite measure so obtained. On pair \(j\) put
\[
 L_j=j^2,\qquad
 K_j=\begin{pmatrix}-\varepsilon_j&b\\ \varepsilon_j/b&-1\end{pmatrix},
 \qquad G_j=L_jK_j-jI .
\]
Each \(G_j\) is self-adjoint in the weighted pair, with eigenvalues \(-j\) and \(-j-L_j(1+\varepsilon_j)\). The orthogonal direct sum \(G_0=\bigoplus_jG_j\) is self-adjoint on its natural domain. Put \(A_0=-G_0\ge I\); its resolvent is compact by the bound \(1/(1+j)\) on the \(j\)th block of \((1+A_0)^{-1}\).

The nonnegative projection
\[
 P_j=I+\frac{K_j}{1+\varepsilon_j}
 =\frac1{1+\varepsilon_j}
     \begin{pmatrix}1&b\\ \varepsilon_j/b&\varepsilon_j\end{pmatrix}
\]
has row sums at most \(1+b\), as its second row is \(\varepsilon_j/b\) times the first. The positive semigroup \(T_0(t)=e^{-tA_0}\) has block \(e^{-jt}(e^{-L_j(1+\varepsilon_j)t}I+(1-e^{-L_j(1+\varepsilon_j)t})P_j)\); hence its \(L^\infty\) norm is at most \((1+b)e^{-t}\). If \(T_0(t)h\le h\) for all \(t\) and \(h\) is bounded above and away from zero, the first coordinate derivative on each finite block gives \(b\,h_{j,1}\le(\varepsilon_j+j/L_j)h_{j,0}\), impossible for \(j\to\infty\).

For positivity improvement, let \(Bf=\delta\,\mu(\Omega)^{-1}(\int f\,d\mu)\,1\), where \(0<\delta<1/(2(1+b))\), and take \(A=A_0-B\). This is self-adjoint, \(A\ge(1-\delta)I\), with compact resolvent by the resolvent identity and a Neumann series at \(-1\). Its nonnegative closed form is in the source class. The bounded-perturbation series for \(T(t)=e^{-tA}\) is positive term by term, and the term with \(k\) insertions of \(B\) has \(L^\infty\) norm at most \((1+b)^{k+1}\delta^ke^{-t}t^k/k!\), by simplex integration. Thus
\[
 \|T(t)\|_{\infty\to\infty}
 \le (1+b)e^{-(1-(1+b)\delta)t}\le (1+b)e^{-t/2}.
\]
The term with one insertion is strictly positive on every atom for all nonzero \(f\ge0\) in \(L^2\): at an intermediate \(s\) the positive vector \(T_0(s)f\) is nonzero, so \(BT_0(s)f\) is a strictly positive constant, and \(T_0(t-s)1\) is positive on every atom. Finally \(T(t)\ge T_0(t)\) on positive functions. A contractive equivalent weight would give \(T(t)h\le h\) for the bounded reciprocal \(h\) (here \(1,h\in L^2\)), contradicting the block derivative above. For this example **each single \(R_\lambda\)** does admit a contractive equivalent weight: if \(\|T(t)\|_\infty\le M e^{-ct}\) then \(\|R_\lambda^k\|_\infty\le M(\lambda/(\lambda+c))^k\), by the gamma average, and \(\sum_{k\ge0}R_\lambda^k1\) is a bounded positive supersolution \(\ge1\) for that resolvent. Thus the exact uniformity of (2) is necessary, not just finiteness at every \(\lambda\).

## 3. Smooth interval counterexample and the finite positive contrast

A separate smooth local example is \(A=-d^2/dx^2-1\) with Dirichlet endpoints on \((0,\pi)\). It is nonnegative self-adjoint and positivity improving. The shifted heat semigroup is bounded on \(L^\infty\) for \(t\le1\) by \(e^t\); for \(t\ge1\) use the fixed time \(1\) \(L^2\)-to-\(L^\infty\) bound from the sine series and \(L^2\) contractivity at time \(t-1\). If \(h\) is a bounded reciprocal weight, \(0\le h-T(t)h\) pairs to zero against the strictly positive nullvector \(\sin x\), so \(T(t)h=h\). The sine expansion then forces \(h\) to be a multiple of \(\sin x\), incompatible with an essential lower bound.

In contrast, on any finite set of positive-mass atoms every positive semigroup in the source's sectorial form class does admit a weight. Indeed \(P=\lim_{t\to\infty}T(t)\) is the orthogonal projection onto \(\ker A=\ker A^*\): contraction excludes a nontrivial Jordan block at zero, sectoriality excludes any other purely imaginary eigenvalue, and the positive semidefinite real part of \(A\) implies \(Ax=0\Rightarrow A^*x=0\), with the same argument reversed. Write \(q=P1\ge0\). Its support and complement are isolated from one another for the generator: differentiating positivity gives nonnegative real off-diagonals of \(-A\), and \(Aq=A^*q=0\) force every cross-block entry to vanish by the equations at zero coordinates of \(q\), in both orientations. On the support take \(h=q\). On the complement the kernel is zero (positivity of \(P\) gives \(|Pf|\le\|f\|_\infty P1\), and the subspace is invariant), hence the restriction decays exponentially. Take \(h=\int_0^\infty T(t)1\,dt\) for that restriction. It is strictly positive at each remaining atom by continuity at zero and satisfies \(T(t)h\le h\) by shifting the integral. The assembled \(h\) has positive minimum and finite maximum.

## Earlier answer and distinct scope

The publicly posted TrueTuring solution already answered the literal nonpositive Problem 22. The distinct results asserted here are the positive strictly coercive counterexample and the remaining Problems 23–24; see the review report for the precise earlier source and scope.
