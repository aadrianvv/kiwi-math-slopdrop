# An explicit speed formula and the ballistic interval for finite-type Galton–Watson trees

Research proof, 19 December 2026.

**Source.** [Lyons–Pemantle–Peres, *Unsolved problems concerning random walks on trees* (1997), Question 2.4, PDF p. 8](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=8) asks for an explicit speed formula for simple random walk on an irreducible supercritical multitype Galton–Watson tree. We give one by convergent scalar integral iteration from the progeny laws, and extend to all positive biases. This is not a finite algebraic formula in the mean progeny matrix alone. [Aïdékon (2013)](https://arxiv.org/abs/1111.4313) gives a single-type speed formula; the single-type harmonic-ray densities of [Rousselin](https://arxiv.org/abs/1708.06965) and [Lin](https://arxiv.org/abs/1707.01811) are important precedents. [Dembo–Sun](https://arxiv.org/abs/1011.4056) construct a multitype reversing environment law and prove a CLT at the **recurrent** bias; their §1.2 also credits the transience boundary to Lyons and their Lemma 3.5 gives zero speed at the recurrent boundary. The upper phase is not asserted as new. In contrast, [Altok (2013)](https://doi.org/10.3150/11-BEJ416) characterizes a special reversible progeny-compatible setting. The new density below is stationary for the **forward harmonic ray**, with no assumed type reversibility. A targeted search found no matching general speed formula or multitype trap criterion.

## 1. Statement and explicit evaluation rule

There are finitely many types \(a\), with offspring-list pgfs \(F_a\), laws \(P_a\) of the descendant trees, and finite mean matrix \(A\). Assume \(A\) irreducible with spectral radius \(\rho>1\), and condition the original tree on survival, from any fixed starting type. The discrete-time walk gives weight \(\lambda>0\) to its parent and weight one to each child (the root has only its children). Let \(q=(q_a)\) be the extinction probabilities, \(E=\{a:q_a>0\}\), and
\[
\lambda_c=\rho\big(DF(q)_{E,E}\big),
\]
with value zero when \(E\) is empty. Then almost surely the speed exists, is deterministic and independent of the starting type, and is positive exactly for \(\lambda_c<\lambda<\rho\). In particular \(\lambda=1\) is always ballistic.

For transient \(\lambda\), compute the scalar escape value \(B(T)\) by the tree recursion with bottom truncation values one:
\[
B(T)=\frac{S(T)}{\lambda+S(T)},\qquad S(T)=\sum_{i}B(T_i).
\tag{1}
\]
The truncations decrease to the actual quenched probability to avoid the parent. Thus \(B=0\) exactly on extinction, almost surely. For each type pair \(a,b\), define a finite measure \(M_{ab}\) on \(s\ge0\) by taking under \(P_a\) one atom of weight one for each marked type-\(b\) root child \(i\), at the sibling sum \(s=\sum_{j\ne i}B(T_j)\), and taking expectation. Let
\[
\varphi_s(x)=\frac{x+s}{\lambda+x+s},\qquad
(\mathcal R g)_b(x)=\sum_a\int\frac{g_a(\varphi_s(x))}{\lambda+x+s}\,M_{ab}(ds).
\tag{2}
\]
This recursion integrates over offspring lists and independent escape values by type, with no law of the moving walk as input. Take \(Z=\sum_a\mathbb E_a B(T)>0\) and \(g^{(n)}=Z^{-1}\mathcal R^n{\bf1}\).

For a rooted subtree \(T\), define
\[
J_\lambda(T)=\sum_{y\in T}\lambda^{-|y|-1}\big(\lambda+\nu(y)\big)
      \prod_{u\preceq y}(1-B(T_u))^2,\qquad
\ell_\lambda(T)=1+\frac{\sum_i[1-B(T_i)+J_\lambda(T_i)]}{\lambda+S(T)}.
\tag{3}
\]
Here \(u\preceq y\) includes both endpoints on the root-to-\(y\) path. In the ballistic interval an explicit formula is
\[
\boxed{\quad v(\lambda)=
\left[
\lim_{N\to\infty}\frac1N\sum_{n=0}^{N-1}\sum_a
  \mathbb E_a\!\left[B(T)\,g^{(n)}_a(B(T))\,\ell_\lambda(T)\right]
\right]^{-1}.\quad}
\tag{4}
\]
In (4) the integrand of a finite tree is zero. The series in (3) have exponentially summable annealed depth contributions in the ballistic regime. For each finite number of transfer iterates and finite set of retained depths, all expectations can be evaluated by finite-depth truncations in (1), then the depth sums and final Cesàro limit. Indeed for any fixed iterate the integrands in (2) are continuous bounded in its scalar variables and the finite path measures have finite mass by finite means. The outer integrands at fixed cost depth are bounded by a constant times the sum of population and offspring counts with deterministic weights over finitely many levels. This gives a convergent algorithmic expression from the reproduction laws, not an expectation over unknown regeneration distributions.

## 2. Elementary tree facts including types of zero extinction probability

For \(\lambda<\rho\), transience on survival can be seen by truncating the lists at a large bounded size, retaining an irreducible mean matrix with radius \(\rho'>\max(1,\lambda)\). On this bounded-offspring tree its Perron population martingale has bounded second moment and a limiting value positive with positive probability from every type (orthogonal increments have variance \(O((\rho')^{-n})\)). The descendant limits give a conserved flow \((\rho')^{-|u|}W_u/W_o\) when the limit \(W_o>0\). Its energy for edge weights proportional to \(\lambda^{-|u|}\) is finite since the expected numerator is bounded by \(C\sum_n(\lambda/\rho')^n\), using the uniform descendant second moments. By the martingale convergence theorem, an original surviving tree contains such a positive-flow truncated descendant almost surely: given each revealed generation, if it is nonempty then a chosen vertex has a uniform positive probability of such a descendant; conditional probabilities of the event that the tree contains one tend to the event's indicator. Thomson's principle then gives transience. This also establishes \(1-q_a>0\) for every type. A finite tree has escape value zero. Convergence of the depth truncations in (1) follows because on a locally finite tree a walk cannot remain forever in a fixed finite set without departing along some edge; reaching all depths before the parent is equivalent, up to null events, to never visiting the parent.

The marked matrix at \(s=0\) is \(D=DF(q)\): the marked child's survival does not enter the test that all its siblings are extinct. Write \(r={\bf1}-q>0\). Convexity of \(F_a(q+tr)\) gives \(Dr\le r\), with strict inequality in the rows for which at least two children are possible. Such a row exists by supercriticality. In any other row the progeny count is at most one, so \(D\) equals \(A\) on that row. The substochastic matrix \(\operatorname{diag}(r)^{-1}D\operatorname{diag}(r)\) has no closed stochastic class: such a class would contain only equality rows, and would then be closed under \(A\), violating its irreducibility and the existence of a strict row. Hence \(\rho(D)<1\).

If \(b\in E\) and \(M_{ab}(\{0\})>0\) then \(a\in E\), since a type-\(b\) child can also become extinct, making the entire prescribed offspring list extinct with positive probability. Conditioned on extinction at a type in \(E\), the tree is a multitype subcritical process on \(E\), with offspring matrix \(\widehat A_{ab}=q_bD_{ab}/q_a\). This proves the relevance of the **restricted** matrix in \(\lambda_c\). For example take type A to have exactly one A and one B, and type B to have one A with probability \(\varepsilon\in(0,1)\) and no offspring otherwise. The mean is irreducible and supercritical, \(q_{\mathrm A}=0,q_{\mathrm B}=1-\varepsilon\), and \(\rho(D)=1-\varepsilon\), but \(\lambda_c=0\). The only finite bushes are single B vertices, so the full Jacobian radius would give a false trap threshold.

## 3. Harmonic-ray stationarity by bounded transfer

On surviving trees the harmonic next-child rule is \(B(T_i)/S(T)\), by independent successive root returns and first successful departure. A typed tree law with density \(xg_a(x)\), \(x=B(T)\), with respect to the finite reference \(\sum_a P_a\), goes under this rule to density \(x(\mathcal Rg)_a(x)\). To check this, sum over all possible marked children, expose the type and the sibling trees (independent of the marked descendant conditional on its type), and use
\[
\frac{x}{x+s}\,\varphi_s(x)g_a(\varphi_s(x))
=\frac{x}{\lambda+x+s}g_a(\varphi_s(x)).
\]
Zero escape children have zero mass, and root mass is zero on extinction. The claim follows from (2) and in particular preserves total mass.

Along a sequence of marked-parent kernels the change of variable is a composition of \(\varphi_s\)'s with matrices
\(\begin{pmatrix}1&s\\1&\lambda+s\end{pmatrix}\).
The product of reciprocal denominators along that sequence equals \(1/(Cx+D')\), with nonnegative \(C,D'\) and \(D'>0\), by multiplying the matrices. Starting from the constant \(1/Z\) thus gives \(g_b^{(n)}\) a positive mixture of those reciprocals. It follows on \([0,1]\) that \(g_b^{(n)}\) is nonincreasing and \(xg_b^{(n)}(x)\) is nondecreasing. By mass preservation,
\[
xg_b^{(n)}(1)\le x g_b^{(n)}(x)\le g_b^{(n)}(1)\le(\mathbb E_b B)^{-1}.
\tag{5}
\]
The derivatives of \(g_b^{(n)}\) on \(x>0\) are bounded in magnitude by \(g_b^{(n)}(x)/x\) (differentiate the reciprocal or use difference inequalities inside the finite marked-path integrals). Thus Cesàro averages are locally equicontinuous.

For \(\lambda<1\), on an infinite tree \(B\ge1-\lambda\), by restricting to an infinite ray or applying (1) through truncations of that ray. The interval \([1-\lambda,1]\) is invariant under every \(\varphi_s\), and (5) there bounds \(g^{(n)}\) uniformly. If \(\lambda\ge1\), choose \(\delta>0\) with \(\rho(M([0,\delta]))<\lambda\), possible by \(\rho(D)<1\). In (2), when \(s>\delta\) the argument of \(g_a\) is bounded away from zero, where (5) gives a uniform bound. On \(s\le\delta\), bound the denominator below by \(\lambda\). The vector of sup norms on \([0,1]\) then satisfies a recurrence dominated by a fixed vector plus \(\lambda^{-1}M([0,\delta])^T\) times itself, hence is uniformly bounded. In this case take locally uniform limits for \(x>0\) and extend each limit by its monotone right limit at 0.

Write \(I_\lambda=[1-\lambda,1]\) for \(\lambda<1\) and \(I_\lambda=[0,1]\) otherwise. Arzelà–Ascoli on compacts and dominated convergence give a subsequential Cesàro limit \(g\) satisfying \(\mathcal Rg=g\) on \(I_\lambda\): the Cesàro difference is \((g^{(N)}-g^{(0)})/N\), and when needed one passes to \(x=0\) by the monotone right limit. Its tree density has total mass one. It inherits (5); some \(g_a(1)>0\), and whenever \(A_{ab}>0\), invariance and \(\int(\lambda+1+s)^{-1}M_{ab}(ds)>0\) propagate a constant positive lower bound from \(a\) to \(b\). Thus every \(g_b\) on \(I_\lambda\) is bounded above and below by positive constants, and the invariant tree law \(\Pi\) is equivalent to the surviving-tree mixture over all types.

This law is ergodic for the harmonic-ray Markov chain. If \(f\) is a bounded harmonic function for the stationary chain, equality in stationary conditional Jensen gives \(f(T_i)=f(T)\) for every surviving child almost surely under \(\Pi\), therefore under all \(P_a\) on survival. Some possible offspring list has two children, and each can survive with positive probability; conditional on their types and survival their trees are independent, with their full surviving marginal laws. Their \(f\)'s agree almost surely, so \(f\) is constant for at least one type. Any possible child type of a type with constant \(f\) inherits that constant by conditioning on the list and the child's survival; irreducibility propagates it to every type. This argument implies shift ergodicity by conditioning a shift-invariant event on the current state and using martingale convergence. It still applies when the transition also emits a mark (here a last-exit segment), since the conditional future from the next tree depends only on that tree. Equivalent invariant tree laws are unique: their stationary path laws are mutually absolutely continuous (the kernel is the same), and an ergodic average of a bounded test must have the same almost sure value for both. Hence all subsequential Cesàro limits describe the same tree measure. No aperiodicity of the type matrix is required.

## 4. Finiteness of returning costs throughout the ballistic interval

Put
\[
(\mathcal R_2 g)_b(x)=\sum_a\int \frac{\lambda}{(\lambda+x+s)^2}
                                      g_a(\varphi_s(x))\,M_{ab}(ds).
\tag{6}
\]
For \(\lambda\ge1\) use the Doob kernel from \((b,x)\) to the marked ancestor \((a,\varphi_s(x))\) with mass \(g_a(\varphi_s(x))\,M_{ab}(ds)/[(\lambda+x+s)g_b(x)]\), a probability by \(\mathcal Rg=g\). Then \(\mathcal R_2^n{\bf1}\) equals \(g_b(x)\) times its expectation of the product of \(\lambda/(\lambda+x_j+s_j)\) over the \(n\) steps divided by the last \(g\). With \(\delta\) as in §3, the chance of \(L\) consecutive \(s_j\le\delta\) is at most \(C\|(\lambda^{-1}M([0,\delta])^T)^L\|\), by cancellation of intermediate \(g\)'s. Fix \(L\) with this at most \(1/2\). The extra factors are at most one, and any \(s>\delta\) gives a factor at most \(\lambda/(\lambda+\delta)<1\). The conditional block argument and bounds on \(g\) give \(\|\mathcal R_2^n{\bf1}\|_\infty\le C\vartheta^n\) for \(\vartheta<1\).

For \(\lambda<1\), the same Doob representation works on \(I_\lambda\) with the extra factor uniformly at most \(\lambda\), so gives exponential decay there. We also evaluate \(\mathcal R_2^n{\bf1}\) at \(x=0\) for finite descendant trees whose types are in \(E\). Until the first positive sibling sum all ancestors are of types in \(E\) and the transfer restricted to \(x=0\) is \(D_{E,E}^T/\lambda\). A positive \(s\) is at least \(1-\lambda\), sends the state into \(I_\lambda\), and has bounded integral mass in (6). Split at this first positive sibling. For \(\lambda>\lambda_c\) the two resulting geometric bounds (powers of \(D_{E,E}^T/\lambda\) and exponential decay on \(I_\lambda\)) again give \(C\vartheta^n\) for some \(\vartheta<1\), including the all-zero-sibling term. If there are no leaves there are no required evaluations at \(x=0\).

To interpret (3), add an absorbing parent \(o^*\) and give its bond to the root conductance 1; the total incident conductance at \(y\in T\) is \(c(y)=\lambda^{-|y|-1}(\lambda+\nu(y))\). If \(h(y)=P_y(\tau_{o^*}<\infty)=\prod_{u\preceq y}(1-B(T_u))\), the killed Green function satisfies \(G^{o^*}(y,o)/c(o)=h(y)\), by counting the sole possible successful jump from \(o\) to the parent. Reversibility gives \(G^{o^*}(o,y)=c(y)h(y)\). Summing the probability of being at \(y\) before killing times the conditional chance \(h(y)\) of eventual killing gives \(\mathbb E_o[\tau_{o^*};\tau_{o^*}<\infty]=J_\lambda(T)\). All nonnegative sums are justified by Tonelli; finite trees have \(h=1\).

For a fixed depth \(n\), sum its contribution in \(J_\lambda\) over initial type laws. Successive off-spine independence along every marked ancestry and the factorization
\[
\lambda^{-|y|}\prod_{u\prec y}(1-B(T_u))^2
=\prod_{u\prec y}\frac{\lambda}{(\lambda+S(T_u))^2}
\]
make that contribution exactly
\[
\sum_b\mathbb E_b\!\left[
  \frac{\lambda+\nu}{\lambda}(1-B)^2\,(\mathcal R_2^n{\bf1})_b(B)\right].
\]
The exponential bound on the visited escape states and finite means prove summability. Thus \(\sum_a\mathbb E_a J_\lambda<\infty\), and also \(\sum_a\mathbb E_a\ell_\lambda<\infty\), by independence of descendant trees by their types and finiteness of \(A\). The uniform bound (5) justifies dominated convergence of the Cesàro speed integrals along every subsequence obtained in §3. Uniqueness there proves convergence of the entire scalar sequence in (4).

## 5. Last departures, speed and the nonballistic cases

In a surviving descendant tree start at its root and condition the quenched walk never to hit its artificial parent. Before its last departure from the root, each failed attempt goes to child \(i\) and returns, with probability \((1-B(T_i))/(\lambda+\nu)\) before conditioning. A terminating attempt either uses the parent (excluded by conditioning) or chooses a child never to return, with respective probabilities \(\lambda/(\lambda+\nu)\) and \(B(T_i)/(\lambda+\nu)\). Iterating the strong Markov property at the actual return times gives a geometric number of returning excursions: conditioning the terminal choice on being an escaping child does not change this preceding failed-excursion list. The successful child's law is the harmonic rule. A returning excursion into \(i\) costs its outgoing step plus its conditional return duration. The mean time up to and including the last departure is therefore \(\ell_\lambda(T)\) in (3). At the next child, conditional on the successful departure, the remaining walk is precisely a walk conditioned never to hit its own parent. This factorization of successive finite lists of returning excursions and the final escape event is an application of ordinary Markov conditioning, not optional stopping at a last-exit time.

Along the limit ray this gives a stationary ergodic tree-and-segment process when the initial tree law is \(\Pi\). If \(S_n\) is the time of the successful arrival at ray level \(n\), then \(S_n/n\to\int\ell_\lambda\,d\Pi\), also for infinite integral by truncation in Birkhoff's theorem. For finite integral this also gives \((S_{n+1}-S_n)/n\to0\); during a segment the distance differs from level \(n\) by at most its length. This proves positive speed (4). Equivalence of \(\Pi\) proves this quenched conclusion for surviving trees of every initial type. Starting instead with an artificial reflecting parent simply prepends finitely many returning trials before the one that never returns to the parent (the quenched success probability is \(B>0\)); the true root-neighbor walk is obtained by deleting the finitely many root-parent round trips. These finite changes do not affect speed.

If \(0<\lambda\le\lambda_c\) (hence \(\lambda<1\) and \(E\ne\emptyset\)), the finite-tree law conditioned on extinction has a type \(c\) with infinite expected return cost \(J_\lambda\): choose a type of a Perron class of \(\widehat A\) of radius \(\lambda_c\); throughout a finite tree \(B=0\) and \(J_\lambda\ge\sum_y\lambda^{-|y|}\), whose expectation diverges by the generation means. Such a trap can be attached with positive probability to a surviving parent configuration. To see this with arbitrarily many types of zero extinction probability, start with any supported offspring list of length at least two, pick one of its child types, and extend a supported marked type path to \(c\) by irreducibility, choosing a supported list at each path vertex. Use the **last** list of length at least two in this construction. Its marked child is connected to \(c\) by a sequence of supported unary lists, so this child can have a finite subtree with infinite conditional mean return cost when that sequence is imposed. Some other child of the branching list can survive independently. On this positive-probability configuration the branching root is infinite, its list length is fixed, and the finite trap has infinite mean cost. The positive lower bound for \(g\), and \(B\ge1-\lambda\) there, show \(\int\ell_\lambda\,d\Pi=\infty\).

Project the walk onto the infinite-descendant backbone and discard all finite excursions. The embedded walk has exactly the original bias on that leafless multitype tree, whose mean matrix is \(\operatorname{diag}(r)^{-1}A\operatorname{diag}(r)\) by independent survival of children, so is irreducible and supercritical. Its last-exit clock is linear by the already-proved leafless case. Full and embedded walks have the same ultimate ray and matching last exits after erasure. Therefore for \(S_n\le t<S_{n+1}\) the number of backbone jumps by \(t\) is \(O(n)\), while \(t/n\ge S_n/n\to\infty\); the projected distance is \(o(t)\). Its additional distance while inside a finite bush is \(O(\log(t+2))\) almost surely: conditional on the entire marked backbone and the finite-root types, the uninspected bushes have independent extinction-conditioned laws, of uniformly exponentially decaying height by \(\rho(\widehat A)<1\). One may reveal each bush when first entered (the walk cannot use its shape before entering); there are at most \(t\) such discoveries by time \(t\). Union bounds on the first \(n\) discovered heights and summable exponential tail thresholds \(C\log(n+2)\) prove the assertion. This gives actual speed zero, not merely zero liminf.

Finally for \(\lambda\ge\rho\), the nonnegative Perron generation martingale stays bounded almost surely, so the level population is at most \(C(T)\rho^n\). The reversible mass of the radius-\(n\) ball for this bias is \(O_T(n+1)\) (sum the adjacent-level conductances). The finite-propagation bound for a reversible contraction \(P\) between two sets at distance \(d\) is \(2e^{-d^2/(2n)}\) in \(n\)-step \(\ell^2\) norm: expand \(P^n=\mathbb E[T_{|S_n|}(P)]\) in Chebyshev polynomials using a simple symmetric walk \(S_n\), use norm at most one per polynomial and zero matrix element for degree \(<d\), and use the symmetric binomial tail. Against a point density and the indicator of distances \([\epsilon n,n]\), its prefactor is at most \(C(T)\sqrt{n+1}\). The resulting summable tail and Borel–Cantelli give zero speed here as well. This last phase is separate from the speed calculation in the transient regime.
