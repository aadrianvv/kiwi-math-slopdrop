# A Polish strong-Feller model of a measurable heat-kernel semigroup

Research manuscript, December 2026. No claim here about càdlàg versions or literal use of the integrated \(L^2\) metric.

## 1. Statement and antecedents

Let \((E,\pi)\) be a standard Borel probability space. Suppose that \(p_t(x,y)\), for \(t>0\), are nonnegative measurable transition densities relative to \(\pi\), with stochasticity, symmetry and the Chapman–Kolmogorov law holding almost everywhere for each choice of times. Suppose the associated operators \(P_t\) are continuous on \(L^1(\pi)\) in the strong operator sense for \(t>0\) (no continuity at zero is assumed). In particular it is enough that \(p_t\) are \(L^2(\pi\otimes\pi)\) and continuous there on \(t>0\).

**Theorem.** There is a Polish state space \(X\), a probability measure \(\mu\) with full support there, and a measurable map \(\Phi:E\to X\) modulo a null set such that \(\mu=\Phi_*\pi\), with a Markov transition semigroup \(T_t\) on \(X\) and the following properties.

1. For each \(t>0\), \(T_t(\Phi(x),\cdot)=\Phi_*(p_t(x,\cdot)\pi)\) almost surely in \(x\). The push-forward Markov process therefore has the same stationary transition laws, and \(T_t\) is symmetric with invariant \(\mu\). The kernels admit densities relative to \(\mu\) at every point for \(t>0\).
2. \((t,x)\mapsto T_t(x,\cdot)\) is jointly continuous in total variation on \((0,\infty)\times X\). If \(t_n\downarrow0\) and \(x_n\to x\), then \(T_{t_n}(x_n,\cdot)\) converges weakly to \(\delta_x\). In particular this is a strong-Feller semigroup for positive times and jointly weakly continuous up to time zero, with \(T_0(x,\cdot)=\delta_x\). Setting \(T_0\) this way gives a Markov process in the finite-dimensional-distribution sense by the ordinary extension theorem.
3. If the \(L^2\) heat-kernel assumption holds, the model can be chosen with **finite jointly continuous symmetric transition densities** on \((0,\infty)\times X\times X\), satisfying stochasticity and Chapman–Kolmogorov pointwise. If the input is a Towsner pseudofinite Markov chain, the output preserves every stationary-sampled density array, including the diagonals, at any prescribed finite collection of times.

The word “Feller” here means \(T_t C_b(X)\subset C_b(X)\) and stochastic continuity (we also prove \(T_tB_b(X)\subset C_b(X)\) for positive times and joint weak continuity). It is not a claim of a sup-norm \(C_0\) semigroup on a locally compact space, or of right-continuous sample paths in the specified topology. Such path regularity is a different problem and does not follow from strong Feller alone.

This supplies a canonical quotient answer to [Aldous’s compactification problem](https://www.stat.berkeley.edu/~aldous/Research/OP/compact.html) and its exact [19 September 2018 slide-20 formulation](https://www.stat.berkeley.edu/~aldous/Talks/OP2018.pdf#page=20) for each actual heat-kernel limit of the kind under discussion. The slide asks for a complete separable compatible metric and the Feller property; the time-integrated \(L^2\) metric there is given as an example, not as a mandatory formula. We work on the canonical state space of distinct heat-kernel rows, with null-state enlargement/reduction when required. This quotient is essential: the literal version preserving every labelled point of the atomless interval is false in general, even after null-row changes (§6). The result does not assert a separate original subsequential dichotomy for sequences lacking a bounded heat trace. [Towsner, Limits of Sequences of Markov Chains, Definition 2.6 and §2.3](https://arxiv.org/pdf/1404.3815v3#page=4) provides the measurable limit and precisely the positive-time \(L^2\) continuity and diagonal identities used here, not the topology or zero-time regularity. The background topology literature includes [Beznea–Boboc–Röckner, Theorem 2.2 and Corollary 3.4](https://arxiv.org/pdf/math/0512524), which realize strongly continuous sub-Markovian resolvents by right processes on Lusin enlargements and obtain quasi-regular topologies for semi-Dirichlet forms. Those results do not assert the present Polish row topology, everywhere jointly continuous heat densities, or preservation of sampled diagonal densities. Row completion itself is an analogue of [Lovász–Szegedy, Theorem 3.1](https://arxiv.org/pdf/1002.4377#page=6) for pure graphons. Deleting branching entrance points has a classical Ray-compactification analogue; it cannot be replaced by an assertion that every point of the raw metric completion is regular. [Beznea–Cîmpean–Röckner, arXiv:2211.14789](https://arxiv.org/abs/2211.14789) is relevant for distinguishing strong-Feller kernels from path-regular realizations, and [Beznea–Cîmpean–Röckner, arXiv:2410.04861](https://arxiv.org/abs/2410.04861) obtains Hunt realizations under further Lyapunov/topological hypotheses. No exact earlier topology-and-regularity theorem for the Towsner limit problem surfaced in a targeted primary and repository screen.

## 2. Metric row completion and entrance laws

Use \(P_t\) on each \(L^p(\pi)\) as usual. Fix \(p=2\) under the \(L^2\) heat-kernel assumption, and \(p=1\) otherwise. It is a positivity-preserving contraction on \(L^1,L^2,L^\infty\), preserves constants and integrals, and symmetry gives self-adjointness on \(L^2\) and \(L^1\)-\(L^\infty\) duality. Under the \(L^2\) assumption the kernels' norm continuity gives operator-norm continuity on \(L^2\) at positive times. In the general case use the assumed strong \(L^1\) continuity there. The semigroup law holds as an operator law at all positive times. On a common conull Borel set \(E_0\), the rows \(p_q(x,\cdot)\) for \(q\in\mathbb Q_+\) are \(L^p\) probability densities and satisfy
\[
p_q(x,\cdot)P_r=p_{q+r}(x,\cdot),\qquad q,r\in\mathbb Q_+ .
\tag{1}
\]
The notation \(fP_r=P_rf\) treats \(f\) as an input density and uses symmetry; the operator is otherwise applied to functions in the usual way. The map \(x\mapsto(p_q(x,\cdot))_q\) is measurable into the countable product
\(\mathcal X_0=\prod_{q\in\mathbb Q_+}L^p(\pi)\). Indeed the row field is strongly measurable, for example by finite product approximation in the joint \(L^p\). Let \(Z\) be the support of its push-forward \(\mu\) in this product, a closed Polish subspace. Almost every image point lies in \(Z\), and \(Z\) lies in the closure of the image of \(E_0\). Remove the exceptional original points as needed (or define their images arbitrarily). For \(z\in Z\) write \(g_q(z)\) for its \(q\)-row. The probability-density property and (1) extend to all \(z\in Z\) by the \(L^p\) contraction.

For real \(t>0\), put \(g_t(z)=g_q(z)P_{t-q}\) for any rational \(q<t\). Independence from the rational follows from (1) and the semigroup law; the result at rational \(t\) agrees with its existing coordinate. For all \(s,t>0\),
\[
g_{s+t}(z)=g_s(z)P_t .
\tag{2}
\]
For each fixed real \(t>0\), \(g_t(\Phi(x))=p_t(x,\cdot)\) for almost every \(x\), by Chapman–Kolmogorov with a fixed rational \(q<t\). The map \((t,z)\mapsto g_t(z)\) is jointly \(L^p\)-continuous at every positive time: use a fixed rational \(q<t\) in a neighborhood, the contraction in its input, and strong continuity of \(P_{t-q}\) at its strictly positive time. In particular (2) is a family of consistent entrance laws at every \(z\in Z\).

For \(t>0\) put \(T_t(z,\cdot)=\Phi_*(g_t(z)\pi)\), at first on all \(Z\). This family has the positive-time semigroup law on all of \(Z\), by (2) and the identification of the original rows for almost every \(x\) at each fixed time. Its transition laws are absolutely continuous relative to \(\mu\). Joint \(L^p\) continuity on a probability space implies joint \(L^1\) continuity and gives joint total-variation continuity of these transition laws. However, on the raw completion \(Z\), nothing yet forces \(T_t(z,\cdot)\) to approach \(\delta_z\) as \(t\downarrow0\).

## 3. A full-measure Polish set of regular entrance points

Choose a countable algebra \(\mathcal A\) generating the Borel sets of the original standard space. For \(A\in\mathcal A\) and positive integers \(m\), take the bounded resolvent tests
\[
g=R_m\mathbf1_A=\int_0^\infty e^{-mu}P_u\mathbf1_A\,du .
\tag{3}
\]
The integral can be defined in \(L^1\), with norm bound \(1/m\) in \(L^\infty\). From the semigroup law and translation of the integral,
\[
\|P_t R_m f-R_m f\|_\infty
 \le 2(1-e^{-mt})\|f\|_\infty/m
 \le 2t\|f\|_\infty .
\tag{4}
\]
All estimates with supremum norm on the original space use its essential norm.

For each such \(g\) and rational \(h>0\) define, for \(0<t<h\) and every \(z\in Z\),
\[
V_{h,g}(t,z)=
\left\langle g_t(z),(P_{h-t}g)^2\right\rangle
-\left\langle g_h(z),g\right\rangle^2.
\tag{5}
\]
This is a variance under \(g_t(z)\pi\) by (2). It is nonnegative and nondecreasing in \(t\): if \(t<s<h\), Jensen applied to \(P_{s-t}\) gives
\((P_{h-t}g)^2\le P_{s-t}[(P_{h-s}g)^2]\) almost everywhere, and (2) handles its integration. For fixed \(t,h,g\), the variance is continuous in \(z\) by the \(L^1\)-continuity of the two rows and boundedness of the tests.

Take \(X\subseteq Z\) to be the set on which \(\lim_{t\downarrow0}V_{h,g}(t,z)=0\) for every listed \((h,g)\). It is \(G_\delta\): use a fixed rational sequence \(t_j\downarrow0\) below \(h\), and write this condition as \(\bigcap_{k\ge1}\bigcup_j\{V_{h,g}(t_j,\cdot)<1/k\}\). Thus \(X\) admits a complete compatible metric and is separable. It has \(\mu\)-measure one. Indeed the \(\mu\)-integral of (5) equals
\(\|P_{h-t}g\|_2^2-\|P_h g\|_2^2\) by stationarity, which tends to zero by (4) and boundedness. Nonnegative variance, monotonicity and countability give the assertion. Since \(\mu\) has full support on \(Z\), its restriction has full support on the subspace \(X\). Every \(T_t(z,\cdot)\) is absolutely continuous relative to \(\mu\), hence charges \(X\) fully; restrict the semigroup to it.

Consider \(z_n\to z\) in \(X\), \(t_n\downarrow0\), and \(Y_n\) with law \(T_{t_n}(z_n,\cdot)\). For rational \(h>0\) and any resolvent test \(g\) above, the variable
\[
\langle g_h(Y_n),g\rangle
\]
converges in probability to \(\langle g_h(z),g\rangle\). In fact the variance of \(P_{h-t_n}g\) under \(g_{t_n}(z_n)\pi\) is \(V_{h,g}(t_n,z_n)\), and its mean is \(\langle g_h(z_n),g\rangle\). For every fixed \(\eta\in(0,h)\), eventually \(V_{h,g}(t_n,z_n)\le V_{h,g}(\eta,z_n)\to V_{h,g}(\eta,z)\); then let \(\eta\downarrow0\). Replacing \(P_{h-t_n}g\) by \(P_hg\) costs \(o(1)\) in essential supremum by (4) and the contraction, and \(g_h(\Phi(x))=p_h(x,\cdot)\) almost surely. This proves the scalar convergence without requiring any uniform bound on small-time heat densities.

## 4. The row laws are tight in \(L^p\), not just in scalar coordinates

Fix rational \(h>0\), let \(b=h/2\), and write \(F(y)=p_b(y,\cdot)\) as an \(L^p(\pi)\)-valued random variable. It has \(L^1\) norm one, and in the \(p=2\) case it also belongs to \(L^2(\pi;L^2(\pi))\). For almost every \(x\) in the original model,
\[
p_h(x,\cdot)=\int p_b(x,y)F(y)\,\pi(dy)
\tag{6}
\]
as a Bochner integral. In the \(p=2\) case integrability in (6) follows by Cauchy–Schwarz from \(p_b(x,\cdot)\in L^2\) and \(F\in L^2(\pi;L^2)\). Given a tolerance, choose a finite-valued simple approximation \(F'\). Its error can be made arbitrarily small in \(L^2(\pi;L^2)\) for \(p=2\), or in \(L^1(g_b(z)\pi;L^1)\) with \(\|F'\|_1\le1\) for \(p=1\), by separability and strong measurability. Replacing \(F\) by \(F'\) in (6) yields a vector in a fixed compact finite-dimensional convex hull. Integrating the approximation error over the lifted law \(g_{t_n}(z_n)\pi\) gives at most
\[
\int g_{t_n+b}(z_n)(y)\|F(y)-F'(y)\|_p\,\pi(dy),
\tag{7}
\]
by the entrance-law identity. By positive-time joint \(L^p\) continuity, \(g_{t_n+b}(z_n)\to g_b(z)\) in \(L^p\). For \(p=2\), Cauchy–Schwarz and the uniform bound on these \(L^2\) norms bound (7) by a constant times the \(L^2(\pi;L^2)\) approximation error. For \(p=1\), the norm in the integrand is at most two, so (7) differs by \(o(1)\) from the error integrated against \(g_b(z)\pi\). Thus (7) is arbitrarily small for all sufficiently large \(n\) in either case.

This proves tightness of the laws of \(g_h(Y_n)\) as \(L^p(\pi)\)-valued variables. More explicitly, for each \(j\) choose a compact set \(K_j\) (the convex hull above), so that \(\operatorname{dist}(g_h(Y_n),K_j)\le2^{-j}\) with probability at least \(1-\varepsilon 2^{-j}\) for all sufficiently large \(n\), by Markov's inequality. Enlarge each \(K_j\) by finitely many compact sets to handle its finitely many initial \(n\) (individual laws on a Polish space are tight). The intersection of the closed \(2^{-j}\)-neighborhoods of the resulting compact sets is closed and totally bounded, hence compact in \(L^p\), and has probability at least \(1-\varepsilon\) for every \(n\). This argument is why the row completion yields an actual topological stochastic-continuity result; convergence of finitely many test coordinates alone would not suffice.

The tests in (3) separate the relevant possible row limits. Put
\(\mathcal H=\{f\in L^p(\pi):\|P_s f-f\|_p\to0 \text{ as }s\downarrow0\}\), a closed linear subspace by contraction. All \(g_q(w)\) for \(w\in Z,q>0\) belong to \(\mathcal H\), by (2) and positive-time continuity. For \(f\in\mathcal H\), the Abel means \(m R_m f\to f\) in \(L^p\): split the positive integral at a small fixed time, using strong continuity for small \(s\) and contraction for its exponentially weighted tail. If \(f\) integrates to zero against all tests (3), symmetry and Fubini give
\(\langle m R_m f,\mathbf1_A\rangle=0\) for all \(m,A\), and hence \(\langle f,\mathbf1_A\rangle=0\) for the countable generating algebra. Thus \(f=0\).

The row laws are supported in \(\mathcal H\). By tightness, any weak subsequential limit there has all its resolvent test values equal to those at \(g_h(z)\), by the convergence in §3. Countable separation forces the limit to be the point mass at \(g_h(z)\). Consequently
\[
\|g_h(Y_n)-g_h(z)\|_p\ \longrightarrow 0
\quad\hbox{in probability, for every rational }h>0.
\]
The countable product topology lets these statements combine into \(Y_n\to z\) in probability in the subspace \(X\) (truncate the summably weighted product metric). Therefore \(T_{t_n}(z_n,\cdot)\Rightarrow\delta_z\), as asserted. The proof only uses \(t_n\to0\) with positive terms, not monotone decrease.

## 5. Stationary densities, pointwise CK in the Hilbert case, and arrays

For precision let \(\mathcal F=\sigma(\Phi)\) on the original space, completed modulo \(\pi\). For every positive \(t\) and bounded measurable \(f\), \(P_t f(x)=\langle g_t(\Phi(x)),f\rangle\) almost surely, hence is \(\mathcal F\)-measurable. Contraction and bounded approximation give \(P_t(L^1(\pi))\subset L^1(\mathcal F,\pi)\). For every \(z\in X\), \(g_t(z)=P_{t-q}g_q(z)\) with \(q<t\) rational, so \(g_t(z)\) belongs to this range of \(\mathcal F\)-measurable functions. By the pullback isometry it has a version \(k_t(z,\cdot)\) as an element of \(L^1(\mu)\), with \(k_t(z,\Phi(x))=g_t(z)(x)\) almost surely. This is a density for \(T_t(z,\cdot)\). The \(L^1(\mu)\)-row map is continuous, so jointly measurable representatives exist (a Borel \(L^1\)-valued map into a separable space can be approximated by countably valued maps with summable errors, yielding a jointly measurable version). These observations also give the corresponding stationary law and detailed balance. In the \(p=2\) case the same factorization applies in \(L^2\), and the canonical choice of density is
\[
\mathcal K_t(z,w)=\langle g_{t/2}(z),g_{t/2}(w)\rangle_{L^2(\pi)} .
\tag{8}
\]
It is finite, nonnegative, symmetric, and jointly continuous for \(t>0\) and all \(z,w\in Z\). For fixed \(z\) and \(\pi\)-almost every original \(y\), the value at \(w=\Phi(y)\) equals \(P_{t/2}g_{t/2}(z)(y)=g_t(z)(y)\). Thus (8) integrates to one and is the actual transition density, for every \(z\). For any \(z,w\) and \(s,t>0\),
\[
\int \mathcal K_s(z,v)\mathcal K_t(v,w)\,\mu(dv)
=\langle g_s(z),g_t(w)\rangle
=\langle g_{(s+t)/2}(z),g_{(s+t)/2}(w)\rangle.
\tag{9}
\]
The first equality uses the row identification just proved. If \(s<t\), transfer \(P_{(t-s)/2}\) between the two sides of the inner product by symmetry and (2); if \(t<s\) reverse the roles, and \(s=t\) is immediate. Hence (9) is pointwise Chapman–Kolmogorov. All conclusions restrict to \(X\), since its complement is \(\mu\)-null.

Fix \(t>0\). For almost every \((x,y)\) under \(\pi\otimes\pi\),
\[
k_t(\Phi(x),\Phi(y))=p_t(x,y).
\]
To fix the diagonal in the pseudofinite case, use (8). The diagonal axiom and the row pullback give
\[
\mathcal K_t(\Phi(x),\Phi(x))=\|p_{t/2}(x,\cdot)\|_2^2=p_t(x,x)
\]
almost surely. Thus the off-diagonal and diagonal agreements hold simultaneously for iid samples and any prescribed finite set of times, proving the array assertion. Neither this part nor the regularity construction requires the original presentation to be one-to-one on states with identical rows at all positive times. In the general \(p=1\) case we only claim the measurable densities and Feller conclusions in items 1–2, not finite pointwise continuous densities or a specified diagonal version.

## 6. Why the labelled-interval version is false

Partition \([0,1]\) into three measurable sets of Lebesgue mass \(1/3\), say three half-open intervals with endpoint conventions. With \(A(x)\) the part containing \(x\), the densities
\[
p_t(x,y)=1+2^{-t}(3\mathbf1_{\{A(x)=A(y)\}}-1)
\tag{10}
\]
satisfy the pseudofinite axioms with heat trace \(1+2\cdot2^{-t}\) and hence trace \(2\) at time 1. They are an actual limit of uniformly stationary finite chains: take three fibers with \(N\) equally weighted microscopic states each, macro generator \((\log 2)(\Pi-I)\) with \(\Pi\) averaging over the three fibers, split each macro jump uniformly over copies in its target fiber, and use internal generator \(N(\mathrm{fiber\ average}-I)\). Microscopic nonconstant fiber modes have positive-generator eigenvalues \(N+2\log(2)/3\). Their total heat-trace contribution is at most \(3N e^{-Nt}\), and their error in each stationary-normalized row density is bounded by the same quantity. The microscopic heat trace is continuous and strictly decreasing to 1, so normalizing it to equal 2 at time 1 uses a rescaling tending to 1. It follows from the disappearing microscopic error and the uniform macro proportions that the stationary-sampled arrays converge to (10), with diagonals included.

For any two different labels in the same part, all their positive-time transition measures are identical. Stochastic continuity at zero on a Hausdorff metrizable state space retaining these labels would force that common sequence of measures to converge weakly both to \(\delta_x\) and to \(\delta_y\), which is impossible. Even permitting changes to a null set of rows at each time does not help: remove the union of the exceptional sets for a single fixed rational sequence \(t_j\downarrow0\) and choose two distinct surviving labels in the same part. The canonical quotient of (10) is the ordinary three-state continuous-time reversible chain, and has exactly the required \(t\downarrow0\) pinning. This is the basic distinction between a realization of the density-array limit and a topology on a redundant atomless presentation of that limit.

## 7. Countably generated reduction for abstract pseudofinite spaces

Towsner's theorem gives standard measurable versions, but our argument also covers a pseudofinite presentation on an arbitrary probability space. For each rational \(q>0\), a jointly measurable representative of \(p_q\) is measurable with respect to the product of a countably generated sub-\(\sigma\)-algebra \(\mathcal G_q\) with itself, up to a product-null change if the product was completed. Indeed each member of the product \(\sigma\)-algebra uses at most countably many of its generating rectangles (sets with this property form a \(\sigma\)-algebra containing the rectangles). Apply this to the countably many rational level sets of the kernel and collect both sides of the selected rectangles. Join these sub-\(\sigma\)-algebras over rational \(q\), and encode a countable generating list by a map \(\psi:E\to\{0,1\}^{\mathbb N}\). Pass to its push-forward probability and the factored rational heat kernels. Scalar measurable factorization follows by representing simple Borel inverse-image functions and taking pointwise limits; integrals and a.e. identities for these kernels are unchanged under pullback.

For a real positive \(t\), approximate \(p_t\) in \(L^2(\pi\otimes\pi)\) by rational-time kernels using the pseudofinite continuity axiom. The range of pullback from the factor \(L^2\) is a closed isometric subspace, so \(p_t\) factors for all \(t>0\) and the continuity remains true. The diagonal axiom reads \(p_t(x,x)=\|p_{t/2}(x,\cdot)\|_2^2\) almost surely, so it too is preserved on using the factored row norms as diagonals. This yields the same density arrays on a standard Borel probability space to which §§2–5 apply. The reduction asserts no automatic factorization of uncountably many arbitrary nonseparable kernel families without the positive-time continuity axiom.
