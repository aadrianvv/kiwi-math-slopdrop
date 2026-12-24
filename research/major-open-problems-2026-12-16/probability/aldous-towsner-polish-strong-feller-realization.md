# A Polish heat-row realization of the Aldous–Towsner limits

**Campaign relationship.** An independent heat-row and variance proof of the Polish weak-kernel theorem. The [earlier campaign manuscript](aldous-towsner-polish-feller-realization.md) already proves the same result and additionally constructs a jointly continuous density; this note is an alternative proof, not another discovery.

**Theorem.** Every Towsner pseudofinite reversible Markov chain has a realization on a Polish probability space \((E_{\mathrm{reg}},\mu)\) with exactly the same sampled density array, including its diagonal. Its Markov kernels \(P_t\), \(t\ge0\), satisfy pointwise Chapman–Kolmogorov for every start. The map \((t,x)\mapsto P_t(x,\cdot)\) is jointly continuous for total variation when \(t>0\), and jointly weakly continuous for \(t\ge0\), with \(P_0(x,\cdot)=\delta_x\). In particular \(P_t\) takes bounded Borel functions to bounded continuous functions for \(t>0\), and \(P_s f\to f\) uniformly on every compact set as \(s\downarrow0\) for \(f\in C_b(E_{\mathrm{reg}})\). The topology comes from positive-time heat rows. This is the Feller property on a general Polish space in the jointly weak-kernel sense; it does not assert local compactness, an invariant \(C_0\) semigroup, sup-norm continuity on all \(C_b\), or càdlàg paths.

This gives the topological version asked for in [Aldous's 2018 slides, p. 5](https://www.stat.berkeley.edu/~aldous/Research/OP/talk_towsner_2018.pdf#page=5), in the natural sense of a version of the limit density array; his [problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/compact.html) distinguishes this from the measurable realization. [Towsner, EJP 20 (2015), Definition 2.6, Lemma 2.7 and Theorem 3.4](https://arxiv.org/pdf/1404.3815#page=4) provides the measurable limit and the kernel axioms used here. His §7, in particular Lemma 7.3 and Theorem 7.5, already gives the eigenvector-type quotient and a measurable uniqueness theorem, but no pointwise small-time continuity on a compatible Polish space. The new step is the full-measure \(G_\delta\) of good starting states and the uniform recovery of its heat rows as time tends to zero. Retaining arbitrary original Lebesgue labels without identifying indistinguishable states is not possible; §4 gives the topological obstruction using a normalized form of [Towsner's earlier artificial blob example, §7, PDF p. 21](https://arxiv.org/pdf/1404.3815#page=21).

## 1. The Polish support of the heat rows

Use a standard Borel probability realization \((S,\pi)\), as in Aldous's version. More generally, push forward by Towsner's countable eigenvector-type coordinates to the ambient standard Borel space \(\mathbb R^{\mathbb N}\); the spectral expansions there give the same densities almost everywhere, and diagonal Chapman–Kolmogorov determines the sampled diagonal. No Borel-image claim about the subset of realized types is needed. Write \(p_t\) for the symmetrized transition densities and \(T_t\) for their Markov operators on \(L^1(\pi)\). These are positive contractions preserving integrals, and are adjoint under the \(L^1,L^\infty\) pairing to the same kernel acting on functions, by reversibility. They are strongly continuous on \(L^1\) at every positive time: for a bounded input, the \(L^2(\pi^2)\) continuity of \(p_t\) bounds the \(L^1\) output difference by its \(L^2\) output difference, which tends to zero by the Hilbert–Schmidt estimate. Approximate a general \(L^1\) input by bounded ones using contractivity. No continuity at zero on the original labels is assumed.

For every positive rational \(q\), take the row \(r_q(s)=p_q(s,\cdot)\) as an \(L^1(\pi)\)-valued measurable function; measurability follows, for instance, by approximating the jointly measurable kernel in \(L^1(\pi^2)\) by finite rectangle sums and taking an almost surely row-convergent subsequence. On a common conull set for all rational pairs, row vectors are nonnegative of integral one and \(r_{a+b}(s)=T_b r_a(s)\). Let \(F(s)=(r_q(s))_{q\in\mathbb Q_{>0}}\), let \(\mu=F_*\pi\), and let \(E=\operatorname{supp}\mu\) in the countable Polish product \(\prod_{q>0\,\mathrm{rat}}L^1(\pi)\). Choose \(F\) to take values in \(E\) everywhere by a null modification. The coordinate vectors \(r_q(x)\) for \(x\in E\) satisfy the same row identities and stochasticity, because these are closed conditions. For real \(t>0\) set
\[
 r_t(x)=T_{t-q}r_q(x),\qquad 0<q<t,\quad q\text{ rational}.
\]
This is independent of \(q\) and agrees with the rational coordinates by the semigroup identity. It has \(r_{t+s}(x)=T_s r_t(x)\) for all \(s,t>0\). It is jointly \(L^1\)-continuous in \((t,x)\) at positive times: near \(t>0\) fix one rational \(q<t\), use the contractive bound on a change in \(x\) and strong positive-time continuity on the fixed input \(r_q(x)\). For each fixed \(t\), the original Chapman–Kolmogorov identity gives \(r_t(F(s))=p_t(s,\cdot)\) for \(\pi\)-almost every \(s\).

There is an explicit complete metric on \(E\) of the form suggested by Aldous:
\[
 d(x,y)=\int_0^\infty e^{-t}\,\|r_t(x)-r_t(y)\|_{L^1(\pi)}\,dt .
\]
The integrand before the exponential is nonincreasing in \(t\) by contractivity and is at most \(2\). Thus \((1-e^{-q})\|r_q(x)-r_q(y)\|_1\le d(x,y)\) for each rational \(q>0\). Conversely, product convergence of the coordinates implies \(d\)-convergence by dominated convergence at positive real times. A \(d\)-Cauchy sequence is Cauchy in each coordinate and hence converges to a point of the closed support \(E\); the converse implication just proved then gives convergence in \(d\).

## 2. Exact kernels and sampled density arrays

For \(x\in E\), \(t>0\), and Borel \(B\subseteq E\), put
\[
 P_t(x,B)=\int_S {\bf1}_{B}(F(y))\,r_t(x)(y)\,\pi(dy).
\]
Every such measure has mass one and is absolutely continuous with respect to \(\mu\), even at a point \(x\) of zero stationary mass. Joint continuity in total variation follows from that of the rows. For bounded Borel \(f\) on \(E\), \(P_t f\circ F=T_t(f\circ F)\) almost everywhere. Consequently, by duality and the row identity,
\[
 P_sP_t f(x)=\int r_s(x)\,T_t(f\circ F)\,d\pi
 =\int T_t r_s(x)\,(f\circ F)\,d\pi=P_{s+t}f(x)
\]
for every start. Stationarity and reversibility follow by pushing forward the original reversible stationary two-time measure under \(F\times F\).

In fact no row information is lost by the pushforward. For every bounded \(g\) on \(S\), \(T_tg\) is a function of \(F\) modulo null sets: its value almost everywhere is the pairing of \(g\) with \(r_t(F(s))\). Contractivity and closedness of the pullback of \(L^1(\mu)\) extend this assertion to \(L^1\) inputs. Since \(r_t(x)=T_{t-q}r_q(x)\), each row is in this pullback subspace. Denote its isometric counterpart in \(L^1(\mu)\) by \(\rho_t(x)\), the actual density of \(P_t(x,\cdot)\). Thus \(p_t(s,y)=\rho_t(F(s))(F(y))\) for almost every pair for each fixed \(t>0\), with any measurable choice of density representatives. The metric from §1 is equivalently given by the \(L^1(\mu)\) row differences.

For completeness, choose a jointly Borel density \(h(t,x,y)\) by using the pointwise limit, when finite and existent, of the conditional expectations of \(\rho_t(x)\) on increasing finite Borel partitions generating the Borel sets of \(E\); put zero otherwise. The approximants are jointly Borel since \(\rho_t(x)\) is jointly continuous into \(L^1(\mu)\). The martingale convergence theorem gives the density for each \((t,x)\). On the diagonal give it the value \(\|\rho_{t/2}(x)\|_{2}^{2}\) when finite, zero otherwise; this prescription is Borel. It does not change any \(P_t(x,\cdot)\). At a nonatomic singleton the edit is null; if \(\mu\{x\}>0\), reversibility gives \(P_{t/2}(z,\{x\})=\mu\{x\}\rho_{t/2}(x)(z)\) for almost every \(z\), and pointwise kernel composition therefore gives \(P_t(x,\{x\})/\mu\{x\}=\|\rho_{t/2}(x)\|_2^2\). Original diagonal Chapman–Kolmogorov and symmetry give \(p_t(s,s)=\|p_{t/2}(s,\cdot)\|_2^2\) for almost every \(s\). Hence for a stationary iid sequence of samples the original and new arrays agree under the coupling by \(F\) at any finitely many specified times and indices, including repeated indices, and at all specified rational times simultaneously. This is equality in the density-array sense of the limit theorem. All the a.e. pseudofinite density identities are retained; the kernel identities on Borel sets are pointwise.

## 3. The good \(G_\delta\) and continuity at time zero

Let \(\mathcal A_k\) be increasing finite Borel partitions generating the Borel sets of \(E\), and write \(\Pi_k\) for their conditional expectations on \(L^1(\mu)\). Take as tests the indicators \(f\) of cells in their union. For a test \(f\), positive rational \(t\), and \(0<s<t\), define
\[
 v_s^{t,f}(x)=P_s\bigl((P_{t-s}f)^2\bigr)(x)-(P_tf(x))^2 .
\]
It is nonnegative and continuous in \(x\), by kernel composition and total-variation continuity. It is increasing in \(s\): for \(s_1<s_2<t\), conditional Jensen applied to \(P_{s_2-s_1}P_{t-s_2}f\) gives the comparison. The limit at zero is the infimum over rational \(s\in(0,t)\), so its zero set is \(G_\delta\). It has full \(\mu\)-measure since stationarity and positive-time continuity give
\[
 \int v_s^{t,f}\,d\mu=\|P_{t-s}f\|_{L^2(\mu)}^2-\|P_tf\|_{L^2(\mu)}^2\ \longrightarrow\ 0.
\]
Let \(E_{\rm reg}\) be the intersection of these countably many zero sets. It is a full-measure \(G_\delta\) in a Polish space, hence Polish with the induced topology and a compatible complete metric. Because \(P_s(x,\cdot)\ll\mu\) for every \(s>0,x\in E\), it sends mass one into \(E_{\rm reg}\) from every start, so restriction to \(E_{\rm reg}\) preserves pointwise composition.

Fix \(x\in E_{\rm reg}\), a positive rational \(t\), and \(Y\) of law \(P_s(x,\cdot)\), with \(0<s<t/2\). For each fixed \(k\) the variance formula and Jensen yield
\[
 \mathbb E\|\Pi_k\rho_{t-s}(Y)-\Pi_k\rho_t(x)\|_1
 \le \sum_{A\in\mathcal A_k}\sqrt{v_s^{t,{\bf1}_A}(x)}\ \longrightarrow\ 0 .
\]
To remove the partitions uniformly over this small-time range, kernel composition in \(L^1(\mu)\) gives the Bochner integral
\[
 \rho_{t-s}(Y)=\int_E \rho_{t/2}(z)\,P_{t/2-s}(Y,dz).
\]
The integral exists by the continuous, norm-one row map, and agreement follows by testing on Borel sets. Contraction of conditional expectation, the triangle inequality, and composition yield
\[
 \mathbb E\|\rho_{t-s}(Y)-\Pi_k\rho_{t-s}(Y)\|_1
 \ \le\ \int_E \|\rho_{t/2}(z)-\Pi_k\rho_{t/2}(z)\|_1\,P_{t/2}(x,dz).
\]
The right hand side tends to zero as \(k\to\infty\) by \(L^1\) martingale approximation and the pointwise bound \(2\). Also \(\Pi_k\rho_t(x)\to\rho_t(x)\). These three estimates give \(\mathbb E\|\rho_{t-s}(Y)-\rho_t(x)\|_1\to0\). Applying the contractive density operator at time \(s\) changes the two rows to \(\rho_t(Y)\) and \(\rho_{t+s}(x)\); the latter tends to \(\rho_t(x)\) by positive-time continuity. Thus \(\mathbb E\|\rho_{t}(Y)-\rho_t(x)\|_1\to0\) for every rational \(t>0\), proving \(Y\to x\) in probability in the product topology.

In fact the estimates are uniform for \(x\) in any compact \(K\subseteq E_{\rm reg}\). For the finite tests this follows by Dini applied to a decreasing sequence of rational \(s\downarrow0\) and then monotonicity. For the integral tail it follows by boundedness of the integrand and total-variation compactness of \(\{P_{t/2}(x,\cdot):x\in K\}\): use a finite TV net and dominated convergence at its centers. Approximation by \(\Pi_k\) is uniform on the compact row image \(\rho_t(K)\) by a finite norm net and contraction. Finally joint positive-time row continuity gives uniform convergence of the shift \(\rho_{t+s}(x)\to\rho_t(x)\) on \(K\). Finite product coordinates and a bounded product metric now give compact-uniform stochastic continuity. In particular for \(s_j\downarrow0\) and \(x_j\to x\) in \(E_{\rm reg}\), use the compact set \(\{x_j:j\ge1\}\cup\{x\}\) to get \(P_{s_j}(x_j,\cdot)\Rightarrow\delta_x\). The convergence is on the induced Polish topology, since both \(Y\) and its limit belong to that subspace and its neighborhoods are inherited. The same compactness argument yields uniform convergence of \(P_s f\) to \(f\) on \(K\) for each \(f\in C_b\). At positive times even bounded Borel functions have jointly continuous expectations. Putting \(P_0=I\) completes the theorem. Kolmogorov extension gives a Markov realization; the asserted topological continuity does not require a separate path-regularity claim.

The choice of tests does not affect the set of regular points: if \(P_s(x,\cdot)\Rightarrow\delta_x\) in \(E\), the positive-time joint continuity and boundedness of \(P_{t-s}f\) force every displayed variance to tend to zero. Conversely the proof showed that the vanishing variances imply the same weak limit. Also distinct points of \(E\) have distinct families of \(P_q\)-rows because the coordinate row densities survive isometrically under pushforward. This is a row-separating version, not an assertion that the original labeled realization is one-to-one.

## 4. Why relabeling alone cannot preserve arbitrary stationary copies

Split Lebesgue \([0,1]\) into three equal blocks. For \(t>0\), give \(x,y\) the density
\[
 p_t(x,y)=1+2^{-t}\bigl(3{\bf1}_{\{x,y\ \mathrm{in\ the\ same\ block}\}}-1\bigr).
\]
This is a Towsner kernel: it is the three-state uniform complete-graph chain with two nonconstant eigenvalues \(2^{-t}\), blown up to Lebesgue blocks, and its diagonal integral at time \(1\) is \(2\). It comes from uniformly stationary finite chains: take the independent product of the three-state chain and \(N\) labels refreshed uniformly at rate \(N\). The extra trace is \((1+2\cdot2^{-t})(N-1)e^{-Nt}\), tending to zero at each positive time. The normalization time tends to one by strict monotonicity and the limiting three-state trace. The label transition density differs from one by at most \(Ne^{-Nt}\), even on the diagonal, so the sampled arrays converge to the displayed block version.

Any two original starts in the same block have identical \(P_t\) measures at positive times, including along rational \(t\downarrow0\). Under any compatible metrizable topology, stochastic continuity at both points would force the same measures to have two different Dirac weak limits. This remains impossible if one changes versions on a null set separately at each rational time, by intersecting the resulting countably many conull sets. The quotient to genuine heat-row states is therefore necessary when the starting representation has artificial twins, and it is consistent with the very notion of equality of limit arrays.