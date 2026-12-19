# The \(n^{1/4}\) threshold for sparse reconstruction in planar critical Ising

Proposed proof, not externally refereed.

**Question and scope.** [Galicza–Pete, *Sparse reconstruction in spin systems II*, Question 8.8](https://arxiv.org/pdf/2406.09232#page=70), posed in its current form in the 2024 preprint and in [PTRF, online 2025](https://doi.org/10.1007/s00440-025-01395-4), asks about sample sizes between \(n^{1/8}\) and \(n^{1/4}\) for (a) magnetization, (b) transitive observables. The underlying threshold question on planar tori also appears on [Pete's earlier slides, p. 20, item 2](https://math.bme.hu/~gabor/SparseReconstrRenyi.pdf#page=20). For (a) the answer is no at \(o(n^{1/4})\), yes at \(\Theta(n^{1/4})\), and full reconstruction is possible exactly at \(\omega(n^{1/4})\). This holds for boxes with free or plus boundary and for tori, even if the impossibility comparison allows adaptive spin queries. In fact we bound the optimal average squared error at every sample size. For (b), on tori the same lower threshold holds uniformly for *every* \(L^2\) observable invariant under a transitive symmetry group of the spin measure, for deterministic reveal sets. On either geometry the same bound holds for every \(L^2\) observable, without symmetry or oddness, for independent random reveal sets of uniform or controlled revealment. A fixed deterministic subset in a nontransitive box is not subsumed by this latter statement. We do not make an arbitrary-adaptive assertion for observables other than magnetization. The threshold is for the authors' \(L^2\) clue, not their alternative information-theoretic clue.

The original Theorem 1.7 already gives full recovery from an explicit sublattice for planar boxes when its size is \(\omega(n^{1/4})\), including majority. Their Theorem 1.6(1),(3), together with the torus susceptibility estimate in §7.2, also already gives full torus magnetization recovery at this scale. Proposition 3.2 and Corollary 3.3 already give the qualitative sampling implication of large variance; the proposition also yields a quantitative with-replacement lower clue of the relevant order. The prior Corollary 1.13(2) and §7.2 obtain the lower budget \(n^{1/8}\) for odd observables, via revealing the auxiliary FK partition. Our bound instead estimates the conditional operator of the **observed spins alone**, and has no parity restriction. The arguments below use [Ding–Song–Sun](https://arxiv.org/pdf/2107.09243#page=2) and classical planar FK/Ising estimates; a targeted search did not locate the same maximal-correlation or optimal adaptive-error conclusions.

## 1. A conditional block correlation bound on finite Ising graphs

Let \(\sigma\) be a finite ferromagnetic Ising vector (arbitrary real fields allowed), \(\widetilde C_{uv}=\mathbb E_0[\sigma_u\sigma_v]\) on the same coupling graph with zero fields, and assume \(\max_u(|h_u|+\sum_v J_{uv})\le B<\infty\), absorbing inverse temperature into the parameters. Every unobserved spin conditional on any observations has variance at least \(c_B>0\): condition on all other spins first, where the single-spin means are \(\tanh(h_u+\sum_vJ_{uv}\sigma_v)\), then average the resulting probability interval. For any prior pins, the two conditional means of \(\sigma_v\) obtained by pinning a further spin \(\sigma_u\) to \(+1\) and to \(-1\) differ by at most \(2\widetilde C_{uv}\), including \(u=v\). This is Ding–Song–Sun Theorem 1.1 with the old pins in its arbitrary field \(g\) and the difference field \(h\) infinite only at \(u\). Equivalently remove earlier pinned vertices, use the theorem with their induced fields, and add the removed vertices and edges by Griffiths monotonicity on the zero-field comparison. If a target spin is already known, its increment is zero.

Write \(\mathcal F_U=\sigma(\sigma_u:u\in U)\). The maximal correlation \(\rho(\mathcal F_U,\mathcal F_W)\) is the supremum of absolute correlation over nonconstant square-integrable observables of these two blocks. For **all** deterministic \(U,W\), including overlap,
\[
\rho(\mathcal F_U,\mathcal F_W)\ \le\ 
  \min\left(1,c_B^{-1/2}\Big[\sum_{u\in U,\ w\in W}\widetilde C_{uw}^{\,2}\Big]^{1/2}\right).                 \tag{1}
\]
To see this, fix \(g\in L^2(\mathcal F_W)\); reveal \(U\) one site at a time. At newly revealed \(u\), given the earlier information \(\mathcal A\), the conditional squared increment of the martingale for \(g\) is
\[
\frac{\mathrm{Cov}(g,\sigma_u\mid\mathcal A)^2}{\mathrm{Var}(\sigma_u\mid\mathcal A)}.
\]
To estimate the numerator, start afresh conditionally on \(\mathcal A\) and reveal \(W\) in order, for the martingale of \(\sigma_u\), not \(g\). Each new \(w\) contributes at most \(\widetilde C_{uw}^2\) to the conditional sum of increment variances: use the two conditional values' difference at most \(2\widetilde C_{uw}\) times the binary variance coefficient at most \(1/4\). Repeated reveals contribute zero. By conditional Cauchy–Schwarz and the measurability of \(g\),
\[
|\mathrm{Cov}(g,\sigma_u\mid\mathcal A)|^2
\le \mathrm{Var}(g\mid\mathcal A)\,
     \mathrm{Var}(\mathbb E[\sigma_u\mid\mathcal A,\mathcal F_W]\mid\mathcal A)
\le \mathrm{Var}(g\mid\mathcal A)\sum_{w\in W}\widetilde C_{uw}^{\,2}.
\]
Take expectations, using \(\mathbb E\mathrm{Var}(g\mid\mathcal A)\le\mathrm{Var}(g)\), then sum the \(U\)-increments. This bounds \(\mathrm{Var}(\mathbb E[g\mid\mathcal F_U])/\mathrm{Var}(g)\) and proves (1).

For a reveal set \(U\) chosen independently of the spins, let \(p_v=\mathbb P(v\in U)\). Center \(f\); for deterministic \(A\) write \(g_A=\mathbb E[f\mid\mathcal F_A]\), \(q_A=\|g_A\|_2^2\), and let \(q=\mathbb E_U q_U\) and \(h=\mathbb E_U g_U\) (both averages here are over the reveal design). Then \(\mathbb E[fh]=q\). With \(W\) an independent copy of \(U\), Cauchy–Schwarz and (1) yield
\[
\|h\|_2^2\le \mathbb E_{U,W}[\rho(\mathcal F_U,\mathcal F_W)\sqrt{q_Uq_W}]
\le c_B^{-1/2}q\Big(\sum_{u,v}p_up_v\widetilde C_{uv}^2\Big)^{1/2}.
\]
Since \(q^2\le\mathrm{Var}(f)\|h\|_2^2\), division (or \(q=0\)) proves
\[
 \mathbb E_U\operatorname{clue}(f\mid U)
 \le \min\left(1,c_B^{-1/2}\Big[\sum_{u,v}p_up_v\widetilde C_{uv}^2\Big]^{1/2}\right).                    \tag{2}
\]
For a deterministic subset \(A\) on a vertex-transitive law and an invariant \(f\), randomize \(A\) by an independent uniform group translate. Clue is the same at every translate, and \(p_v=|A|/|V|\) for all \(v\). This is how (2) becomes a bound for an arbitrary deterministic torus reveal set. The argument does not assume each reveal window is geometrically regular or that its sites have independent inclusion indicators. In nontransitive boxes, (2) is instead a revealment result; one cannot make an unrestricted assertion for every \(f\) and deterministic \(A\), as a single spin is already a counterexample to that assertion.

## 2. Planar inputs and the sharp small-clue bound

Throughout \(n\) denotes the linear side length, \(N=|V|\asymp n^2\) the number of unpinned sites, \(T=\sum_{v\in V}\sigma_v\), and \(S=\mathrm{Var}(T)\). For plus boundary take the pinned layer outside \(V\); if the convention counts fixed boundary spins in the average, they merely contribute a known additive constant and are not charged to \(N\). Uniformly for the free zero-field box comparator and for the torus,
\[
  \widetilde C_{uv}\le C(1+d(u,v))^{-1/4},\qquad
  \max_v\sum_u\widetilde C_{uv}\le C n^{7/4},\qquad
  \sum_{u,v}\widetilde C_{uv}^2\le C n^{7/2}.                         \tag{3}
\]
Here \(d\) is nearest-neighbor distance. For a torus pair at distance \(r\), take two nonadjacent square neighborhoods of radius \(\lfloor r/10\rfloor\) centered at the pair, within the injectivity radius. Given the spins outside the pair of neighborhoods, the interior spin laws are independent. In each, the conditional center mean is bounded in absolute value by the mean with all-plus boundary, at most \(C r^{-1/8}\). This is the classical critical one-arm/magnetization estimate, for example [Duminil-Copin–Hongler–Nolin](https://arxiv.org/abs/0912.4253), Lemma 26 as cited in [Galicza–Pete §7.2](https://arxiv.org/pdf/2406.09232#page=65). Multiplication gives the first bound, with bounded \(r\) absorbed. The same proof in the full plane and Griffiths comparison give the free-box bound. There are \(O(r+1)\) sites at each distance \(r\) from a fixed vertex; summing exponents \(1/4\) and \(1/2\) gives the other two estimates. On a plus-boundary box these are estimates for its zero-field comparator, as required in (1), not for the uncentered positive-boundary correlations.

Equations (2)–(3) give \(\mathbb E\operatorname{clue}(f\mid U)\le C n^{7/4}\max_v p_v\) on both geometries and for every \(f\). A uniform \(m\)-subset, or an arbitrary \(m\)-subset on the torus when \(f\) is invariant under a transitive law symmetry, gives the bound \(\min(1,Cm/n^{1/4})\). This answers the transitive torus case of Question 8.8(b), including even, odd and rare observables. It also strengthens the boxed random-observation conclusion of Corollary 1.13(2) to all observables and the optimal revealment order. The result is not stated for a symmetry of a function alone that does not preserve the box law.

We also use \(S\asymp n^{15/4}\) on all three laws. Upper bounds follow by (3) and Ding–Song–Sun Corollary 1.3, which bounds the covariance in arbitrary fields by its zero-field comparator. A local lower bound useful also below follows from [Camia–Garban–Newman, *Planar Ising magnetization field II*, Lemma 3.1 and its proof](https://arxiv.org/pdf/1307.3926#page=12): a square of side \(r\), tested under the critical FK measure with any induced exterior partition, has probability at least \(c>0\) of containing a cluster wholly inside the square, avoiding its boundary, with at least \(c r^{15/8}\) sites, for all \(r\) above a fixed bound. This is a finite-lattice estimate, as seen directly in the bounds in their (3.3)–(3.4) in units \(r=\epsilon/a\). It is uniform in the exterior partition, including the possibly nonplanar partition from a torus: the first dual fence probability is bounded below using domination by fully wired boundary and uniform planar RSW; after exposing its outermost dual circuit from outside, the circuit disconnects the interior from that partition. The subsequent open circuits and two moments in the cited proof are inside it. In particular the entire cluster is inside the square in the original graph, not just in a cut-open representation. Given all FK edges, the signs of the clusters avoiding externally pinned sites are independent fair signs (Edwards–Sokal); a cluster nailed to the plus boundary has deterministic sign and contributes no conditional variance. A single square of side a fixed fraction of \(n\) inside the original domain then gives the claimed lower bound on \(S\).

## 3. Optimal magnetization error, even with adaptive queries

Let \(E^\star(m)\) be the infimum of \(\mathbb E[(T-\widehat T)^2]/S\) over protocols that reveal at most \(m\) spins and estimate \(T\), with arbitrary independent random seed and predictable choice of each next index based on that seed and already read spins. Let
\[
 A_m=\frac{N^2(N-m)}{m(N-1)}\quad (1\le m\le N).
\]
There are absolute \(c,C>0\) such that, uniformly in \(m,n\) for the stated laws,
\[
 c\,\frac{A_m}{S+A_m}\le E^\star(m)\le \frac{A_m}{S+A_m},\qquad
 \sup_{\text{protocol}}\operatorname{clue}(T)\le\min(1,Cm/n^{1/4}).          \tag{4}
\]
The conventions are \(E^\star(0)=1\) and \(E^\star(N)=0\). Infimizing squared error is equivalent to taking one minus the supremum of clue, with the transcript sigma-field used as the observed information.

Indeed, for the last bound, after any history a query at \(v\) changes the two possible conditional means of \(T\) by at most \(2\sum_u\widetilde C_{uv}\). Thus its conditional contribution to explained variance is \(\le C n^{7/2}\), and divide by \(S\). The independent seed has zero initial explained variance; once a history is fixed, the next chosen index conveys no additional information. Stopping early can be padded with null observations. For the upper error bound, choose an independent uniform \(m\)-subset \(U\) without replacement. The unbiased-in-design estimator \(T'=(N/m)\sum_{u\in U}\sigma_u\) has \(\mathbb E[T'\mid\sigma]=T\) and conditional variance \(A_m(1-(T/N)^2)\le A_m\), by the finite-population variance formula. Therefore the affine shrinkage \(\mathbb E T+(S/(S+A_m))(T'-\mathbb E T)\) has normalized MSE at most \(A_m/(S+A_m)\). Averaging over \(U\) also gives existence of a deterministic \(m\)-subset with at least this good an optimal error. In particular clue bounded away from zero at \(m\asymp n^{1/4}\) already follows from the same elementary sampling mechanism behind the original Proposition 3.2.

For the matching lower error when \(m\le c_0N\), choose \(K^2\) squares of side \(r=\lfloor n/(4K)\rfloor\), separated by at least one lattice layer in a nonwrapping box inside the domain. For each of the three geometries this is possible, with the squares avoiding any deterministic exterior layer. Augment the protocol's information from the beginning with all spins outside these squares, sigma-field \(\mathcal H\). Given \(\mathcal H\), the interior spin laws are independent mixed-boundary Ising laws on their own squares. Before the queries,
\[
\mathbb E\,\mathrm{Var}(T\mid\mathcal H)\ge
\mathbb E\,\mathrm{Var}(T\mid\mathcal H,\mathrm{FK})\ge c K^2 r^{15/4}.       \tag{5}
\]
The last inequality follows by counting, in each square, independently signed clusters avoiding the square boundary as in §2; clusters counted in distinct squares are different. The FK information in (5) is only a comparison for the *initial* variance, not information used subsequently. Given \(\mathcal H\), the independent seed and any spin-query history, a new query outside the squares is already known, and a query inside one changes the conditional expectation of that square's total only. The conditional covariance calculation in §1 on that square and (3) bound the reduction of average variance per query by \(C r^{7/2}\). Consequently the residual average variance for the unaugmented transcript is at least \(cK^2r^{15/4}-Cmr^{7/2}\).

Choose \(K=\lceil D\max\{1,(m/n^{1/4})^{4/7}\}\rceil\) with \(D\) a sufficiently large absolute constant. If \(c_0>0\) is sufficiently small, then \(m\le c_0 N\) ensures \(r\ge r_0\) as required in §2, for all large \(n\), and \(r\asymp n/K\). The ratio \(m/(K^2r^{1/4})\) is at most \(C/D^{7/4}\), so (5) minus the loss is at least a constant times \(n^{15/4}K^{-7/4}\). After normalizing, this is \(c'\min(1,n^{1/4}/m)\), comparable to \(A_m/(S+A_m)\) on that range.

For \(m\ge c_0N\), given the full adaptive transcript, the remaining spin law is again ferromagnetic with pins. Conditioning on the full seed makes every realized query rule deterministic, so in any given transcript fiber no restrictions beyond the actual pins are imposed on unobserved spins. By FKG all their pairwise covariances are nonnegative, and by finite energy each has variance at least \(c_B\). Thus the average residual variance is at least \(c_B(N-m)\). Since \(A_m\le C(c_0)(N-m)\) in this range, the lower bound in (4) follows. The finitely many small \(n\) can be absorbed in constants by the same finite-energy argument. Equations (2) and (4) distinguish the lower threshold for *nonzero* clue at \(n^{1/4}\) from full reconstruction strictly above that scale.
