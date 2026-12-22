# Kahane's compact-target covering criterion in higher dimensions

**Scope and priority.** [Kahane, 1990](https://bibliotekanauki.pl/articles/726416.pdf#page=19) characterizes compact targets on the circle; his Proposition 6 gives the positive-capacity/noncoverage implication for compact targets in higher-dimensional Poisson homothetic coverings, and Proposition 8 gives an exact **whole-space** criterion under the geometric restriction (123), explicitly excluding balls and cubes. [Anttila–Myllyoja, 2026, Theorems 1.1 and 2.1](https://arxiv.org/html/2601.11470v1) give the circle formulation and a stronger general-centre-measure result in dimension one. [Zhou, 2026, Theorems 2.1 and 5.5](https://arxiv.org/html/2609.02156v1) proves the ball criterion for the **whole torus**, introducing the packet decomposition and shared-innovation extinction method used here. [Ernst–Wang, September 2026](https://ssrn.com/abstract=7419638) gives the whole-torus homothetic general-convex criterion and a marked Poisson ambient criterion. None of those ambient results is claimed as new. The advance here is the **quantitative upper bound in terms of the actual capacity of each arbitrary deterministic compact target**. The mechanism replaces Zhou's single population potential with cellwise conductances, retaining the target geometry at every refinement.

## 1. Exact statements

Take Haar volume \(m\) on \(\mathbb T^d\), \(d\ge2\). Let \(\mathcal K\) be a Borel family of convex bodies \(C\subset\mathbb R^d\) with \(r(C)=\operatorname{diam}C\in(0,1/8)\) and \(B(0,\alpha r(C))\subset C\) for a fixed \(\alpha>0\). Write \(v(C)=|C|\), so \(v(C)\asymp_{d,\alpha}r(C)^d\). Give the independent Poisson germs and marks intensity \(m(dx)\nu(dC)\), where \(\nu\) is finite on \(\{r\ge\varepsilon\}\) for each \(\varepsilon>0\); a mark covers \(x+\operatorname{int}C\), modulo the torus. This includes continuous size laws and orientation/shape laws varying with size. Let \(R\) be the random compact set left uncovered. For each nonempty compact deterministic \(F\subset\mathbb T^d\) put
\[
 H(z)=\int_{\mathcal K}m(C\cap(C+z))\,\nu(dC),\qquad
 \operatorname{Cap}_H(F)=\left[\inf_{\mu\in\mathcal P(F)}
          \iint e^{H(x-y)}\,d\mu(x)d\mu(y)\right]^{-1}.
\]
The intersections in this formula are on the torus and \(1/\infty=0\). Then
\[
 \operatorname{Cap}_H(F)\ \le\ \Pr(R\cap F\ne\varnothing)\
          \le\ C_{d,\alpha}\operatorname{Cap}_H(F). \tag{1}
\]
In particular \(F\) is covered almost surely iff its capacity is zero, and this is also the criterion for coverage of \(F\) by arbitrarily small marked grains. For deterministic decreasing homothets \(C_n=\tau_n C_*\) with \(\tau_n\downarrow0\), \(0\in\operatorname{int}C_*\), and one independent Haar centre per \(n\), the same iff holds for **limsup** coverage, using \(H(z)=\sum_n m(C_n\cap(C_n+z))\). This last assertion is not made for arbitrary deterministic nonnested shapes.

## 2. Packets and eroded cells

Arrange the marks in decreasing diameter order using their volume-weighted measure \(v(C)\nu(dC)\). Precisely, let \(V=\int v(C)\nu(dC)\in[0,\infty]\), let \(r(s)\) for \(0<s<V\) be the decreasing quantile of its diameter marginal, and disintegrate \(v(C)\nu(dC)\) conditional on diameter. Local finiteness away from diameter zero guarantees finite mass above each fixed positive diameter; disintegration is on a standard Borel mark space, using countably many finite diameter bands if necessary. Equivalently, on the volume coordinate \(s\) use intensity \(ds\,m(dx)\kappa_{r(s)}(dC)/v(C)\), where \(\kappa\) is the diameter-conditional law. Projection to \((x,C)\) recovers the original process. This splits a size atom if needed without dependence between disjoint \(s\)-intervals. Each bounded volume interval with diameters bounded below has a finite-intensity Poisson cloud.

Put \(t=|z|_{\mathbb T^d}\), \(G(t)=\int_0^V(1-t/r(s))_+ds\). For each \(C\), when its overlap is nonzero only one lattice lift of the displacement is possible, since \(C-C\) lies in the ball of radius \(r(C)<1/8\). Slicing in the direction of that displacement gives
\[
 m(C\cap(C+z))\le v(C)(1-t/r(C))_+,
\]
because each slice interval has length at most \(r(C)\). Thus \(H(z)\le G(t)\). Define \(S(a)=\int_0^a ds/r(s)\) and \(\sigma(a)=\min(r(a),1/S(a))\), ignoring the inessential endpoint choices of monotone functions. For \(\ell_k=2^{-k}\), \(k\ge0\), group the volume parameters with \(\ell_k\le\sigma(a)<2\ell_k\) into packet \(I_k\). These are consecutive intervals in increasing \(a\), possibly empty. Each has finite length, all its marks have \(r\ge\ell_k\), and \(\ell_k S(a)\le1\) through its right endpoint by a one-sided limit. Set \(W_k=e^{\sup I_k}-e^{\inf I_k}\), with \(W_k=0\) if empty.

Zhou's packet estimate in this volume parametrization is
\[
 e^{G(t)}\le 1+e\sum_k W_ke^{-t/(2\ell_k)}. \tag{2}
\]
Indeed let \(a_t\) be the volume mass of \(\{s:r(s)>t\}\). Then \(G(t)=a_t-t S(a_t)\), and \(t/\sigma(a)\le1+t S(a_t)\) for \(a<a_t\). Hence \(1+e\int_0^V e^{a-t/\sigma(a)}da\ge 1+e^{-tS(a_t)}(e^{a_t}-1)\ge e^{G(t)}\); group the integral by packets. At \(t=0\) the inequality follows by the nonnegative limit.

At packet \(k\) use closed dyadic cells \(Q\) of side \(h_k=\eta\ell_k\), with a fixed sufficiently small dyadic \(\eta>0\). Keep only labels of cells that meet \(F\). A cell lies in a ball of radius \(\rho_k=\sqrt d\, h_k/2\) about its centre; take \(\rho_k\le\alpha\ell_k/2\). By the inball and convexity,
\[
 (1-\rho_k/(\alpha r))C \ \subseteq\ C\ominus B(0,\rho_k),\qquad r\ge\ell_k.
\]
Thus the volume of the eroded grain is at least \(2^{-d}v(C)\), and it loses at most \(C_{d,\alpha}(\rho_k/r)v(C)\). Centers in the translate of the reflected (interior) eroded grain about the cell centre give complete coverage of the cell; equality on the erosion boundary has zero intensity. If \(a\) volume mass has been revealed through the current packet before the next block, a still-live cell therefore has probability at most
\[
 C e^{-a}, \tag{3}
\]
since the possible erosion loss over all marks revealed is at most \(C\rho_k S(a)\le C\). Split each \(I_k\) into consecutive Poisson blocks of lengths \(b\in(0,1]\). A new block kills an entire cell, regardless of its nonempty current residual subset, with probability at least \(1-e^{-2^{-d}b}\ge c_d b\). At the end of each packet refine cells into their \(2^d\) labelled children before the next packet.

## 3. Cellwise conductances and energy

Fix a finite terminal packet. Apply Zhou's backwards one-particle recursion and quadratic potential \(\varphi(s)=s+s^2/2\) (his Lemmas 5.1–5.3 and Proposition 5.4) to the population of cells carrying their nonempty compact residual subsets of \(F\), with an empty state \(\dagger\). The hypotheses apply verbatim: deletion is monotone in the residual and antitone in insertion of marked germs, finite marked Poisson configurations are positively associated, and refinement is deterministic. Finite-cloud transitions are Borel as in Zhou's Appendix A: the condition that a point is not in the interior of a marked convex translate is a closed constraint in the point and the Hausdorff mark, by the support-function characterization (using local torus lifts); intersections with compact test subsets then give the hyperspace hit measurability. Boundaries shared by cells can have more than one live label, but cells are nested along the labelled dyadic tree and each child has exactly one parent label. Positivity or emptiness of the population is exactly positivity or emptiness of the residual on \(F\).

For a cell at a time of this finite recursion write \(c(Q)=\mathbb E[\varphi(u(\mathrm{state}(Q)))]\), with zero for \(\dagger\), where \(u\in[0,1]\) is Zhou's backward survival function for the chosen terminal time. Proposition 5.4 bounds the actual survival probability by the sum of the initial \(c(Q)\). At a deletion step with prior volume \(a\) and new block length \(b\), denote the same-cell potentials before and after the step by \(c_-\) and \(c_+\). By Lemma 5.3, Cauchy–Schwarz on the event that the cell is live, \(u\le \varphi(u)\le 3u/2\), and (3),
\[
 c_+-c_-\ge c_0 b\,\mathbb E u^2
       \ge c_1 b e^a c_-^2,\qquad c_-\le C e^{-a}. \tag{4}
\]
It follows, when \(c_->0\), that
\[
 \frac1{c_-}-\frac1{c_+}
 \ge \frac{c_1 b e^a}{1+c_1 b e^a c_-}\ge c_2 b e^a.
\]
A zero potential has infinite reciprocal and needs no estimate. At refinement \(c(Q)\le\sum_{\text{children }Q'}c(Q')\) by Zhou's quadratic union inequality Lemma 5.2. These are exactly series-resistance and parallel-conductance inequalities. A whole packet supplies at least \(c_3 W_k\) resistance on each cell, because \(\sum_{\mathrm{blocks}}b e^a\ge W_k/(e-1)\) by \(b\le1\) and telescoping.

For clarity, let \(D_K\) be the infimum of
\[
 \sum_{0\le k\le K}W_k\sum_{Q\text{ at level }k}\theta_{k,Q}^2 \tag{5}
\]
over deterministic unit flows through the tree of labels meeting \(F\), with mass conserved under refinement. Terminal leaves may absorb any mass. The elementary minimum of \(\sum_i R_i s_i^2\) under \(s_i\ge0,\ \sum_i s_i=s\), is \(s^2/(\sum_i R_i^{-1})\) with the usual zero/infinite conventions. Starting with zero resistance at terminal leaves and applying this identity recursively proves, from (4) and refinement, that the sum of the initial potentials is at most \(1/(c_3D_K)\). The resulting survival bound is vacuous if \(D_K=0\).

If \(P=\Pr(R\cap F\ne\varnothing)>0\), then \(P\le1/(c_3D_K)\) for every \(K\). Finite minimizing flows (or approximating minimizers) have a diagonal subsequential limit of all finite-level masses, giving a consistent probability law on nested labelled paths and bounding the infinite sum (5) by \(1/(c_3P)\). Each path determines a unique point in \(F\), since the intersections of the nested closed cells with \(F\) are nonempty compact and have diameters going to zero. Push the path measure forward to \(\mu\in\mathcal P(F)\); retain the path labels when integrating pairs, so no assignment on cell seams is required.

For each \(k\), for points in two labelled cells \(Q,Q'\) the kernel \(e^{-|x-y|/(2\ell_k)}\) is at most a fixed multiple of \(e^{-|c_Q-c_{Q'}|/(2\ell_k)}\), where \(c_Q\) are grid centres. The latter matrix has row sums uniformly bounded in \(k\), by counting grid points in successive shells of thickness \(\ell_k\) (since \(h_k=\eta\ell_k\)); the same is true on the torus. Hence \(2ab\le a^2+b^2\) gives
\[
 \iint e^{-|x-y|/(2\ell_k)}\,d\mu(x)d\mu(y)
 \le C_{d,\eta}\sum_Q\theta_{k,Q}^2.
\]
With (2) and (5) we have \(\iint e^{H(x-y)}d\mu(x)d\mu(y)\le1+C/(c_3 P)\). As \(P\le1\), this proves the upper inequality in (1). Notice that aggregating all cells before using Cauchy–Schwarz would lose the off-grid target's energy profile.

## 4. Lower bound, tails, and one centre per homothet

For any \(\mu\in\mathcal P(F)\), after finitely much volume mass \(a\) has been revealed, normalize the remaining \(\mu\)-mass by \(e^a\). It has expectation one and second moment \(\iint e^{H_a(x-y)}d\mu(x)d\mu(y)\), where \(H_a\le H\) is the overlap accumulated by those marks: this is the two-point Poisson void probability for the union of their two covering-center sets. The second-moment inequality, followed by the decreasing compact residual event as the revealed mass exhausts the process, gives \(P\ge(\iint e^H d\mu d\mu)^{-1}\). Optimizing proves the lower bound. Removing all grains of diameter above a fixed positive threshold changes \(H\) by a bounded amount, and hence does not change capacity zero. Compactness and the tail zero-one law give the arbitrarily-small-grain assertion.

For one centre per nested homothet, disregard any finite large-grain prefix and put \(v_n=|C_n|\). If \(\sum v_n^{4/3}=\infty\), there exist infinitely many \(n\) with \(v_n\ge n^{-\beta}\) for a fixed \(3/4<\beta<1\). On these \(n\), a net of mesh a small multiple of \(r_n\) and \(O(v_n^{-1})\) points is hit by the first \(n\) centres (even after any finite initial deletion), within the uniformly inscribed balls, with failure probability at most \(C v_n^{-1}\exp(-c n v_n)\). The summable estimate proves ambient limsup coverage. Also every \(\mu\) has \(\mu\times\mu\{|x-y|\le c r_n\}\ge c'v_n\), by a partition into \(O(v_n^{-1})\) cells of that diameter and Cauchy–Schwarz. On these pairs the first \(n\) overlaps are at least \(c'' n v_n\), by the inball erosion estimate, so every energy is infinite. Thus both sides of the criterion hold in this case.

If \(\sum v_n^{4/3}<\infty\), also \(\sum v_n^2<\infty\). In the one-centre model, the finite normalized residual-mass second moment has kernel \(\prod_n(1-2v_n+u_n(x-y))/(1-v_n)^2\) over the revealed indices, with \(u_n=m(C_n\cap(C_n+x-y))\). Its logarithm is at most \(\sum_n u_n + C\sum_n v_n^2\) since \(0\le u_n\le v_n\) and all \(v_n\) are small. Hence positive capacity gives positive probability of failure to cover by the union, and the limsup coverage event for \(F\) has probability zero by its tail character.

Finally assume capacity zero. Follow Zhou's §7 rank coupling: reserve the indices \(\lceil j^{3/2}\rceil\), of finite total volume since \(v_n=O(n^{-3/4})\). At every other index independently take \(\operatorname{Pois}(1)\) centres and place these in increasing-index order on a single iid Haar-centre sequence. By the Poisson concentration bound, the total retained count through \(n\) is at most \(n\) eventually almost surely, since the reserve subtracts order \(n^{2/3}\) from its mean. Thus a centre associated to retained type \(n\) has rank at most \(n\) eventually; its grain in the one-centre model is a larger homothet about that same centre. The retained Poisson model still has capacity zero, since deletion of the reserve changes \(H\) by a bounded amount. The Poisson implication proved above covers \(F\) by arbitrarily small retained types, and the rank comparison transfers this to limsup coverage in the one-centre model. This completes the criterion without using shape inclusion for any nonnested family.
