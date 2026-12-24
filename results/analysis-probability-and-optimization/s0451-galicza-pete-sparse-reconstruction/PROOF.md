# Critical Ising magnetization escapes the independent-spin scale in every dimension

Proposed proof, not externally refereed.

**Question.** [Galicza–Pete, Question 8.7](https://arxiv.org/pdf/2406.09232#page=70) asks for analogues of their planar-box reconstruction theorem in \(d\ge3\) boxes and \(d\ge2\) tori, in particular whether the absolute average magnetization is much larger than \(n^{-d/2}\) with high probability. Let \(T_n\) be the total magnetization of critical nearest-neighbor Ising in a cube of side \(n\) (free or fixed plus boundary), or on the \(d\)-torus of side \(n\), \(d\ge2\). Then, more strongly, for every fixed \(A<\infty\),
\[
 \sup_{a\in\mathbb R}\mathbb P\{|T_n-a|\le A n^{d/2}\}\longrightarrow0.       \tag{1}
\]
On free boxes and tori, both magnetization and ordinary majority have full sparse reconstruction. The query set can be constructed deterministically, with one site per cell of a grid whose mesh goes to infinity. The sites within the cells are chosen by a finite prescription using spin correlations; we do **not** assert the literal periodic sublattice and power-law mesh of the authors' planar Theorem 1.7 in general dimension. For plus boxes the theorem gives full magnetization reconstruction and full reconstruction of a median-threshold majority; zero-threshold majority need not be nondegenerate (see §3). Thus (1) answers the explicit high-probability clause and gives full sparse reconstruction of the stated nondegenerate observables, rather than a new finite-size scaling law. The original paper's Theorem 1.6 had already given full reconstruction of magnetization and nonzero clue for majority on critical tori; Theorem 1.7 gives the stronger explicit grid conclusion for planar boxes. The [2020 dissertation's Proposition 3.4.4](https://www.etd.ceu.edu/2020/galicza_pal.pdf#page=88) gives positive-probability reconstruction on critical tori, and its planar Theorem 3.4.5 states a more specialized sublattice conclusion. The [published proof after Theorem 1.7](https://arxiv.org/pdf/2406.09232#page=65) explicitly notes that its planar correlation-limit argument is unavailable on tori. We do not claim new planar-box scaling laws or that reconstruction of magnetization from random torus samples was previously unknown.

## 1. Uniform conditional variance from local criticality

We use only two infinite-volume facts: the critical zero-field Gibbs measure is unique, and its susceptibility is infinite. For nearest-neighbor models, critical uniqueness follows from the vanishing spontaneous magnetization ([Aizenman–Duminil-Copin–Sidoravicius](https://arxiv.org/pdf/1311.1937#page=8), Corollary 1.4 in \(d\ge3\); [Duminil-Copin–Hongler–Nolin](https://arxiv.org/abs/0912.4253) or the classical planar solution in \(d=2\)). Write \(m_+(r)\) for the center expectation in the lattice cube \([-r,r]^d\) with all-plus boundary; \(m_+(r)\to0\). The divergence of critical susceptibility is the classical sharpness result (see [Aizenman–Barsky–Fernández](https://webspace.science.uu.nl/~ferna107/papers/_87_ABF_JSP.pdf) and the Simon reference and comparison in [Galicza–Pete, proof of Theorem 1.6(3)](https://arxiv.org/pdf/2406.09232#page=63)). We give the consequence below without requiring a rate for either fact.

For integers \(s\) tending to infinity let \(r=\lfloor s/16\rfloor\), and define
\[
 L=\min\{r,\lfloor m_+(r)^{-1/(2d)}\rfloor\},\qquad
 H(s)=\sum_{\|z\|_\infty\le L}\langle\sigma_0\sigma_z\rangle^{{\rm free}}_{[-r,r]^d,\beta_c}.
\]
Interpret the second term defining \(L\) as infinite if \(m_+(r)=0\). Then \(L\to\infty\), \(H(s)\to\infty\) by nonnegativity and local convergence, and \(m_+(r)(2L+1)^d\to0\). These are finite-cube quantities except when taking their limits.

Let \(Q\) be a lattice cube of side \(s\) with *any deterministic boundary spins* \(\xi\), and let \(x\) lie in its central half. Every \(y=x+z\), \(\|z\|_\infty\le L\), is at distance at least \(r\) from the boundary. The probabilities of \(+1\) at either point under the plus and minus cube laws differ by at most \(m_+(r)\), by monotone domain comparison. The mixed-boundary law and the restriction of the infinite-volume critical law are both stochastically between the plus and minus cube laws (the latter by the DLR condition). Couple each separately to the plus cube law in the coordinatewise order. The expected discrepancy at each indicated coordinate is at most \(2m_+(r)\); by the triangle inequality for expectations and \(|ab-a'b'|\le|a-a'|+|b-b'|\) for spins, this bounds the difference of the two product expectations by \(8m_+(r)\). Their conditional one-point means in the mixed law have magnitude at most \(m_+(r)\). Comparing the infinite-volume product to the finite free-cube product by Griffiths monotonicity therefore gives
\[
 \mathrm{Cov}^{\xi}_Q(\sigma_x,\sigma_{x+z})
 \ge \langle\sigma_0\sigma_z\rangle^{\rm free}_{[-r,r]^d,\beta_c}-9m_+(r).
\]
All other covariances in the cube are nonnegative by FKG. For each such \(x\) sum over \(\|z\|_\infty\le L\); the error \(9(2L+1)^d m_+(r)\) goes to zero. There are at least \(c_d s^d\) choices of \(x\). For all large \(s\), uniformly in \(\xi\), we have proved
\[
            \mathrm{Var}^{\xi}_Q\Big(\sum_{x\in Q}\sigma_x\Big)
                   \ge c_d s^d H(s).                                      \tag{2}
\]
The ambient model can now be any of the stated geometries.

## 2. Conditional Berry–Esseen and an explicit sparse design

Put \(N=n^d\) (up to the harmless distinction of a pinned external layer), \(s=\lfloor n^{1/4}\rfloor\), and \(H=H(s)\). Place at least \(c_d N/s^d\) disjoint \(s\)-cubes with a one-layer gap between each pair, in a nonwrapping interior region. Given all spins \(\mathcal A\) in the complement, the laws inside the chosen cubes are independent with fixed, possibly mixed, boundaries. The outside contribution to \(T_n\) is then fixed. Let \(V_{\mathcal A}\) be the conditional total variance; (2) gives \(V_{\mathcal A}\ge c_d N H\). Each centered cube total is bounded in absolute value by \(2s^d\), so the sum of their conditional third absolute moments is at most \(2s^d V_{\mathcal A}\). Conditional Berry–Esseen gives, for any real \(a\) and \(b\ge0\),
\[
 \mathbb P\{|T_n-a|\le b\mid\mathcal A\}
 \le C_d\frac{b+s^d}{\sqrt{NH}}.                                            \tag{3}
\]
The mean may shift with \(\mathcal A\), since a normal assigns at most its maximum density times the interval length. Closed endpoints are allowed by taking left limits in the CDF bound. The bound is uniform over \(\mathcal A\) and in particular also holds for \(\mathcal A\)-measurable centers. Since \(s^d=O(N^{1/4})\) and \(H\to\infty\), this proves (1); also \(\mathrm{Var}(T_n)\ge c_d N H\) by averaging the conditional variance.

To specify the sample, independently of the spins tile the domain into grid cells of side \(h=\max\{1,\lfloor H^{1/(2d)}\rfloor\}\), using clipped cells at its edges, and read one uniformly sampled spin \(X_D\) from each cell \(D\), independently between cells. We have \(h\to\infty\) and \(h=o(n)\) since \(H\le(2r+1)^d\). There are \(O(N/h^d)=o(N)\) queries. The estimator \(T'=\sum_D |D|\,\sigma_{X_D}\) is unbiased over the design conditional on all spins, and its conditional variance over the design is at most \(\sum_D |D|^2\le N h^d\le N H^{1/2}\) for all large \(n\). This tends to zero relative to \(\mathrm{Var}(T_n)\), so the clue of magnetization tends to one (also in probability over reveal sets for the random design).

A deterministic version chooses the sites one cell at a time by minimizing the spin-law squared error averaged over still-random later choices; take the lexicographically first minimizer. Each such conditional objective is obtained from the finite spin two-point expectations by expanding the square, so the prescription needs no observation of the realized spins. The average over candidates is the previous value, so the deterministic final squared error is still at most \(N H^{1/2}\). This also spells out a well-distributed nonadaptive reveal set, without asserting an efficient partition-function computation.

For any deterministic threshold \(a_n\), disagreement between \(\mathbf 1_{\{T_n>a_n\}}\) and \(\mathbf 1_{\{T'>a_n\}}\) is bounded by the sum of the probabilities \(|T_n-a_n|\le \sqrt N H^{3/8}\) and \(|T_n-T'|>\sqrt N H^{3/8}\). These tend to zero by (3) and Chebyshev, for either design. The resulting normalized clue tends to one whenever the target indicators are nondegenerate, since conditional expectation minimizes MSE. For zero threshold in the sign-symmetric free and periodic laws, (1) suppresses ties and each sign has probability tending to \(1/2\). For plus boundary choose a median threshold; (1) suppresses the median atom, so both sides again have asymptotic probability \(1/2\). No fixed nonzero limiting law for \(T_n\) is needed.

## 3. Why high-dimensional plus majority is distinguished

For fixed plus boundary in \(d>4\), the actual zero-threshold majority has probability tending to one of being positive. Indeed the wired one-arm lower bound [van Engelenburg–Garban–Panis–Severo, Theorem 1.1](https://arxiv.org/pdf/2510.23423#page=5) and monotone plus-domain comparison imply that every site has mean at least \(c_d/n\) (bound below by all-plus boundary on a cube of side \(O(n)\) centered at that site and containing the original cube). Thus \(\mathbb E T_n\ge c_d n^{d-1}\). The covariance comparison in [Ding–Song–Sun, Corollary 1.3](https://arxiv.org/pdf/2107.09243#page=2) and zero-field Griffiths bound its variance by the sum of infinite-volume zero-field correlations over the cube, which is \(O(n^{d+2})\) by the infrared quadratic bound; apply the limiting form as in [Aizenman–Duminil-Copin–Sidoravicius, Eq. (3.19)](https://arxiv.org/pdf/1311.1937#page=26) to the cube indicator, and use the summation of the lattice Green function. Therefore \(\mathbb P(T_n\le0)\le C_d n^{4-d}\to0\). This is an implication of those earlier estimates and explains why high-probability sign accuracy alone does not establish normalized clue for rare minus outcomes. We do not claim the rare-event normalized clue for this higher-dimensional plus-boundary, zero-threshold statistic.

## Earlier announcement and scope

The [Rényi Institute 2021 slides, p. 17](https://math.bme.hu/~gabor/SparseReconstrRenyi.pdf#page=17) already announced sparse reconstruction of torus majority. The distinct results considered here are the uniform all-dimensional anti-concentration and deterministic per-cell sampling, not the first announcement of qualitative torus-majority reconstruction.
