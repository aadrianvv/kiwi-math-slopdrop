# Hardy quasi-radial Toeplitz algebras: exact harmonic range and no metric model

Research draft, 18 December 2026.

**Original scope.** Bauer–Rodriguez Rodriguez, [*Complex Analysis and Operator Theory* 16 (2022), article 77, §6 Problem (1), PDF p. 35](https://d-nb.info/1265952515/34#page=35), ask for characterizations of several quasi-radial Toeplitz algebras, suggest bounded uniformly continuous functions for a metric as a possible form, and ask whether the algebras equal the norm-closed linear spans of their Toeplitz generators. For their Hardy algebra of [§4.2, PDF pp. 18–20](https://d-nb.info/1265952515/34#page=18), we answer both proposed forms negatively for every block choice: the closed linear span is an explicit proper harmonic space, and the algebra is not isomorphic to \(UC_b(Y,d)\) for **any** metric space. This does not give a description of all elements by some different kind of condition, and it does not address the weighted-Bergman or infinite-Fock clauses in that question.

We use the diagonalization and spectral setup of Bauer–Rodriguez Rodriguez §4.2, based on [Loaiza–Vasilevski (2020), Theorem 3.1 and §6](https://doi.org/10.1007/s00020-020-02580-x). In particular the block projections were already established in [Bauer–Rodriguez Rodriguez Corollary 4.4, p. 20](https://d-nb.info/1265952515/34#page=20); we do not claim them as new. Their [2024 thesis bibliographic record](https://research.uni-hannover.de/en/publications/commutative-toeplitz-algebras-and-gelfand-theory/) concerns related mixed-symbol Gelfand theory. We did not locate the exact Hardy linear-span or no-metric conclusion in the accessible sources, and do not assert the unavailable thesis full text was checked.

## 1. Diagonal symbols as a Pólya harmonic space

Write the sphere in \(\mathbb C^n\), \(n\ge2\), in \(K=m+1\ge2\) blocks of complex dimensions \(\lambda=(k_1,\dots,k_m,1)\), where the last block is the last coordinate. Set \(x_i=\lVert z^{(i)}\rVert^2\), so \(x\) lies in the standard simplex \(\Delta=\{x_i\ge0,\sum_i x_i=1\}\). The bounded quasi-radial symbols are exactly bounded measurable \(f(x)\), modulo simplex Lebesgue-null sets. On the monomial block of total degrees \((\kappa_1,\ldots,\kappa_m,p)\), the eigenvalue is
\[
 U_f(\alpha)=\int_\Delta f(x)\,dD_\alpha(x),\qquad
 \alpha=\lambda+(\kappa_1,\ldots,\kappa_m,p),\quad
 \alpha\in\mathcal X=\lambda+\mathbb N_0^K,
 \tag{1}
\]
where \(D_\alpha\) is the Dirichlet law with density proportional to \(\prod_i x_i^{\alpha_i-1}\). This also follows directly from the representation of uniform surface measure by a normalized standard complex Gaussian. The squared coordinate magnitudes have Dirichlet parameters all one; multiplying by the squared monomial increases those parameters by the coordinate degrees, then summing within each block adds its parameters. Torus invariance gives diagonality. Each block is nonempty, so the operator norm is the sup of the eigenvalue sequence over \(\mathcal X\).

Let \(N(\alpha)=\sum_i\alpha_i\). The Dirichlet laws satisfy the exact identity
\[
 D_\alpha=\sum_i\frac{\alpha_i}{N(\alpha)}D_{\alpha+e_i}.
 \tag{2}
\]
Indeed the density ratio for \(\alpha+e_i\) is \(N(\alpha)x_i/\alpha_i\). Thus each sequence (1) is harmonic for the elementary Pólya chain which adds \(e_i\) with probability \(\alpha_i/N(\alpha)\).

Conversely all bounded harmonic sequences are of this form, isometrically. To see this, draw \(P\sim D_\lambda\), then sample iid categorical observations conditional on \(P\); let \(\alpha_j\) be \(\lambda\) plus their count vector at time \(j\). The exact posterior is \(D_{\alpha_j}\), the predictive chain is (2), and \(P\) is measurable from the full history by the empirical frequencies. Therefore \(U_f(\alpha_j)\to f(P)\) almost surely by martingale convergence; in particular \(\|U_f\|_\infty=\|f\|_{L^\infty}\) because \(D_\lambda\) has positive density on the simplex interior. If \(u\) is bounded harmonic, then \(u(\alpha_j)\) is a bounded martingale with limit \(L\). The path function \(L\) is invariant under finite permutations of observations (all sufficiently late count vectors coincide, including the existence of the limit). Conditional on \(P\) those observations are iid, so the Hewitt–Savage zero–one law makes \(L=f(P)\) almost surely, for some bounded measurable \(f\). Thus \(u(\alpha_j)=E[L\mid\text{observations to }j]=U_f(\alpha_j)\). Every state is reached with positive probability at its corresponding time, yielding equality everywhere on \(\mathcal X\).

The single-symbol range is already linear and norm closed. It is a proper subspace of the generated \(C^*\) algebra \(\mathcal A_H\). For instance, \(u(\alpha)=U_{x_1}(\alpha)=\alpha_1/N(\alpha)\) is harmonic, but its pointwise square is not: the next-step conditional variance of \(u\) is strictly positive at every state since \(K\ge2\). On the other hand \(u^2\in\mathcal A_H\). This answers the Hardy linear-closure question.

The same chain gives a useful necessary condition for the **full** algebra: every \(\gamma\in\mathcal A_H\) has \(\gamma(\alpha_j)\) convergent almost surely. Approximate \(\gamma\) in sup norm by polynomials in the sequences \(U_f\) and their conjugates. The countably many constituent generator martingales converge simultaneously almost surely, and uniform approximation gives convergence for \(\gamma\) there. In fact their limits give a surjective contractive \(*\)-homomorphism \(\mathcal A_H\to L^\infty(\Delta)\), sending \(U_f\) to \(f\). On polynomials the resulting functions of \(P\) obey all uniform norm bounds for their sequence representatives, by taking the path limits; the map then extends continuously and is surjective by (1).

## 2. Total-variation continuity is necessary but not sufficient

Give \(\mathcal X\) the metric \(D(\alpha,\beta)=\|D_\alpha-D_\beta\|_{\rm TV}\), using the total mass of the variation of the signed difference. Distinct parameters have distinct simplex densities (or use their means and variances). Every \(U_f\) is \(D\)-Lipschitz, so \(\mathcal A_H\subseteq UC_b(\mathcal X,D)\). The inclusion is strict. Use the real sequence
\[
 g(\alpha)=\sin(\log N(\alpha)).
 \tag{3}
\]
It cannot belong to \(\mathcal A_H\): at step \(j\) of the Pólya chain, \(N(\alpha_j)=N(\lambda)+j\), and the sine in (3) has limsup one and liminf minus one along these successive integers. The almost sure limit condition even gives \(\operatorname{dist}(g,\mathcal A_H)=1\).

To show (3) is uniformly continuous in \(D\), we prove that \(D(\alpha,\beta)\to0\) along any sequence of pairs implies \(N(\alpha)/N(\beta)\to1\). The first-coordinate marginal is Beta with positive shapes \(a=\alpha_1,\ b=N(\alpha)-a\), each at least one. Its mean and standard deviation satisfy \(m=a/(a+b)\),
\[
 \sigma^2=\frac{m(1-m)}{a+b+1},\qquad
 \sigma\le\min(m,1-m).
 \tag{4}
\]
The standardized fourth moment is bounded uniformly for \(a,b\ge1\): using \(E[X^q]=(a)_q/(a+b)_q\) for \(q=1,2,3,4\), excess kurtosis is
\[
 6\frac{(a-b)^2(a+b+1)-ab(a+b+2)}{ab(a+b+2)(a+b+3)}
 \le 6(1/a+1/b)\le12 .
\]
For each of the two marginals, rescale by the **larger** of their two standard deviations and center at the mean of that larger-variance law. For all sufficiently late pairs the two intervals of radius twice the respective standard deviations about the means intersect: each carries its own mass at least \(3/4\) by Chebyshev, and the two laws are close in total variation. Thus the normalized means differ by at most four and the two normalized fourth moments are uniformly bounded. Truncation now shows their normalized first and second moments approach each other, since total variation goes to zero. The smaller standard deviation divided by the larger tends to one, and the two means differ by little-o of the larger standard deviation. By (4) this yields relative convergence to one of both means and both complementary means. Applying the variance formula (4) gives \((N(\alpha)+1)/(N(\beta)+1)\to1\), and hence \(N(\alpha)/N(\beta)\to1\). Since \(\sin\) is Lipschitz, (3) is uniformly continuous in \(D\), as claimed.

## 3. No other metric model can repair this

We first record a separation fact about **sequences** of pairs, distinct from any claim about general nets in the Gelfand spectrum:
\[
 \big[U_f(\alpha_j)-U_f(\beta_j)\to0\text{ for every bounded }f\big]
 \quad\Longrightarrow\quad D(\alpha_j,\beta_j)\to0.
 \tag{5}
\]
Suppose instead \(D(\alpha_j,\beta_j)\ge\varepsilon>0\) along a subsequence. A bounded-total subsequence of parameters can be made constant, since each such set is finite. For totals tending to infinity one can pass to converging mean vectors, and the Dirichlet laws converge weakly to the corresponding point mass (sum of coordinate variances is at most \(1/(N+1)\)). Any two different weak limits are separated by a continuous \(f\). Thus the only remaining case is that both weak limits are the same point mass at \(p\in\Delta\); all the actual laws are nonatomic. Put \(\nu_j=D_{\alpha_j}-D_{\beta_j}\). Choose nested open balls about \(p\) of radii tending to zero and a subsequence so that for its \(j\)-th pair the outer ball misses total measure at most \(\varepsilon/8\) under the two laws combined, while the next smaller ball has total measure at most \(\varepsilon/8\). The first choice uses common concentration, the second absence of an atom at \(p\); radii can be chosen avoiding sphere masses. On the disjoint annuli cut out by these balls prescribe \(f\) to be the sign of the density of \(\nu_j\) on its corresponding annulus, and set it to zero elsewhere. Then \(|f|\le1\), and \(\int f\,d\nu_j\ge\|\nu_j\|_{\rm TV}-2(\varepsilon/4)\ge\varepsilon/2\) for that subsequence. This contradicts the hypothesis of (5).

If some metric \(d\) on \(\mathcal X\) made every generator uniformly continuous, then closeness in \(d\) would force closeness in \(D\) **uniformly**. Otherwise metric pairs with \(d\to0\), \(D\ge\varepsilon\), contradict (5). Thus \(UC_b(\mathcal X,d)\) would contain all of \(UC_b(\mathcal X,D)\). In view of (3), it could not be exactly \(\mathcal A_H\).

Finally, this excludes abstract \(*\)-isomorphism to \(UC_b(Y,d)\) on any metric space \(Y\), not just a model on the given indices. The natural evaluations \(\mathcal X\) form a dense subset of the Gelfand spectrum of \(\mathcal A_H\), because their sup norm is faithful, and each is an isolated point since its characteristic sequence is in the algebra (the block projections of Corollary 4.4). For a short independent proof of that fact, use the first moments \(U_{x_i}\) and \(U_{x_1^2}\). The joint moment data recover \(N\) by (4), then recover each \(\alpha_i=Nm_i\). Positive variance at a fixed state confines any sufficiently close moment data to bounded total \(N\) and thus finitely many indices. Continuous functional calculus on the joint compact image then gives its characteristic sequence.

For any metric \(Y\), evaluation embeds \(Y\) as a dense topological subspace of the spectrum of \(UC_b(Y,d)\). The embedding induces the metric topology since the bounded distance functions at each basepoint are uniformly continuous; density again follows from faithfulness of the sup norm. In any proposed spectral homeomorphism, each isolated point belonging to \(\mathcal X\) must therefore belong to the image of \(Y\). The pulled-back copy of \(\mathcal X\) is dense in \(Y\), since \(\mathcal X\) is dense in the whole spectrum. Restriction to this dense metric subset identifies \(UC_b(Y,d)\) with all bounded uniformly continuous functions on that subset, by unique uniform extension. At the natural evaluations this would give exactly the metric model on \(\mathcal X\) just ruled out. This completes the claimed obstruction.
