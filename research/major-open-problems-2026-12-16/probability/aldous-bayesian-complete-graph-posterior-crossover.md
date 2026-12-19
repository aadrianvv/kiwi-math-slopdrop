# Aldous's Bayesian graph gap: the exact posterior observation window on the weighted complete graph

Research manuscript, not externally refereed.

**Question and scope.** [Aldous, *Spectral gap of Bayesian graph Laplacian*, type 2.0](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html) asks for concentration and for the observation time needed to match the true graph gap. It refers to [Aldous–Li, *A Framework for Imperfectly Observed Networks*, 2018, §§1.1–1.2](https://www.stat.berkeley.edu/~aldous/Papers/aldous_li.pdf#page=2) and specifies independent exponential weights at time zero. With \(p(k;s t)\) the Poisson mass, \(\int_0^\infty p(k;st)\,ds=1/t\), so the page's printed density \(t^{-1}p(k;st)\) has mass \(t^{-2}\). The normalized flat-prior rule has rate \(t\), and the proper rate-one exponential prior consistent with the stated time-zero law has posterior rate \(1+t\). We analyze the **coherent proper-prior experiment**, including the true graph drawn from that prior, on \(K_n\), and also quantify what happens if one instead uses the normalized flat-prior draw on the same population. This is not a fixed-rate minimax result, a result for general topologies, or a chosen multi-time posterior coupling.

**Priority.** Earlier Kiwi work, including [R574](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/analysis-probability-and-optimization/r574-aldous-bayesian-laplacian/PROOF.md), [fixed-rate sharp recovery](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/probability/aldous-bayesian-laplacian-sharp-recovery.md), and the [minimum-cut critical law](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/probability/aldous-bayesian-laplacian-critical-gumbel.md), already analyzes bounded-degree or worst-case deterministic-rate questions. The prior [count-gap stopping rule](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/probability/aldous-poisson-network-spectral-gap-stopping.md) concerns relative accuracy and a different estimator. The spectral centering shift below is the one found for Gaussian Laplacians by [Campbell–Luh–O'Rourke, 2025, Theorem 1.4](https://doi.org/10.1214/25-EJP1366), more recently extended to fixed sub-Gaussian atoms in [arXiv:2610.09076, Theorems 1.4–1.5](https://arxiv.org/html/2610.09076v1#S1.SS1). Sections 2–3 below provide the centered-exponential calculation needed for this experiment. [Hüsler–Reiss, 1989](https://doi.org/10.1016/0167-7152(89)90106-5) identifies the same bivariate distribution for maxima of independent Gaussian vectors with correlations tending to one. The new claims here concern the observed-network random posterior law and its exact estimation thresholds, not the general marginal Gumbel phenomenon or a new extreme-value distribution.

## 1. Results

Put \(m=n-1\), \(a_n=\sqrt{2\log n}\), and
\[
 b_n=a_n-\frac{\log\log n+\log(4\pi)}{2a_n},\qquad
 s_n=\frac{\sqrt m}{a_n}.
\]
On each unordered edge independently draw \(W_e^{(0)}\sim\mathrm{Exp}(1)\) and observe \(N_e\mid W_e^{(0)}\sim\mathrm{Poisson}(t_n W_e^{(0)})\), for arbitrary deterministic \(t_n\ge0\). Conditional on the counts, the true weights and any additional independently sampled posterior graph weights \(W^{(j)}\), \(j\ge1\), are iid replicas with independent \(\mathrm{Gamma}(1+N_e,1+t_n)\) edge laws in shape–rate notation. For \(W\) put \(L(W)=\sum_{ij}W_{ij}(e_i-e_j)(e_i-e_j)^\top\), one term per unordered edge, and let \(\gamma(W)\) be its least eigenvalue on the orthogonal complement of the constants. Use the **gap deficit** coordinate
\[
 Z_n(W)=a_n\left(\frac{n-\gamma(W)}{\sqrt m}-b_n\right)-1.
 \tag{1}
\]
Let \(\mathcal Q_n\) be the conditional law of \(Z_n(W^{(0)})\) given all counts, equivalently that of any posterior replica.

**Theorem.** Suppose \(t_n/\log n\to c\in[0,\infty]\). The random probability measures \(\mathcal Q_n\) converge in distribution, for the weak topology, as follows:
* If \(c=0\), the limit is the nonrandom standard Gumbel law.
* If \(0<c<\infty\), put \(\lambda=c^{-1/2}\) and take a Poisson point process \(\{\xi_\ell\}\) on \(\mathbb R\) of intensity \(e^{-z}dz\). The limiting random cdf is
\[
 F_\lambda(x)=\prod_\ell\Phi\left(\frac{x-\xi_\ell+\lambda^2}{\sqrt2\,\lambda}\right).
 \tag{2}
\]
Here \(\Phi\) is the standard normal cdf. The product is the conditional probability of \(\sup_\ell (\xi_\ell-\lambda^2+\sqrt2\,\lambda G_\ell)\le x\), for iid independent standard normals \(G_\ell\).
* If \(c=\infty\), the limit is a random point mass at a standard Gumbel variable.

For every fixed number of posterior replicas, including truth, the joint limit is a sample from the same random law. In particular at \(0<c<\infty\) the joint cdf for two replicas is
\[
 \exp\left[-e^{-x}\Phi\left(\lambda+\frac{y-x}{2\lambda}\right)
           -e^{-y}\Phi\left(\lambda+\frac{x-y}{2\lambda}\right)\right].
 \tag{3}
\]
The two endpoint limits are independent Gumbels for \(c=0\) and equal Gumbels for \(c=\infty\). Every single replica has the same marginal at every \(t\), and (1) converges to standard Gumbel for all \(t_n\).

Consequently, a proper posterior draw has error \(o_{\mathbb P}(s_n)\) for the true gap **if and only if** \(t_n/\log n\to\infty\). The condition is also necessary and sufficient for **some estimator from the count data** to have error \(o_{\mathbb P}(s_n)\). If one instead uses the **unadjusted normalized-flat-prior draw**, still with the present iid exponential truth population, the necessary and sufficient condition for that draw is \(t_n/\sqrt{2n\log n}\to\infty\). At \(t_n/\sqrt{2n\log n}\to d\in(0,\infty)\), its signed error (estimate minus truth) divided by \(s_n\) tends to \(1/d\) in probability; if the ratio tends to zero and \(t_n>0\), the scaled error tends to \(+\infty\). These are fluctuation-level accuracy statements: relative gap consistency in this dense population already holds at time zero. At time zero and for every deterministic time the proper gap divided by its unconditional expectation tends to one (proved below at the relative scale only). If instead the edge weights and Laplacian are both divided by \(n\), keeping vertex rates of order one as in the scaling discussion of Aldous–Li, replace the exposure \(t_n\) everywhere by physical time divided by \(n\) and divide \(s_n\) by \(n\).

## 2. Joint extremes for the degree deficits

A row's positive weighted degree is \(U^{(j)}=\sum_e W_e^{(j)}\) over its \(m\) incident edges, with score \(Y^{(j)}=a_n[(m-U^{(j)})/\sqrt m-b_n]\). Throughout this section the same calculations hold with \(m\) replaced in the degree sum and in this formula by \(n-k\) for any fixed \(k\). The marginal \(U^{(j)}\) is \(\mathrm{Gamma}(m,1)\). For \(u=m-z\sqrt m\) and \(|z|\le C a_n\), Stirling's formula and \(\log(1-z/\sqrt m)\) give
\[
 \sqrt m\, f_{\mathrm{Gamma}(m,1)}(m-z\sqrt m)
 =\frac{e^{-z^2/2}}{\sqrt{2\pi}}\exp\big[O_C((1+|z|^3)/\sqrt m)\big].
 \tag{4}
\]
In addition, the same gamma moment generating function gives \(\Pr(\pm(m-U)/\sqrt m\ge d a_n)\le n^{-d^2+o(1)}\) for every fixed \(d>0\), by using tilt of size \(d a_n/\sqrt m\) for the unscaled sum. Integrating (4) up to \(C a_n\) with any \(C>1\), and using this tail bound for the rest, yields \(n\Pr(Y^{(j)}>x)\to e^{-x}\). The densities of \(Y^{(j)}\) times \(n\) tend uniformly on compact sets to \(e^{-x}\), directly by (4).

Fix one reference replica, say \(0\), and condition on \(U^{(0)}=u\). Its incident count total \(K\) is \(\operatorname{Poisson}(t_n u)\), since this is true given all its incident true weights and the intensity depends only on their sum. Given the count vector, each other degree has law \(\mathrm{Gamma}(m+K,1+t_n)\) independently, depending on the count vector only through \(K\). Thus given \(u,K\), write \(U^{(j)}=(m+K+T_{m+K}^{(j)})/(1+t_n)\) with independent sums \(T_q^{(j)}\) of \(q\) centered unit exponentials. With \(z=(m-u)/\sqrt m\) the exact conditional difference is
\[
 Y^{(j)}-Y^{(0)}=-\frac{a_n z}{1+t_n}
 -\frac{a_n}{(1+t_n)\sqrt m}\big[K-t_nu+T_{m+K}^{(j)}\big].
 \tag{5}
\]
If \(Y^{(0)}\) belongs to a fixed bounded set, \(z/a_n\to1\) and \(u/m\to1\) uniformly. At \(0<c<\infty\), the independent-sum CLT gives, jointly for finitely many \(j\), a Gaussian limit for (5) with mean \(-2\lambda^2\), variance \(4\lambda^2\), and covariance \(2\lambda^2\) for distinct \(j\)'s. Indeed \((K-t_nu)/\sqrt{t_nu}\) tends to standard normal, while given \(K\) the centered gamma sums normalized by \(\sqrt{m+K}\) have product characteristic functions converging uniformly for \(K\ge0\) to those of independent standard normals (the sum length is at least \(m\)). Since \((m+K)/(m+t_nu)\to1\) in probability, the limiting gamma normals are independent of the count normal. Both coefficients with the deterministic normalizations tend to \(\sqrt2\,\lambda\). This reasoning applies along every bounded sequence of reference scores, so the resulting limit is uniform for conditioning scores in compacts, with thresholds tending to continuity values.

For \(c=0,\infty\) use the exact mean \(-a_n z/(1+t_n)\) and variance \(a_n^2(m+2t_nu)/(m(1+t_n)^2)\) in (5). For \(c=0\) the mean tends uniformly to \(-\infty\) on bounded sets and the variance divided by the squared mean tends to zero. For \(c=\infty\) both the mean and variance tend to zero. By exchangeability the same conditionals apply with any reference replica.

Let \(\Lambda(x_1,\ldots,x_r)\) be the limiting \(n\) times the one-vertex probability of exceeding at least one of the indicated replica thresholds. To compute it, partition this event by the first exceeded threshold, integrate its reference score from \(x_j\) to a fixed \(M\), then let \(M\) tend to infinity. The tail has contribution at most \(r e^{-M}+o(1)\). The compact density convergence and (5) give
\[
 \Lambda=\sum_{j=1}^r\int_{x_j}^\infty e^{-s}
 \Pr(T_{ij}\le x_i-s\text{ for all }i<j)\,ds,
 \tag{6}
\]
with difference variables having the stated Gaussian limits for critical \(c\), or the constants \(-\infty\) and \(0\) at the endpoints. At \(c=\infty\) the finitely many equality points in the integral have measure zero. Thus below the window \(\Lambda=\sum_j e^{-x_j}\), and above the window \(\Lambda=\max_j e^{-x_j}\).

In the critical case take \(M_j=-\lambda^2+\sqrt2\,\lambda\,G_j\) with independent standard normals. The intensity of a latent marked Poisson point exceeding one or more thresholds is
\[
 \int_{\mathbb R}e^{-z}\Pr(\exists j:z+M_j>x_j)\,dz
 =\mathbb E\max_j e^{M_j-x_j}.
 \tag{7}
\]
It equals (6): partition at the first exceeding \(j\), change variable \(s=z+M_j\), and tilt that mark by \(e^{M_j}\), which has expectation one. The mark \(M_j\) then has mean \(+\lambda^2\) and unchanged variance \(2\lambda^2\); other marks are unchanged and independent. The resulting differences \(M_i-M_j\) have exactly the conditional means and covariances in (5). For \(r=2\), separately consider which of \(e^{M_1-x},e^{M_2-y}\) is larger in (7) and use the same one-mark tilts, obtaining the exponent displayed in (3). Formula (2) is a conditional cdf: the expected number of marked points above \(x\) in its construction is \(e^{-x}\mathbb E e^{M_1}=e^{-x}\), and the ordinary Poisson no-point formula gives a finite maximum with standard Gumbel marginal.

To pass to the \(n\) dependent rows, choose any fixed distinct \(k\) vertices. Condition on all replica weights of their internal edges. Exterior edge rows at these vertices are mutually independent since they use disjoint unordered edges. The internal weights are at most \((k+3)\log n\) except on an event of probability \(o(n^{-k})\), by their exponential marginals and a finite union bound. There are exactly \(n-k\) exterior terms in each row. On the good internal event the exact conversion of a full-score threshold \(x\) to an exterior-score threshold is
\[
 x_{\rm ext}=\sqrt{\frac{n-1}{n-k}}\,(x+a_n b_n)-a_n b_n
   -\frac{a_n}{\sqrt{n-k}}\big[(k-1)-U_{\rm int}\big].
\]
This differs from \(x\) by \(o(1)\) uniformly. The one-row estimate therefore applies by squeezing each threshold by \(x\pm\varepsilon\) and taking \(\varepsilon\downarrow0\), since (7) and the two endpoint intensities are continuous. We obtain \(n^k\) times the joint probability of an exceedance at each chosen row tending to \(\Lambda^k\). In particular all factorial moments of the exceedance count converge to those of a Poisson variable of mean \(\Lambda\); the finite Bonferroni sums, followed by arbitrarily high truncation orders, give the no-exceedance probability \(e^{-\Lambda}\). This proves the claimed finite-replica limits for maxima of the row scores. In particular the single-replica maximum diagonal, before scoring, is \(b_n+O_{\mathbb P}(a_n^{-1})\).

## 3. From degree extremes to graph gaps

Work first in a single replica. Let \(A\) be the centered adjacency matrix with \(A_{ij}=(W_{ij}-1)/\sqrt m\) for \(i\ne j\), \(A_{ii}=0\), and \(D\) the diagonal matrix with \(D_i=-\sum_j A_{ij}\). For \(M=D+A\) one has \(M\mathbf1=0\) and \(L=nI-\mathbf1\mathbf1^\top-\sqrt m\,M\). We prove the scalar expansion
\[
 \ell:=\lambda_{\max}(M)=\max_i D_i+a_n^{-1}+o_{\mathbb P}(a_n^{-1}).
 \tag{8}
\]
As \(\ell>0\) with high probability, its eigenspace is then in \(\mathbf1^\perp\), so \(\gamma(W)=n-\sqrt m\,\ell\) on that event.

We use \(\|A\|\le3\) with probability tending to one by [Bai–Yin (1988), Theorem A](https://doi.org/10.1214/aop/1176991594), on both signs of the centered variance-one Wigner atom. The \(n-1\) rather than \(n\) scaling is immaterial. A union bound also gives \(\max_{ij}|A_{ij}|\le C\log n/\sqrt n\) with probability tending to one, and
\[
 \max_{i,j}|(A^2)_{ij}-\mathbf1_{i=j}|
       =O_{\mathbb P}((\log n)^2/\sqrt n).
 \tag{9}
\]
For (9), truncate each unscaled centered entry at \(C\log n\), and recenter; this differs from the original on a vanishing-probability event or by a deterministic entry shift \(O((1+\log n)n^{-C}/\sqrt m)\). For fixed \(i\ne j\), the products \(A_{ik}A_{jk}\) over distinct \(k\notin\{i,j\}\) are independent and centered, each bounded by \(O((\log n)^2/n)\) after truncation, with total variance \(O(1/n)\). The diagonal squares are treated by the same bounds with their expectations subtracted. These expectations sum to \(1+o(n^{-1/2})\) with \(C\) large. Scalar Bernstein and a union bound over the \(n^2\) pairs prove (9).

Write \(a=a_n\), fix \(0<\delta<1/4\), and use \(\eta=\delta^2/100\). Set \(I=\{i:D_i\ge(1-\eta)a\}\), \(J=I^c\), and \(S=\{i:|D_i|>\delta a\}\). By the Chernoff bounds from §2 and Markov's inequality, with probability tending to one \(|I|\le n^{4\eta}\) and \(|S|\le n^{1-\delta^2/2}\). In particular (9) and the entry bound give
\[
 \|A_{II}\|=o_{\mathbb P}(a^{-1}),\qquad
 \|A_{IJ}A_{JI}-I_I\|=o_{\mathbb P}(1),\qquad
 \|A_{I,S\cap J}\|^2\le\|A_{I,S\cap J}\|_{\rm F}^2=o_{\mathbb P}(1).
 \tag{10}
\]
For the middle bound use \((A^2)_{II}-A_{II}^2\); for the last, \(4\eta<\delta^2/2\) compensates the entry bound. These deterministic inequalities on the good events hold for the sets selected from the matrix itself.

By the last conclusion of §2 and the bounded norm of \(A\), \(\ell/a\to1\) in probability. Thus both \(\ell I_J-D_J\) and \(\ell I_J-M_{JJ}\) are positive definite with minimum eigenvalue at least \(\eta a/2\) with probability tending to one. The resolvent difference between their inverses is \(O_{\mathbb P,\eta}(a^{-2})\) in norm, by the resolvent identity and \(\|A_{JJ}\|\le3\). On \(J\setminus S\) the diagonal resolvent differs from \(1/\ell\) by at most \(C\delta/a\), with \(C\) independent of \(\delta\); on \(S\cap J\) this difference is \(O_\eta(a^{-1})\) and is sandwiched by the small block in (10). Consequently,
\[
 \big\|A_{IJ}(\ell I_J-M_{JJ})^{-1}A_{JI}-\ell^{-1} I_I\big\|
       \le C'\delta/a+o_{\mathbb P,\delta}(a^{-1})
 \tag{11}
\]
with \(C'\) independent of \(\delta\). Here and in (10) the bounds asserted with probability tending to one are enough; there is no conditional independence assumption on \(I\) or \(S\).

The matrix \(\ell I-M\) is positive semidefinite and singular. Since its \(J\)-block is positive definite, its Schur complement on \(I\) is positive semidefinite and singular. Therefore \(\ell\) is exactly the top eigenvalue of
\[
 D_I+A_{II}+A_{IJ}(\ell I_J-M_{JJ})^{-1}A_{JI}.
\]
By (10)–(11) its distance from \(\max_iD_i+\ell^{-1}\) is at most \(C'\delta/a+o_{\mathbb P,\delta}(a^{-1})\). Let \(n\to\infty\) first, then \(\delta\downarrow0\); since \(\ell/a\to1\), (8) follows. By marginal equality it holds simultaneously for any fixed number of replicas even though the replicas are dependent. It follows that (1) differs from its maximum row score by \(o_{\mathbb P}(1)\), transferring all finite-replica laws. The relative concentration assertion also follows: \(\gamma(W)/n\to1\) in probability, and this sequence is uniformly integrable since \(0\le\gamma(W)\le \operatorname{tr}L(W)/(n-1)\) and \(\operatorname{tr}L(W)/(n(n-1))\) is the average of the exponential edge weights, uniformly bounded in \(L^2\). Thus \(\mathbb E\gamma(W)/n\to1\); no convergence of its centered expectation at the Gumbel scale is needed here.

## 4. Conditional law and decision consequences

To derive convergence of the random measures from the finite-replica laws, first note that their mean measures are tight by the marginal limit. For arbitrary \(\varepsilon>0\) choose compact \(K_j\) with \(\sup_n \mathbb E\mathcal Q_n(K_j^c)\le\varepsilon\,2^{-2j}\). Then with probability at least \(1-\varepsilon\) all \(\mathcal Q_n(K_j^c)\le2^{-j}\); the set of laws satisfying these constraints is tight and closed, hence compact. The distributions of \(\mathcal Q_n\) are therefore tight. For any finite family of bounded continuous test functions, mixed moments of their integrals against \(\mathcal Q_n\) are expectations of products of tests of conditional iid replicas. The finite-replica limit determines them, including repetitions, and boundedness makes these mixed moments determining on each finite family. A countable convergence-determining test family then identifies the distribution of any random-measure subsequential limit. In the critical case the Poisson construction gives exactly (2); at the two endpoints it gives the deterministic Gumbel law and the random point mass, respectively.

Set \(s_n=\sqrt m/a_n\) as in §1. If \(t_n/\log n\to\infty\), conditional iid truth and posterior draw have difference \(o_{\mathbb P}(s_n)\) by their equal-coordinate limit. If this ratio does not diverge, some subsequence has finite limit \(c\). On that subsequence the two limiting coordinates are not equal almost surely: for critical \(c\), at the same finite \(x\) the marginal cdf is \(e^{-e^{-x}}\) and the two-coordinate cdf is \(e^{-2\Phi(\lambda)e^{-x}}\), strictly smaller. Below the window use independence. This proves necessity for a posterior draw. If any count-based estimator has vanishing scaled error, the same is true against each conditional iid replica, since they have the same joint law with the data, hence their difference also has vanishing scaled error. Conversely a conditional median \(m(N)\) has tail error at threshold \(\epsilon s_n\) bounded by twice that of the difference of two conditional iid gaps: for a gap above \(m(N)+\epsilon s_n\) the other gap is at most \(m(N)\) with conditional probability at least \(1/2\), and likewise for the other tail. This proves the estimator assertion. Observing all Poisson arrival times up to the deterministic horizon does not help in this population: given the counts these are independent ordered uniform times, with conditional laws independent of the true edge weights.

For \(t_n>0\) the flat draw can be coupled to equal \((1+t_n)/t_n\) times the proper draw, scaling its Laplacian and gap by that factor. Its signed scaled error is the proper draw's scaled error plus \(\gamma(W^{(1)})/(t_n s_n)\). The first term is tight uniformly in the choice of sequence \(t_n\), by marginal equality; it tends to zero when \(t_n/\log n\to\infty\). The second term is \((1+o_{\mathbb P}(1))\sqrt{2n\log n}/t_n\) by the relative gap limit. This proves each flat-prior claim, also for sequences without a limiting time ratio by subsequences.
