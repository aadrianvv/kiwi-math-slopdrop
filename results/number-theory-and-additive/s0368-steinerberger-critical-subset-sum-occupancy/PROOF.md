# Almost distinct subset sums and the critical occupancy law

Let \(a_1,\ldots,a_n\) be independent uniform integers in \([1,M]\). Write \(D_n\) for the number of distinct values of their \(2^n\) subset sums, and \(D_{n,j}\) for the number of values with exactly \(j\) representations, \(j\ge1\). Representations are indexed subsets. Put \(c_n=M\sqrt n/2^n\) and
\[
 \phi_3(t)=\sqrt{\frac{3}{2\pi}}e^{-3t^2/2}.
\]

**Theorem.**
* If \(c_n\to\infty\), then \(\mathbb E(1-D_n/2^n)=O(1/c_n)\), so \(D_n/2^n\to1\) in probability.
* If \(c_n\to c\in(0,\infty)\), put \(\lambda_c(t)=2\phi_3(t)/c\). Then in probability (and in mean),
\[
 \begin{split}
 \frac{D_n}{2^n}&\longrightarrow \frac c2\int_{\mathbb R}
                    (1-e^{-\lambda_c(t)})\,dt,\\
 \frac{D_{n,j}}{2^n}&\longrightarrow \frac c2\int_{\mathbb R}
                    e^{-\lambda_c(t)}\frac{\lambda_c(t)^j}{j!}\,dt
                    \qquad(j\ge1).
 \end{split}
 \tag{1}
\]
The first limit lies strictly between zero and one for each finite \(c>0\).
* If \(c_n\to0\), then \(D_n/2^n\to0\) even for arbitrary deterministic \(a_i\in[1,M]\). For deterministic nearly full occupancy \(D_n=(1-o(1))2^n\) one necessarily has \(\max a_i\ge(\sqrt{2/\pi}-o(1))2^n/\sqrt n\).

The random assertions also hold for a uniformly sampled \(n\)-subset of \([1,M]\) at the same scales. In particular \(M=\lfloor 2^n/n^{1/4}\rfloor\) gives an affirmative answer to the almost-distinct question in [Steinerberger, *Some Remarks on the Erdős Distinct Subset Sums Problem*, arXiv:2208.12182, PDF p. 2](https://arxiv.org/pdf/2208.12182#page=2), also [his problem list, §8, PDF p. 12](https://faculty.washington.edu/steinerb/openproblems.pdf#page=12). This is not the all-sums-distinct Erdős conjecture.

**Prior.** [Borgs–Chayes–Pittel, *Phase transition and finite-size scaling for the integer partitioning problem* (2001), §§6–7](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/11/Phase-Transition-and-Finite-size-Scaling-for-the-Integer-Partitioning-Problem.pdf#page=41) establish independent Poisson limits for counts at finitely many fixed nonnegative discrepancies in the critical window, conditional on the parity, and the limiting smallest-discrepancy law. They already give the local near-zero Poisson parameter \(\sqrt{6/\pi}/c\) at positive fixed discrepancy. Their sign-symmetrization and rank/characteristic-function method are antecedents of the proof below. The statements here concern the macroscopic variation of the Poisson parameter on the \(M\sqrt n\) scale, and the global occupancy and multiplicity laws (1); we did not locate those global laws in a targeted search. The deterministic lower bound uses the Berry–Esseen method of [Dubroff–Fox–Xu, *A note on the Erdős distinct subset sums problem*](https://arxiv.org/abs/2006.12988), with the extra occupancy-loss term retained.

## 1. Simple bounds away from the critical scale

For any fixed integer weights, set \(S(\varepsilon)=\sum_i\varepsilon_i a_i\) for independent signs. Its \(2^n\) values are an affine bijective transform of the same subset-sum values, all in a fixed congruence class modulo two. Its standard deviation is \(\sigma=(\sum_i a_i^2)^{1/2}\le M\sqrt n\). For \(w>0\), the number of occupied sites in \([-w,w]\) is at most \(w+1\), and the number outside is at most \(2^n\sigma^2/w^2\) by Chebyshev. If \(\sigma=o(2^n)\), choose \(w=\sqrt{\sigma 2^n}\) to get \(D_n=o(2^n)\).

Conversely, if \(D_n=(1-\eta_n)2^n\) with \(\eta_n\to0\), for any interval there are at most its number of parity-compatible sites plus \(\eta_n2^n\) representations in it. In particular
\[
 \mathbb P(|S|\le w)\le(w+1)/2^n+\eta_n.
\]
Taking \(w=2\sigma\) and applying Chebyshev gives \(\sigma\gtrsim 2^n\). Along subsequences with \((\max a_i)\sqrt n/2^n\) bounded, Berry–Esseen now gives convergence of \(S/\sigma\) to the standard normal, since \(\sum a_i^3/\sigma^3\le\max a_i/\sigma=O(n^{-1/2})\). Taking \(w=\delta\sigma\) for fixed \(\delta>0\), we get \(\liminf\sigma/2^n\ge(2\Phi(\delta)-1)/\delta\), then let \(\delta\downarrow0\). The result follows from \(\sigma\le\sqrt n\max a_i\); subsequences on which the normalized maximum is unbounded pose no issue.

For the random upper-scale bound, let \(Y\) be uniform on \(\{\pm1,\ldots,\pm M\}\) and \(\chi_M(u)=M^{-1}\sum_{r=1}^M\cos(ru)\). We will use
\[
 |\chi_M(u)|\le e^{-b\min(M^2\|u\|_{2\pi}^2,1)},\qquad
 \int_{-\pi}^{\pi}|\chi_M(u)|^k\,du\le C/(M\sqrt k)\quad(k\ge2),
 \tag{2}
\]
for absolute constants and large \(M\), where \(\|u\|_{2\pi}\) is distance to \(2\pi\mathbb Z\). Near zero the cosine Taylor expansion gives a Gaussian bound for \(|u|\le b'/M\). In a fixed annulus \(b'\le M|u|\le B\), the rescaled sums converge uniformly to \(\int_0^1\cos(v x)\,dx\), whose modulus is strictly below one off zero. Outside this range use the geometric-sum bound \(C_0/(M|u|)\) on \([-\pi,\pi]\), with \(B>2C_0\). Integrating its \(k\)-th power outside \(B/M\) gives \(O(2^{-k}/[M(k-1)])\); the inner two ranges give the remaining \(O(1/(M\sqrt k))\).

For two independent uniform subsets, their symmetric-difference size \(K\) has law \(\operatorname{Bin}(n,1/2)\); conditional on the difference support, the signs of their sum difference are independent and fair. The probability of equal sums conditional on \(K=k\ge2\) is at most \(C/(M\sqrt k)\) by (2) and inversion; \(k=1\) is impossible, and \(k=0\) is the identical subset. Thus the expected number of unordered distinct colliding pairs is at most
\[
 C4^n M^{-1}\mathbb E[\mathbf1_{K\ge2}K^{-1/2}]\le C'4^n/(M\sqrt n),
\]
the last bound by a binomial tail estimate. Each sum of multiplicity \(r\) loses \(r-1\le\binom r2\) occupied sites. This proves the supercritical statement and already answers Steinerberger’s original question.

## 2. Macroscopic profile of the discrete Poisson counts

For the proof of (1) we can replace \(a_i\) by independent copies \(Y_i\) of \(Y\): changing any coefficient sign permutes the list of signed sums and leaves the parity of the total unchanged. Let \(R_n(s)\) count the sign vectors with signed sum \(s\). If \(s_1,\ldots,s_d\) are nonzero target sites with distinct absolute values, in a single parity class, and \(s_j/(M\sqrt n)\to t_j\), we claim that, conditional on the total having that parity, \((R_n(s_1),\ldots,R_n(s_d))\) converges to independent Poisson variables with means \(\lambda_c(t_j)\). The \(t_j\) need not themselves be distinct or nonzero. We exclude exact zero and exact opposite sites because of sign reversal.

Test a mixed factorial moment of total order \(k>0\) by summing over the \(k\) sign rows, one for each required representation. Weight vectors with identical or opposite rows give no contribution, apart from duplicate rows at the same target already excluded by the falling factorial. Indeed different target groups have distinct absolute values, and within one target group the nonzero target excludes opposites. For a matrix with column rank \(r<k\) and no such row relation, its column span intersects \(\{\pm1\}^k\) in at most \(2^r-1\) points. To see this, choose \(r\) coordinate projections injective on the span. If all \(2^r\) sign tuples occurred, each remaining coordinate would be a linear form on a full sign cube taking only \(\pm1\). Such a form is \(\pm\) a single coordinate: after absorbing coefficient signs, at the all-positive tuple its value is \(1\), and flipping any coordinate with a nonzero coefficient forces that coefficient to be \(1\). This would make two rows equal or opposite. There are only \(O_k(1)\) possible column spans generated by cube vertices, and for rank \(r\) the hit probability is \(O(M^{-r})\) by freezing all variables except those in an invertible \(r\)-column minor. Hence the total rank-deficient contribution is
\[
 O_k\left(\sum_{r<k}(2^r-1)^n M^{-r}\right)=o(1).
 \tag{3}
\]

Call a matrix typical if each sign-column pattern occurs \(n/2^k+O(n^{2/3})\) times, taking tolerance \(n^{2/3}\). Among \(2^{nk}\) equally weighted matrices the atypical fraction is \(O_k(e^{-b_k n^{1/3}})\) by Hoeffding’s inequality. For full rank each hit has probability \(O_k(M^{-k})\) by the same minor bound, so their total atypical contribution is \(o(1)\) as well.

Here is the uniform local limit on the typical matrices. Write their columns as \(\omega_1,\ldots,\omega_n\). The integral torus inversion for \(\sum_iY_i\omega_i\) has characteristic product \(\prod_i\chi_M(\theta\cdot\omega_i)\). The column lattice generated by all the cube patterns is
\[
 \Lambda_k=\{\mathbf s\in\mathbb Z^k:s_i\equiv s_1\bmod2\text{ for every }i\},
\]
of index \(2^{k-1}\): the all-positive vector together with its single-coordinate flips generates the all-positive vector and every \(2e_i\). For \(\mathbf s\in\Lambda_k\), uniformly in the typical matrix and the target point,
\[
 \mathbb P\!\left(\sum_iY_i\omega_i=\mathbf s\right)
 =
 \frac{2^{k-1}}{(M\sqrt n)^k}
   \left[\prod_{i=1}^k\phi_3\!\left(\frac{s_i}{M\sqrt n}\right)+o(1)\right].
 \tag{4}
\]

For completeness, let \(u_n=M^{-1}n^{-2/5}\). On the set where some pattern \(\omega\) has \(\|\theta\cdot\omega\|_{2\pi}>u_n\), reserve a fixed positive fraction of its occurrences for (2) to gain \(e^{-b'_k n^{1/5}}\). With separately reserved occurrences from \(k\) linearly independent patterns use the integral in (2), bounding all other factors by one. The induced linear map on the \(k\)-torus is surjective and sends normalized Haar measure to normalized Haar measure, so that integral bound multiplies to \(O_k((M\sqrt n)^{-k})\). This works even if the offending pattern is one of the \(k\) patterns, reserving separate copies; sum over finitely many choices of the offending pattern. The resulting tail is \(o((M\sqrt n)^{-k})\).

On the complementary set all dot products are within \(u_n\) of \(2\pi\mathbb Z\). The \(k\) independent patterns force such a point into \(O_k(u_n)\)-neighborhoods of finitely many candidate torus points determined by those exact congruences; the remaining patterns rule out any point not in the dual group of \(\Lambda_k\), since the finitely many nonzero gaps are fixed. Locally the neighborhoods at genuine dual points are translations of the one at zero, containing a ball of radius \(b_k u_n\) and contained in a ball of radius \(C_k u_n\); their phases agree for \(\mathbf s\in\Lambda_k\). Rescale the neighborhood of zero by \(M\sqrt n\). The Taylor formula \(\log\chi_M(v)=-\mathbb E(Y^2)v^2/2+O(M^4v^4)\), valid on these neighborhoods, has total error \(O(n^{-3/5})\). The rescaled covariance is \( (\mathbb E Y^2/M^2)\,n^{-1}\sum_i\omega_i\omega_i^\top\to I_k/3\) uniformly on typical matrices. The neighborhood expands to all of \(\mathbb R^k\) in the rescaled variable, the Gaussian bound in (2) gives an integrable majorant there using independent patterns, and the phase has modulus one. Thus the local integral converges in \(L^1\) before the target phase, giving the uniform density assertion (4). The index \(2^{k-1}\) counts the equal contributions of the dual points.

Multiply (4) by the number \((1-o(1))2^{nk}\) of typical matrices and use (3) and the atypical bound. Divide by the probability of the parity class, which tends to \(1/2\), since every hit in a common parity class already implies that class for the total. This gives all mixed factorial moments \(\prod_j\lambda_c(t_j)^{k_j}\) and proves the independent Poisson claim. This convergence is uniform for the one-site and two-site probabilities of occupation or of any chosen fixed multiplicity on bounded macroscopic windows, provided the corresponding sites obey the stated nonzero and non-opposite restrictions. Indeed, any contrary sequence has a subsequence with convergent macroscopic locations; the preceding moment argument applies to it, including coincident macroscopic limits if the exact sites still obey the restrictions.

## 3. A spatial law of large numbers

Fix \(B<\infty\) and condition on either parity of the total. Allowed signed sites in \([-BM\sqrt n,BM\sqrt n]\) have spacing \(2\). By the one-site limit, the expected number of occupied sites normalized by \(2^n\) converges by Riemann summation to \((c/2)\int_{-B}^B(1-e^{-\lambda_c(t)})\,dt\); the site at zero has negligible effect. The same argument for multiplicity \(j\) gives the analogous truncated integral. The conditional variances of these normalized site counts tend to zero: the excluded zero, diagonal, and exact opposite pairs number only \(O_B(M\sqrt n)\), and all other covariances tend uniformly to zero by the two-site limit. The means in the two parity classes have the same limit.

Uniformly in each realization of the coefficients, the number of occupied sites outside this window is at most the number of represented sign vectors there, at most \(2^n/B^2\) by Chebyshev applied only to the signs, since their conditional variance is at most \(nM^2\). The exterior multiplicity-\(j\) count has the same bound. Thus we may send \(B\to\infty\), proving (1) in probability, and boundedness of the normalized counts gives convergence in mean. Since \(\lambda_c>0\) and \(\int (c/2)\lambda_c(t)\,dt=1\), strict positivity of the limit and its strict inequality from one follow from \(0<1-e^{-x}<x\) for \(x>0\).

At all scales in the random assertions the probability that the \(n\) sampled integers are not distinct is \(O(n^2/M)=o(1)\). Conditioning on distinctness gives the uniform set model without changing the convergence conclusions; the supercritical expectation bound also transfers by the same conditioning with probability \(1-o(1)\).

## Reviewed companion from the December campaign

Verified iid detecting matrix thresholds for arbitrary primitive symmetric finite alphabet and entry law finite fourth moment. Upper classical binary; small support atom bound and large support Fourier CLT; lower balanced fixed type gives q~n^-1/2, typical bivariate relative error O(1/n) via odd cubic cancellation, atypical uncorrelated exponential rarity, near ± pairs Hamming entropy savings. Second moment tends1 for m≤(2log b−ε)n/log n. Erdős–Rényi 1963 upper and optimized deterministic/matched random input distinct. Search yielded no exact lower. Distinct from occupancy theorem but same research family. See [random-detecting-matrix-sharp-lower](supporting/random-detecting-matrix-sharp-lower.md).

## Reviewed companion from the December campaign

Verified lattice Poisson exact dissociation threshold M√n/b^n and continuous local relation law. Deficient-rank subspaces have ≤b^r−1 columns unless forbidden duplicate/sign/zero row by integer-coefficient l1≤1; pivot bound. Typical abundant axis columns Bezout localizes Fourier integral including nonunit coeffs; averaged conditional mean and variance sum ν/3, factorial 2^s/2^k sign factors exact. Sub/supercritical moment estimates. BCP 2001 ±1 partition and BCMN 2009 binary continuous REM prior, not omission alphabet; targeted exact model search no overlap. See [random-dissociation-poisson-threshold](supporting/random-dissociation-poisson-threshold.md).
