# The complete cutoff criterion for half-line birth–death cutpoints

**Research draft; 19 December 2026.** [Csáki–Földes–Révész (2008 preprint, J. Theor. Probab. 23 (2010), 624–638), Theorem 1.1, Remark 3 and Conjecture 1.1](https://www.renyi.hu/~csaki/pdf/cutpoint15.pdf#page=5) give the convergent half of the cutpoint criterion for outward nearest-neighbor walks. Their divergent argument uses the technical bound \(D(i)\le\delta i\log i\); the monotonicity needed in that argument is clarified by [Hua-Ming Wang and Lingyun Wang (2025), Introduction, Remark 1](https://www.sciencedirect.com/science/article/abs/pii/S0304414924002588). Their Conjecture 1.1 asks whether ordinary and strong cutpoints are finite simultaneously. Both issues have an affirmative answer throughout their original outward model, with the distinct extensions below. [Lo–Menshikov–Wade (2022), Theorems 1.2–1.3](https://alea.math.cnrs.fr/articles/v19/19-19.pdf#page=3) treat broader classes of nonhomogeneous processes under conditional moment conditions, rather than a criterion for arbitrary birth–death transition probabilities. The scale-product identity and two-site probabilities used here already occur in Csáki–Földes–Révész (2.3), (2.11). The new step is summing the covariance in cumulative inverse-scale coordinates, giving a weighted strong law with no regularity assumption.

Consider a transient nearest-neighbor chain on \(\mathbb Z_{\ge0}\), started at 0, with right transition probabilities \(p_0=1\) and \(0<p_i<1\) for \(i\ge1\). Put \(\rho_i=(1-p_i)/p_i\) and
\[
 D(i,j)=\sum_{k=i}^{j-1}\prod_{\ell=i+1}^k \rho_\ell,\qquad
 D(i)=D(i,\infty),\qquad a_i=D(i)^{-1}.
\]
Transience implies \(D(i)<\infty\) for each \(i\). A cutpoint \(i\) is ordinary if the edge \(i\to i+1\) is upcrossed exactly once. It is called strong if the site \(i\) itself is visited exactly once. These are the definitions of the original paper. Let \(C_i\) and \(S_i\) denote these events, and put \(H(n)=\sum_{3\le i\le n}a_i/\log i\).

**Theorem.**
1. For arbitrary transition probabilities as above, if \(H(n)\to\infty\), then almost surely
\[
 \sum_{3\le i\le n}\frac{{\bf1}_{C_i}}{\log i}\sim H(n).
 \tag{1}
\]
For strong cutpoints the corresponding statement also holds whenever \(\sum_{i=3}^n p_i a_i/\log i\to\infty\), with that sum on the right. No bound on \(D(i)\), asymptotic fairness, or monotonicity is required for either sufficient condition.
2. If \(\inf_{i\text{ sufficiently large}}p_i>0\), the sets of ordinary and strong cutpoints are almost surely finite simultaneously, whether or not \(H\) diverges. In particular this proves the original Conjecture 1.1, where \(p_i\ge1/2\).
3. Suppose, only for this converse, that \(p_i\ge1/2-A/i\) eventually for some finite \(A\ge0\). If \(H(\infty)<\infty\), then almost surely there are only finitely many ordinary cutpoints. Hence under this one-sided drift assumption, ordinary and strong cutpoints are almost surely infinite exactly when \(\sum_{i=3}^\infty[D(i)\log i]^{-1}=\infty\). The full outward model has \(A=0\). We do not assert this necessity for unrestricted signed drifts.

## 1. Exact covariance and its integral upper bound

Write \(Q_i\) for the segment of the path from the first hit of \(i\) until the first hit of \(i+1\); these are independent by strong Markov with nonrandom starting points. All first hits are finite since the chain escapes to infinity. The event \(C_i\) means that \(Q_j\) avoids \(i\) for every \(j>i\). Gambler's ruin gives \(\mathbb P(C_i)=a_i\). For \(i<j\), given \(C_j\), \(C_i\) requires the path between the first hits of \(i+1\) and \(j+1\) to avoid \(i\). Thus
\[
 \mathbb P(C_i,C_j)=\frac{a_j}{D(i,j+1)}.
\]
To see the product index explicitly, \(D(i)=1+\rho_{i+1}D(i+1)\), and \(D(i)-D(i,j+1)=(\prod_{u=i+1}^{j+1}\rho_u)D(j+1)\). These identities give
\[
 D(i,j+1)=D(i)(1-P_{ij}),\qquad P_{ij}=\prod_{u=i}^{j}(1-a_u).
\]
It follows that
\[
 \operatorname{Cov}({\bf1}_{C_i},{\bf1}_{C_j})
 =a_i a_j\frac{P_{ij}}{1-P_{ij}}
 \le \frac{a_i a_j}{e^{a_i+\cdots+a_j}-1}. \tag{2}
\]
For fixed \(i\), \(a_j\) is the increment of \(s_j=\sum_{u=i}^j a_u\). The function \(s\mapsto1/(e^s-1)\) decreases. Bounding its right-endpoint sums by its integral gives
\[
 \sum_{j>i} \frac{a_j}{e^{s_j}-1}
 \le \int_{a_i}^\infty\frac{ds}{e^s-1}
 =-\log(1-e^{-a_i})\le C+\log D(i). \tag{3}
\]
The bound does not require the mesh \(a_j\) to be monotone or regular.

In fact let \(0\le t_i\le1\) be deterministic and \(H_t(n)=\sum_{3\le i\le n}t_i a_i/\log i\). With \(t_j/\log j\le1/\log i\) for \(j>i\), (2)–(3) give
\[
 \operatorname{Var}\!\left(\sum_{3\le i\le n}\frac{t_i{\bf1}_{C_i}}{\log i}\right)
 \le H_t(n)+C\sum_{3\le i\le n}\frac{t_i a_i(1+\log D(i))}{(\log i)^2}
 \le C'(1+H_t(n)). \tag{4}
\]
For the last inequality, if \(D(i)\le i^2\) absorb \(1+\log D(i)\) into \(C\log i\); if \(D(i)>i^2\), the decreasing function \((1+\log x)/x\) is bounded by \((1+2\log i)/i^2\), giving a summable deterministic error. If \(H_t(n)\to\infty\), take the first index at which \(H_t\) crosses \(k^2\), so its value is \(k^2+O(1)\). Chebyshev and Borel–Cantelli give convergence to 1 after normalization by \(H_t\) along this subsequence; both sums are nondecreasing and successive normalization ratios tend to 1, giving it along all indices. Taking \(t_i=1\) proves (1).

## 2. Reverse marking and strong cutpoints

The ordinary cut event \(C_i\) is measurable in the future segment sigma-field \(\mathcal F_{i+1}=\sigma(Q_j:j>i)\). If \(B_i\) is an event on \(Q_i\) alone with probability \(t_i\), then \(E_i=C_i\cap B_i\) has conditional probability \(A_i=t_i{\bf1}_{C_i}\) given \(\mathcal F_{i+1}\). The variables \({\bf1}_{E_i}-A_i\) are pairwise orthogonal, since the variable at any higher index is \(\mathcal F_{i+1}\)-measurable. Their individual second moments are at most \(t_i a_i\). Consequently the variance of the weighted sum of \({\bf1}_{E_i}\) with weights \(1/\log i\) is \(O(1+H_t(n))\) by (4) and the elementary variance bound for a sum of two random variables. Its expectation is \(H_t(n)\). The same subsequence proof gives the weighted strong law for these marked counts whenever \(H_t\to\infty\). For \(S_i\), the mark is that \(Q_i\) is a single right step, so \(t_i=p_i\).

For equivalence independently of \(H\), the reverse conditional Borel–Cantelli argument gives almost surely \(\{E_i\ {\rm i.o.}\}=\{\sum_iA_i=\infty\}\). For the nontrivial direction let \(c_0=1-e^{-1}\) and iterate conditional expectations in any finite interval \([m,n]\), first at \(\mathcal F_{m+1}\):
\[
 \mathbb E\exp\!\left(-\sum_{i=m}^n{\bf1}_{E_i}+c_0\sum_{i=m}^n A_i\right)\le1
\]
by \(e^{c_0 A_i}(1-c_0 A_i)\le1\). The event that there are no successes after \(m\) but \(\sum_iA_i=\infty\) forces the bounded-interval exponent eventually to exceed every fixed threshold; the exponential bound and then a union over \(m\) exclude it. The analogous estimate with signs reversed and compensator \(e-1\) excludes infinitely many successes with finite total hazard. In particular \(p_i\) bounded below makes \(\sum_i p_i{\bf1}_{C_i}=\infty\) exactly on infinitely many ordinary cuts, proving Conjecture 1.1 in the original range.

## 3. Convergent half under a one-sided drift bound

For the original outward case the following is the last-cut argument of Csáki–Földes–Révész §3. It also works under the slightly weaker lower bound \(p_i\ge1/2-A/i\). Let \(B_k\) be the event of at least one cutpoint in \(I_k=[2^k,2^{k+1})\cap\mathbb Z\), and \(J_k=[2^{k-1},2^{k+1})\cap\mathbb Z\). Conditional on the value \(r\) of the last cut in \(I_k\), the first-hit segments through \(Q_r\) remain independent with their original laws, because that event is measured by \(Q_j,j>r\). Hence for \(r-2^{k-1}\le i<r\) the conditional probability of a cut is \(1/D(i,r+1)\). If \(p_u\ge1/2-A/u\) eventually then \(\rho_u\le1+C_A/u\), so for \(i\) and \(r\) in these ranges every scale product from \(i+1\) to a point at most \(r\) is bounded by a constant depending only on \(A\), as \(r/i\le4\). Thus \(D(i,r+1)\le C_A(r+1-i)\). Summing those earlier-cut probabilities shows \(\mathbb E[\#\{\text{cuts in }J_k\}\mid B_k]\ge c_A k\). Unconditionally this count has expectation \(\sum_{i\in J_k}a_i\). Therefore \(\mathbb P(B_k)\le C_A k^{-1}\sum_{i\in J_k}a_i\), summable if \(H(\infty)<\infty\) by bounded overlap and \(\log i\asymp k\) in \(J_k\). Borel–Cantelli completes the exact test.

## 4. Monotonicity of entire cutpoint sets, and hence of strong runs

The [Földes author-hosted version, §5(1), PDF p. 15](https://www.math.csi.cuny.edu/~foldes/pdf/%20Cutpoints.pdf#page=15) also asks whether making an outward walk quicker makes its strong-cutpoint runs longer. Here is a pathwise stochastic comparison, without a requirement of infinitely many cuts. Given two transient models with \(p_i^{\rm fast}\ge p_i^{\rm slow}\), couple each pair of first-hit segments \(Q_i^{\rm fast},Q_i^{\rm slow}\) using common uniforms starting from \(i\), with these couplings independent in \(i\). Up to the fast path's hit of \(i+1\) the paths are ordered: at equality the order follows from the per-site probability comparison, and at inequality their positions have the same parity and differ by at least two, so simultaneous nearest-neighbor steps cannot reverse them. Thus the fast path hits \(i+1\) no later and its stopped minimum is at least the slow path's minimum. The same conclusion for all relevant threshold tests is valid if the comparison holds only above a fixed site, by stopping the comparison upon hitting the tested threshold before \(i+1\). Ordinary cut membership is increasing in these segment minima. So is strong cut membership: in addition to the ordinary cut test at \(i\) it requires that the minimum of \(Q_i\) equal \(i\), which is precisely its immediate right step. Concatenation gives the correct marginal paths. Under this coupling both random sets for the slow walk are included in those for the fast one (at all sufficiently high sites in the eventual comparison case). In particular all location-based longest strong-run statistics are stochastically ordered. This does not claim that their asymptotic leading exponents must differ strictly.
