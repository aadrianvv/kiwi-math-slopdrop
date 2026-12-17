# Subcritical extremal investor: stationary increments, growth and a Brownian limit

The setting is the one-dimensional extremal investor of [Angel–Benjamini–Virág, *Random Walks that Avoid Their Past Convex Hull*, ECP 8 (2003), §3, printed pp. 9–10](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/1065/1065-3495-1-PB.pdf#page=4), not the planar rancher. Let ξ₁,ξ₂,… be i.i.d. N(0,1), Y₁=ξ₁, X₀=0, X_n=Σ_{i=1}^nY_i, and
\[
Y_{n+1}=\xi_{n+1}+\alpha\Phi_n(Y_1,\ldots,Y_n),\quad
\Phi_n(y)=\frac12\left(\max_{1\le k\le n}\frac1k\sum_{i=n-k+1}^n y_i+
                            \min_{1\le k\le n}\frac1k\sum_{i=n-k+1}^n y_i\right).
\]
Write \(W_N=\max_{0\le m\le N}|X_m-(m/N)X_N|\), precisely the investor width in that source. Their text discusses numerically \(X_n/n\to0\) for α<1 and poses the 3/4 conjecture at α=1. The latter is not claimed here. Searches on the exact model phrase found the original discussion but no prior subcritical invariance theorem.

**Theorem.**
1. For every 0≤α<1 the increment equation with the whole infinite past has a unique causal stationary solution in \(L^p\) for every \(p>1/(1-\alpha)\), and the finite-start path coupled to it on common innovations has vanishing Cesàro \(p\)-power increment discrepancy almost surely. In particular \(X_n/n\to0\) a.s.
2. For 0≤α<1 and each ε>0, \(|X_N|+W_N=O(N^{\max(1/2,\alpha)+\varepsilon})\) a.s. For all α≥0, \(\mathbb P(W_N\le r)\le Cr/\sqrt N\) for N≥2. Thus \(W_N=N^{1/2+o_{\mathbb P}(1)}\) for every \(0≤\alpha≤1/2\).
3. If \(0≤\alpha<1/2\), the polygonal interpolation of \(X_{\lfloor Nt\rfloor}/\sqrt N\) converges in law in \(C[0,1]\) to \(\sigma_\alpha B(t)\), where \(B\) is standard Brownian motion and
\[
\sigma_\alpha^2=\operatorname{Var}\widetilde Y_0+
              2\sum_{j\ge1}\operatorname{Cov}(\widetilde Y_0,\widetilde Y_j)\in[1,\infty).
\]
Here \(\widetilde Y\) is the stationary increment process. In particular \(W_N/\sqrt N\) converges to \(\sigma_\alpha\sup_{0\le t\le1}|B(t)-tB(1)|\).

## 1. The suffix maximal bound

For a nonnegative sequence d on Z, let Md(j) be the largest average over all blocks ending immediately before j. The one-sided maximal inequality is
\[
 \|Md\|_{\ell^p}\le C_p\|d\|_{\ell^p},\qquad C_p=\frac{p}{p-1},\quad p>1. \tag{1}
\]
For a direct proof, shift to blocks ending *at* j. For finite-support d and λ>0 let E be the set where the maximal average exceeds λ. For each integer component [a,b] of E sweep backwards from b, choosing a suffix averaging more than λ at the last uncovered point. If the chosen block extends before a, trim at a: its discarded initial part ends at a−1, outside E, and thus averaged at most λ. This constructs disjoint blocks partitioning the component with average >λ. Therefore \(\lambda |E|\le\sum_{j\in E}d(j)\). Integrate \(p\lambda^{p-2}\,d\lambda\) and apply Hölder to get (1). Monotone truncation gives general d. The identical constant holds for the maximal averages along the backward iterates of a measure-preserving transformation on a probability space: first truncate the averaging horizon to K, apply (1) to d(j)=|f(\theta^j\omega)| on a finite interval, restrict the output to indices whose K past samples remain in the interval, integrate, send interval size to infinity, then let K↑∞.

Any change of increments has
\[
|\Phi_{n-1}(y)-\Phi_{n-1}(z)|\le M(|y-z|)(n),
\]
because both extreme averages change by at most the maximum absolute change of a suffix average. Padding the differences by zero before and after a finite path shows, for noise vectors ξ,η and finite-start outputs Y,Z and whenever \(\alpha C_p<1\),
\[
 \|Y-Z\|_{\ell^p[1,N]}
 \le (1-\alpha C_p)^{-1}\|\xi-\eta\|_{\ell^p[1,N]}. \tag{2}
\]
The zero-past startup \(Y_1=\xi_1\) is included. These bounds hold for every input, not just random paths.

On i.i.d. two-sided Gaussian innovations with shift θ, define \(T(f)=\xi_0+\alpha\Phi_\infty(f)\) for generators f in \(L^p\), where \(\Phi_\infty\) averages the sup and inf of \((k^{-1}\sum_{i=1}^k f\circ\theta^{-i})_{k\ge1}\). The ergodic version of (1) gives a contraction with constant α C_p whenever \(p>1/(1-\alpha)\). Picard iteration from zero gives a uniquely determined fixed point, causal since every iteration is measurable in present and past innovations. For differing admissible p the fixed points agree by inclusion on a probability space and uniqueness. The stationary process \(\widetilde Y_j=f\circ\theta^j\) is ergodic as a factor of the i.i.d. shift, and centered by the global odd symmetry.

If \(\widetilde Y\) and Y share innovations at positive indices, define R_k of a stationary history as half the sum of the differences between its sup and its k-truncated max, and its k-truncated min and its inf. Thus R_k≥0 is nonincreasing to zero, dominates the absolute midpoint-truncation error, and is bounded by twice the backward maximal average of |\widetilde Y|. The error at time i≥2 of truncating the stationary past is bounded by \(R_{i-1}\circ\theta^i\). At i=1 keep the finite random initial discrepancy separately. Applying (1) as for (2),
\[
 \|Y-\widetilde Y\|_{\ell^p[1,N]}
 \le(1-\alpha C_p)^{-1}\left(|Y_1-\widetilde Y_1|+
                  \alpha\left(\sum_{i=2}^{N}(R_{i-1}\circ\theta^i)^p\right)^{1/p}\right).
 \tag{3}
\]
For fixed K, the summands for i>K are bounded by \(R_K^p\circ\theta^i\), whose Cesàro mean tends to E R_K^p by ergodicity. Let K↑∞ using dominated convergence. Dividing (3) by \(N^{1/p}\) gives the almost-sure Cesàro increment discrepancy. The stationary mean is zero and the ergodic theorem plus Hölder gives \(X_n/n\to0\) for the original system.

## 2. Width exponent bounds

By (2), for p≥2 and α C_p<1, every X_N and every bridge coordinate \(X_m-(m/N)X_N\) as a function of the N Gaussian inputs has Euclidean Lipschitz constant at most \(C_{\alpha,p}N^{1-1/p}\): its coefficient vector on the increments has entries of modulus at most one and \(\ell^{p/(p-1)}\) norm at most \(N^{1-1/p}\), and \(\|\xi-\eta\|_p\le\|\xi-\eta\|_2\). The means vanish by reflection of all noises. Choose p so that \(1-1/p\) is arbitrarily close from above to \(b=\max(1/2,\alpha)\) (p=2 itself can be used if α<1/2). Gaussian concentration and a union over at most N+1 bridge coordinates give a summable tail above \(N^{b+\varepsilon}\). This proves the stated almost-sure upper bounds.

For the lower bound fix \(m=\lfloor N/2\rfloor\). Condition on all past noises up to m and the orthogonal-coordinate deviations of the future block \(\xi_{m+1},\ldots,\xi_N\). Its remaining normalized common mode U is an independent standard normal. Increasing U by t>0 adds \(t/\sqrt{N-m}\) to every future innovation and leaves X_m fixed. By monotonicity of the drift for α≥0, each future increment increases by at least that amount. The bridge coordinate \(X_m-(m/N)X_N\) therefore decreases by at least \((m/N)\sqrt{N-m}\,t\ge c\sqrt N\,t\). The preimage of an interval of width 2r has length at most \(2r/(c\sqrt N)\) in U. Averaging the bounded conditional Gaussian density proves \(\mathbb P(W_N\le r)\le Cr/\sqrt N\). No stationarity is used in this step.

## 3. Functional CLT for α<1/2, including finite-start transfer

Fix α<1/2. We first record uniform stationary-window concentration. The stationary process can be approximated in L² at each position by finite-memory Picard iterates: first take finitely many iterations of T from zero, then approximate each T by T_K truncating to k≤K. For fixed iteration number, induct on it using the uniform contraction estimate and \(T_K(f)\to T(f)\) in L² for fixed f by dominated convergence with the ergodic maximal bound. These finite-memory iterates are nondecreasing functions of their Gaussian inputs and odd. Per Picard level, the \(\ell^2\) difference norm of two such entire output sequences differing on initially finitely many input coordinates increases to at most the input difference norm plus \(2\alpha\) times the previous level's norm. Each fixed finite-memory iterate has finite propagation of a finite-support perturbation, so (1) applies directly. By induction the Lipschitz constant is at most \(1/(1-2\alpha)\), uniformly in iteration count and memory.

Thus the sum of any k consecutive stationary increments is centered and has tails bounded by \(2\exp[-c_\alpha t^2/k]\), by the Gaussian concentration inequality for those finite approximants and passage to the limit. Stationary sequences are also positively associated: finite-memory iterates are coordinatewise nondecreasing functions of independent coordinates, and association is preserved in weak limits; these are the standard closure properties of [Esary–Proschan–Walkup (1967)](https://projecteuclid.org/journals/annals-of-mathematical-statistics/volume-38/issue-5/Association-of-Random-Variables-With-Applications/10.1214/aoms/1177698701.full). Their covariances \(\gamma(j)=\operatorname{Cov}(\widetilde Y_0,\widetilde Y_j)\) are nonnegative, and \(\gamma(0)\ge1\) because the drift is past-measurable and the new normal innovation independent. Uniform concentration implies \(\operatorname{Var}(\sum_{i=1}^k\widetilde Y_i)\le C_\alpha k\). The stationary variance identity and monotone convergence of weights \(1-j/k\) show \(\sum_{j\ge1}\gamma(j)<\infty\). The [Newman–Wright invariance principle for stationary associated sequences, Ann. Probab. 9 (1981), 671–675](https://doi.org/10.1214/aop/1176994374) now gives the functional CLT for the stationary increments, with the stated nonzero variance. Reversing the stationary sequence preserves the assumptions and the variance.

To transfer the CLT rather than just the LLN, write \(S_k^-=\sum_{i=1}^k\widetilde Y_{-i}\) in a fixed stationary past. By the reversed scalar CLT and ergodicity, almost surely \(\sup_k S_k^-=\infty\) and \(\inf_k S_k^-=-\infty\): either event is invariant under a one-index shift, and if the supremum were finite a.s. then \(\sup_k\mathbb P(S_k^->R)\) would tend to zero as R→∞, contradicting the nondegenerate centered CLT. Similarly for the infimum. In particular some suffix averages are positive and some negative, while all averages tend to zero by ergodicity. Thus the positive sup and negative inf are achieved at finite lengths, and R_k=0 for all sufficiently large k of this fixed history.

Here is a uniform tail bound on R_k. Each of the differences defining R_k is at most \(\sup_{j\ge k}|S_j^-|/j+|S_k^-|/k\), by comparing the truncated extremum to the last available average \(S_k^-/k\). For any q≥1, the uniform subgaussian block estimates imply
\[
 \left\|\max_{1\le j\le m}|S_j^-|\right\|_q\le C_{\alpha,q}\sqrt m.
\]
Indeed pad to the next dyadic length M, write each initial interval as a union of at most one dyadic interval of each length \(M2^{-r}\), and bound by the sum of maxima over the \(2^r\) intervals of that length. A union bound and the subgaussian tails bound the L^q norm of each such maximum by \(C_\alpha\sqrt{M2^{-r}}(\sqrt{r+1}+\sqrt q)\). Their sum is \(O_q(\sqrt m)\). A second dyadic division of j≥k now yields \(\|\sup_{j\ge k}|S_j^-|/j\|_q\le C_{\alpha,q}/\sqrt k\). Therefore \(\sqrt k R_k\) is bounded in every L^q and tends to zero a.s. (it is eventually identically zero), so \(\mathbb ER_k^p=o(k^{-p/2})\) for each finite p.

Choose an admissible \(1/(1-\alpha)<p<2\). In (3), stationarity gives \(\sum_{i=2}^N\mathbb ER_{i-1}^p=o(N^{1-p/2})\); the time-one discrepancy belongs to L^p. By Hölder for the sum over time and then Jensen for its expectation,
\[
 \mathbb E\sum_{i=1}^N|Y_i-\widetilde Y_i|
 \le N^{1-1/p}
       \left(\mathbb E\|Y-\widetilde Y\|_{\ell^p[1,N]}^p\right)^{1/p}
 =o(\sqrt N).
\]
Hence the uniform difference between the two interpolated paths after scaling by \(\sqrt N\) tends to zero in L^1. The stationary invariance principle transfers to the finite-start investor. The bridge functional is continuous in the uniform norm, giving the width limit. The strict α<1/2 restriction here is needed for an admissible p<2 and is not suppressed.