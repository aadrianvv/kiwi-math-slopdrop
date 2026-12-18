# The exact \(n^{2/5}\) threshold for counting increasing subsequences

Research manuscript. Independently checked internally; not externally refereed.

## 1. Exact result and prior

For \(1\le k\le n\) let \(Z_{n,k}\) be the number of increasing subsequences of length \(k\) in a uniform random permutation of \([n]\); let \(P_n\) be that uniform law. Let \(Q_{n,k}\) be Pinsky's planted law: choose independent uniform \(k\)-subsets \(I=\{I_1<\dots<I_k\}\) and \(J=\{J_1<\dots<J_k\}\) of \([n]\), pair \(I_j\) with \(J_j\), and give the complements an independent uniform bijection conditional on \(I,J\). Then for every sequence \(1\le k=k_n\le n\),
\[
\frac{Z_{n,k}}{\mathbb E_{P_n}Z_{n,k}}\longrightarrow1\text{ in }P_n\text{-probability}
\quad\Longleftrightarrow\quad d_{\mathrm{TV}}(Q_{n,k},P_n)\longrightarrow0
\quad\Longleftrightarrow\quad k=o(n^{2/5}). \tag{1}
\]
If \(k/n^{2/5}\longrightarrow\infty\), the total variation distance tends to one, and the normalized count tends to zero in \(P_n\)-probability. If \(0<a\le k/n^{2/5}\le b<\infty\) eventually, the distance stays bounded away from both zero and one. No exact critical-window distribution or distance limit is claimed.

Pinsky [Random Structures Algorithms 29 (2006), arXiv:math/0407353v2, p. 5](https://arxiv.org/pdf/math/0407353v2#page=6) literally poses the question of the critical exponent; his Theorem 1 and Proposition 1 already give sufficiency of \(k=o(n^{2/5})\), the likelihood/total-variation equivalence, and bounded normalized second moments on compact positive \(n^{2/5}\) ranges. His [Ann. Probab. 35 (2007), 758–772, Theorem 1](https://projecteuclid.org/journals/annals-of-probability/volume-35/issue-2/When-the-law-of-large-numbers-fails-for-increasing-subsequences/10.1214/009117906000000728.full) proves failure of the law of large numbers when \(\limsup k/n^{4/9}=\infty\), leaving the exponent between \(2/5\) and \(4/9\). [Hossein–Starr 2023, arXiv:2301.00125v3](https://arxiv.org/abs/2301.00125) develops the combinatorial second-moment generating function and recites these ranges. The new assertion is necessity at the exact threshold, with strong separation above it, by a statistic that only reads the permutation's ranks. Targeted exact-title, threshold and planting searches did not locate an earlier sharp detection proof.

## 2. Likelihood and finite permutation test

For a fixed permutation \(\pi\), there are exactly \(Z_{n,k}(\pi)\) choices of \(I,J\) whose forced matching agrees with it, one \(J\) for each increasing \(I\). Hence \(Q_{n,k}(\pi)=Z_{n,k}(\pi)/[\binom nk^2(n-k)!]\), and the likelihood ratio is
\[
L_{n,k}=\frac{dQ_{n,k}}{dP_n}=\frac{Z_{n,k}}{\binom nk/k!}.
\]
In particular \(d_{\mathrm{TV}}=\tfrac12\mathbb E_{P_n}|L_{n,k}-1|=1-\mathbb E_{P_n}\min(1,L_{n,k})\). Because the truncated variable \(\min(1,L_{n,k})\) is bounded and \(L_{n,k}\ge0\) has mean one, convergence to one in probability is equivalent to total variation tending to zero. Likewise total variation tending to one implies \(L_{n,k}\to0\) in probability. Throughout, the convention for total variation is its probability-event supremum, with maximum one.

Use the diagonal count
\[
T_h(\pi)=\sum_{i=1}^{n}\mathbf 1_{\{|i-\pi(i)|\le h\}},\qquad
A_{ij}=\mathbf 1_{\{|i-j|\le h\}},\quad M=\sum_{ij} A_{ij},\quad \mu=M/n .
\]
It has null mean \(\mu\) and null variance at most \(M/(n-1)=O(h+1)\). Indeed for a uniform permutation of \(m\ge2\) points and any real \(m\times m\) array \(B\), subtract row and column means and add the grand mean, giving \(B^\circ\) with zero row and column sums. The centered permutation sum is \(\sum_i B^\circ_{i,\pi(i)}\). Its variance is \(\sum_{ij}|B^\circ_{ij}|^2/(m-1)\), because for \(i\ne i'\) the two images are uniform distinct columns and \(\sum_{i'\ne i,j'\ne j}B^\circ_{i'j'}=B^\circ_{ij}\). Orthogonal double centering does not increase the squared norm. Apply this to \(A\), whose squared norm equals \(M\le n(2h+1)\).

Under \(Q_{n,k}\), write \(T_h=D_h+U_h\), where \(D_h=\#\{j:|I_j-J_j|\le h\}\) comes from the forced points and \(U_h\) from the complement. Conditional on \(I,J\), the latter is a uniform permutation sum of the subarray of \(A\) on the unused rows and columns. For \(k\le n/2\) and \(n\ge4\), its conditional variance is \(O(h+1)\) uniformly, as \(m=n-k\) and the subarray squared norm is at most \(n(2h+1)\). Its conditional mean is \(M'/(n-k)\), with \(M'\) the subarray sum. Since deleting \(k\) rows and \(k\) columns removes at most \(2k(2h+1)\) ones,
\[
\left|\mathbb E[U_h\mid I,J]-\mu\right|\le\frac{3k(2h+1)}{n-k}
      =O(k(h+1)/n). \tag{2}
\]
No conditional independence between the plant and conditional mean is being assumed.

For each \(j\), the variance of \(I_j\) is at most \(n^2/(2k)\). To see it, realize \(I_j\) as the rank among \(n\) independent uniform values of the \(j\)-th order statistic \(V_j\) of a fixed \(k\) of them. Conditional on \(V_j\), \(I_j=j+\operatorname{Bin}(n-k,V_j)\). Hence \(\operatorname{Var}(I_j)\le(n-k)/4+(n-k)^2/[4(k+2)]\) by the beta order-statistic variance. This is at most \(n^2/(2k)\). The same holds independently for \(J_j\), with identical mean. With \(h=\lceil Cn/\sqrt{k}\rceil\), Chebyshev's inequality consequently yields
\[
\mathbb E_{Q_{n,k}}[k-D_h]\le k/C^2. \tag{3}
\]
We use this estimate only when \(k\to\infty\) and \(C/\sqrt k\to0\), so that \(h<n\) eventually.

## 3. Critical distinction and strong detection

If \(k\ge a n^{2/5}\) for any \(a>0\) and \(k\le n/2\), choose fixed \(C=4\). Equations (2)–(3) give \(\mathbb E_Q(T_h-\mu)\ge k/2\) eventually, whereas \(\mathbb E_P(T_h-\mu)=0\). Both \(Q\) and \(P\) have uniformly bounded second moments of \((T_h-\mu)/k\) along these indices: \(D_h\le k\), (2) gives a mean deviation \(o(k)\), and \((h+1)/k^2=O(n/k^{5/2}+1/k^2)=O_a(1)\). Under a maximal coupling of the permutations, the two copies of this statistic agree except on an event of probability \(d_{\mathrm{TV}}\). Cauchy–Schwarz then bounds the expectation difference by the sum of their \(L^2\) norms times \(\sqrt{d_{\mathrm{TV}}}\). Thus \(d_{\mathrm{TV}}\) has a positive lower bound depending on \(a\). This detects the critical scale without inferring anything from variance growth of \(Z_{n,k}\) alone. In a compact positive critical range Pinsky's Theorem 1(ii) gives \(\mathbb E_{P_n}L_{n,k}^2\le C_b\) (or a uniform constant depending on \(a,b\)). Paley–Zygmund gives \(\mathbb E\min(1,L_{n,k})\ge\tfrac12P(L_{n,k}\ge1/2)\ge1/(8C_b)\), proving the asserted bound away from perfect separation.

For \(k/n^{2/5}\to\infty\), choose \(C=C_n\to\infty\) sufficiently slowly that \(C/\sqrt k\to0\) and \(nC/k^{5/2}\to0\), for instance the square root of \(\min(\sqrt k,k^{5/2}/n)\). Then \(D_h/k\to1\) under \(Q\) by Markov applied to (3), while \(h+1=o(k^2)\) and \(h/n=o(1)\). On indices \(k\le n/2\), (2) and the conditional variance bound give \(U_h=\mu+o_{Q}(k)\); also \(T_h=\mu+o_{P}(k)\) by the null variance bound. Thus the event \(T_h>\mu+k/2\) has probability tending to one under \(Q\) and zero under \(P\). If instead \(k>n/2\), the nonnegative background cannot reduce \(D_h\); the null mean \(\mu=O(h+1)=o(k)\), so the same event has the same separation (null variance still \(o(k^2)\)). This includes \(k=n\), where there is no background at all.

Finally if \(k\) is not \(o(n^{2/5})\), pass to a subsequence with \(k\ge a n^{2/5}\). The fixed-\(C\) test gives positive separation on every such index with \(k\le n/2\), and the strong separation argument applies along any remaining indices \(k>n/2\) since their \(k/n^{2/5}\to\infty\). Conversely Pinsky's 2006 theorem gives vanishing distance for \(k=o(n^{2/5})\). This completes (1) and all the stated regimes.
