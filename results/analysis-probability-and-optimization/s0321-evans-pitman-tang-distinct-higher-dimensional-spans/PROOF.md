# Distinct return lengths of centered planar lattice walks

Research draft, 17 December 2026; independently proof-checked. The finite-covariance extension uses the same bounds with the local CLT and Chebyshev’s inequality. Finite-second-moment revision to the independently checked finite-support baseline (22:26:35 UTC); changes are confined to the hypotheses and the LLT and suffix estimates in §2. Critical-dimensional companion to the transient-walk span theorem. The count theorem and local law have different normalizations; the local limiting density has infinite total mass.

## 1. Exact statements

Let \(\xi_1,\xi_2,\ldots\) be iid on \(\mathbb Z^2\), with mean zero and finite, positive-definite covariance \(\Sigma\). Write \(E\) for their support (not assumed finite). Put \(S_k=\sum_{j\le k}\xi_j\) and
\[
 A_N=\{0\le q\le N:S_{k+q}=S_k\text{ for some }0\le k\le N-q\}.
\]
With \(\Lambda=\operatorname{span}_{\mathbb Z}(E-E)\) and \(a\in E\), let \(p\) be the order of \(a+\Lambda\) in \(\mathbb Z^2/\Lambda\). It does not depend on \(a\), and only multiples of \(p\) can belong to \(A_N\). Indeed all increments lie in \(a+\Lambda\). Positive definite covariance implies the affine span of \(E\) is \(\mathbb R^2\), so \(\Lambda\) has rank two and finite index; in particular \(p<\infty\). Write \(W_N=N/\log N\).

**Theorem.**
1. For each fixed \(\varepsilon>0\), along admissible \(q\to\infty\) with \(q\le (1-\varepsilon)N\),
\[
 \mathbb P(q\in A_N)=(1+o(1))\left[1-\exp\!\left(-\frac{2(N-q)}{q\log q}\right)\right].
 \tag{1}
\]
In particular, if \(q_N/W_N\to u\in(0,\infty)\) and \(p\mid q_N\), the limiting probability is \(1-e^{-2/u}\). For finitely many such lengths with distinct positive limits, their occurrence indicators are asymptotically independent. Consequently the measures \(W_N^{-1}\sum_{q\in A_N}\delta_{q/W_N}\) converge vaguely in probability to \(p^{-1}(1-e^{-2/u})\,du\); the integrals of continuous compactly supported tests converge in \(L^1\) (indeed \(L^2\)).
2. The total count has the different leading scale
\[
 \frac{|A_N|}{N\log\log N/\log N}\ \longrightarrow\ \frac{2}{p}
 \qquad\text{in }L^1.
 \tag{2}
\]
In particular simple symmetric nearest-neighbor walk on \(\mathbb Z^2\) has \(p=2\), with count constant \(1\) and local density \(\tfrac12(1-e^{-2/u})\). A bounded-size lag \(q\) is not covered by (1); at fixed \(q\) with positive return probability it occurs with probability tending to one by disjoint windows.

Evans–Pitman–Tang, [*The spans in Brownian motion*, §3, Open Problem 3.11, printed p.1122](https://www.columbia.edu/~wt2319/Spans.pdf#page=15), ask for the distribution of the number of distinct spans after defining their discrete walk in the one-dimensional section. This is a critical planar analogue (leading count and local distribution), not their original one-dimensional law. The [Ertaş–Kantor largest-loop paper](https://arxiv.org/abs/cond-mat/9609085) concerns the maximum span, not the distinct count. Primary searches for planar distinct return lengths/loop-length support, plus direct code searches for the problem and authors in the Davis benchmark default branch, did not locate this exact theorem. This is not priority certification.

## 2. Lattice constants and the long-cutoff marker

Let \(P_m(x)=\mathbb P(S_m=x)\). The elementary uniform lattice LLT gives \(\sup_x P_m(x)\le C/(m+1)\) and
\[
 P_m(x)=\frac{c}{m}\exp\!\left(-\frac{x^\top\Sigma^{-1}x}{2m}\right)+o(1/m)
 \quad(x\in ma+\Lambda),\qquad c=\frac{\operatorname{covol}(\Lambda)}{2\pi\sqrt{\det\Sigma}},
 \tag{3}
\]
uniformly in the coset. To see the normalization, in lattice coordinates of \(\Lambda\) the law of \(\xi-a\) contains \(0\) and its support generates the lattice, so its characteristic function has modulus strictly less than one off zero on the dual torus. In a neighborhood of zero, after its mean phase is removed, it is \(1-\tfrac12 t^\top C t+o(|t|^2)\) with the transformed covariance \(C\), using only finite second moments. Positive definiteness also gives the local Gaussian domination \(e^{-c_1|t|^2}\) of the characteristic-function modulus. Rescaling by \(t/\sqrt m\) in Fourier inversion gives the Gaussian term and integrable uniform domination; the extra Fourier phase for the target has modulus one, giving uniform absolute error. Untransforming gives the covolume in (3). Outside the coset probabilities are zero.

For two independent copies of the increments, \(Z\) the difference walk has step law on \(\Lambda\), with \(0\) in its support, generating \(\Lambda\), and covariance \(2\Sigma\). Hence \(\mathbb P(Z_j=0)\sim c/(2j)\). Define
\[
 \theta_b=\mathbb P(Z_j\ne0\text{ for all }1\le j\le b).
\]
The last-visit renewal identity \(1=\sum_{j=0}^m\mathbb P(Z_j=0)\theta_{m-j}\) gives \(\theta_b\sim2/(c\log b)\): with \(m=b\) it gives the upper bound \(\theta_b\le[\sum_{j\le b}\mathbb P(Z_j=0)]^{-1}\). With \(m=\lceil b\log b\rceil\), the summands \(j>m-b\) total \(O(1/\log b)\), and the others total at most \(\theta_b\sum_{j\le m-b}\mathbb P(Z_j=0)\). This proves the corresponding lower bound.

For large admissible \(q\), set \(K_q=\lfloor q/(\log q)^4\rfloor\). For \(K_q\le k\le N-q\) use the full markers
\[
 X_k^q=\mathbf1_{\{S_{k+q}=S_k\}},\quad
 Y_k^q=X_k^q\prod_{j=1}^{K_q}(1-X_{k-j}^q),\quad
 M_q=\sum_{k=K_q}^{N-q}Y_k^q,\quad n_q=(N-q-K_q+1)_+ .
\]
Here \(X_k^q\) is also defined for \(0\le k<K_q\). If \(q\) occurs but \(M_q=0\), the first occurrence started at \(k<K_q\). Thus
\[
 0\le\mathbb P(q\in A_N)-\mathbb P(M_q>0)\le K_q P_q(0)=O((\log q)^{-4}).
 \tag{4}
\]
This remains an upper bound even when there are no full starts.

Uniformly for every full start,
\[
 \mathbb E Y_k^q=(1+o(1))P_q(0)\theta_{K_q}
               =\frac{2+o(1)}{q\log q}.
 \tag{5}
\]
Indeed conditional on \(X_k^q=1\), give the final \(K_q\) increments of its bridge, in reverse order, their usual iid law reweighted by \(P_{q-K_q}(-v)/P_q(0)\), where \(v\) is their sum. The preceding \(K_q\) increments (before \(k\), also read backward) stay independent and iid. The reweighting is uniformly bounded by (3), and is \(1+o(1)\) uniformly on \(|v|\le\sqrt q/\log q\), because \(K_q=o(q)\), \(v=o(\sqrt q)\), and \(-v\) is in the required coset: \(v\in K_q a+\Lambda\) and \(qa\in\Lambda\). For the iid suffix, the zero mean and finite covariance give by Chebyshev \(\mathbb P(|v|>\sqrt q/\log q)\le (\operatorname{tr}\Sigma)K_q(\log q)^2/q=O((\log q)^{-2})=o(\theta_{K_q})\). The event tested by the marker compares equal entering and departing partial sums, in reversed order, for \(j\le K_q\). Its probability under the unweighted law is exactly \(\theta_{K_q}\). This proves the relative estimate (5), not merely a small unconditional bridge error.

## 3. Two-marker estimates with independent short survival factors

Each full marker has increment support contained in \((k-K_q,k+q]\), with integer sites in the interval. Two markers whose support intervals do not overlap are independent; a given marker is jointly independent of all outside its dependency neighborhood. All bounds below concern pairs of distinct markers. We use \(C\) for constants depending on the fixed increment law.

The key local operation uses an integer \(\ell\le\min(K_q,K_r)\). The two \(\ell\)-blocks \((k-\ell,k]\), \((k+q-\ell,k+q]\) support the short survival test at \(k\). Indeed whenever \(X_k^q=1\), the equality \(X_{k-j}^q=1\), \(j\le\ell\), is equivalent to equality of the corresponding last \(j\)-increment sums in those two blocks. Similarly there are two blocks before the other start \(l\) and right endpoint \(l+r\). If all four blocks are pairwise disjoint, the **two short survival events**, defined as inequalities of the block sums even without conditioning on any return, are independent and their joint probability is \(\theta_\ell^2\). The joint marker event implies both short survival events and both underlying returns.

Let \(m\) be the overlap length of the two underlying return windows \((k,k+q]\), \((l,l+r]\). Their first-only, common, and second-only parts have lengths \(q-m,m,r-m\); the coefficient columns in the two return equations are \((1,0),(1,1),(0,1)\), respectively. Such a part can be disconnected, but sums on disjoint parts are independent and a part's law depends only on its number of increments. If we condition on the four short blocks, each part loses at most \(4\ell\) sites, and the remaining sums are still independent. Choosing any two distinct columns and conditioning on the third sum prescribes both chosen sums. The two heat-kernel upper bounds in (3) therefore multiply. This proves any bounds of that kind after the removal of up to \(4\ell\) per part, with the additional factor \(\theta_\ell^2\) for the joint marker probability by integrating the short survival events in the **unconditioned** block variables. With no short-block conditioning one has the raw return bound with the original part lengths and no survival factor, allowing also zero parts by heat bound \(C/(m+1)\). These estimates do not suppose bridge and survival independent.

**Same length.** For \(q=r\), take \(\ell=\ell_q=\lfloor q/(\log q)^8\rfloor\). A pair whose positive start displacement \(h\le K_q\) is impossible: the later full marker forbids the earlier return. At \(h>K_q\) the four short blocks are disjoint unless \(|h-q|<\ell\) (using a nonstrict endpoint exclusion instead changes nothing). If \(K_q<h\le q/2\), choose the common column (length \(q-h\)) and either exclusive column (length \(h\)); after conditioning the lengths are still comparable to \(q,h\), so the bound is \(C\theta_{\ell_q}^2/(qh)\). For \(h>q/2\), choose the two exclusive columns, of length \(\min(h,q)\), giving \(C\theta_{\ell_q}^2/q^2\) except for the \(O(\ell_q)\) bad shifts. For those shifts the raw bound \(C/q^2\) still holds. The neighborhood ends at \(h\le q+K_q\); summing over the at most \(n_q\) valid first starts per shift and counting both orders gives
\[
 B_2(q):=\sum_{\text{distinct same-type neighbors}}\mathbb E(Y_k^qY_l^q)
 \le C\frac{n_q}{q}\left[\theta_{\ell_q}^2(1+\log(q/K_q))+\frac{\ell_q}{q}\right]
 \le C\frac{n_q}{q}\frac{1+\log\log q}{(\log q)^2}.
 \tag{6}
\]

**Different lengths.** Suppose \(r>q\), put \(\delta=r-q>0\), and use a common \(\ell=o(q)\). The overlapping marker supports have possible shifts \(h=l-k\) in an interval of length \(O(q+r)\). If the underlying overlap \(m\le q/2\), choose the two exclusive columns, their lengths then at least \(q/2,r/2\). If \(m>q/2\), choose the common and second-only columns with lengths \(m\ge q/2\) and \(\delta+u\), where \(u=q-m\). Consequently:
\[
 \sum_{\text{neighbor shifts }h}\mathbb P(X_k^q=X_{k+h}^r=1)
 \le \frac{C}{q}\bigl[1+\log(1+q/\delta)\bigr].
 \tag{7}
\]
Indeed low-overlap shifts contribute \(O((q+r)/(qr))=O(1/q)\); \(u=0\) means the shorter window is contained in the longer, at most \(\delta+1\) shifts each bounded by \(C/(q\delta)\); and for each integer \(u\ge1\) in the high-overlap range there are at most two lateral shifts, giving the harmonic sum up to \(q/2\). This includes disjoint underlying windows whose enlarged marker supports overlap. The bound may be applied to the possible relative shifts; any extra allowed starts only increase the bound.

If \(\delta\ge8\ell\), the same two chosen parts are long enough to retain at least half their sizes after conditioning. Except for \(O(\ell)\) shifts, the four short blocks are disjoint (exclude distance less than \(\ell\) between cross-window endpoints, i.e. shifts near \(0,q,-r,q-r\)). The sum over good shifts of joint marker probabilities satisfies (7) with the extra factor \(\theta_\ell^2\). For the bad \(O(\ell)\) shifts with \(\delta\ge8\ell\), even individually the raw bound is at most \(C/(q\delta)\) in either overlap range, so their sum is \(O(\ell/(q\delta))\). For \(\delta<8\ell\) we deliberately use the raw estimate (7) for all shifts; there is no conditional rank assumption in that regime.

## 4. One-lag law and local independence

Write \(\lambda_q=\mathbb E M_q\). For \(q\to\infty,\ p\mid q,\ q\le(1-\varepsilon)N\), (5) gives
\(\lambda_q=(1+o(1))\,2(N-q)/(q\log q)\) since \(K_q=o(q)\). Use [Arratia–Goldstein–Gordon, Theorem 1](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf#page=3) for the dependency neighborhoods of the full markers. It has \(b_3=0\), void error at most \((1\wedge\lambda_q^{-1})(b_1+b_2)\). Here \(b_1\le C n_q(q+K_q)/(q\log q)^2=o(\lambda_q)\) by (5); \(b_2=B_2(q)=o(\lambda_q)\) by (6). Hence the void approximation has absolute error \(o(\min(1,\lambda_q))\), and the early starts (4) do too, since \(\lambda_q\ge c_\varepsilon/\log q\). Replacing \(\lambda_q\) by its asymptotic preserves the relative occurrence probability even when this mean tends to zero or infinity. This proves (1); e.g., admissible \(q/N\to v\in(0,1)\) gives \(\log N\,\mathbb P(q\in A_N)\to2(1-v)/v\).

For finitely many admissible length sequences at distinct positive multiples of \(W_N\), combine any subset of their marker families. Every marker mean is \(O(1/N)\), neighborhoods have \(O(W_N)\) elements, and \(b_1=o(1)\). Same-type \(b_2=o(1)\) by (6); for different types \(\delta\ge cW_N\), and with common \(\ell=\lfloor W_N/(\log N)^8\rfloor\) the different-type good contributions by (7) total \(O(N\theta_\ell^2/W_N)=O(1/\log N)\) per pair of types. The bad contributions total \(O(N\ell/W_N^2)=o(1)\). AGG and (4) give the product limiting joint void probabilities on every subset of types, and inclusion–exclusion gives independence of the occurrence indicators in the limit.

For the local-measure assertion fill width-\(p/W_N\) successive cells with the occurrence indicator of their left endpoint lag \(q/W_N\) for \(p\mid q\). On any compact interval away from zero the mean heights converge pointwise and the two-point covariances converge to zero off the diagonal, by the just-proved laws. Bounded convergence in the single and double integrals gives \(L^2\) convergence against a continuous test there. Moving the histogram mass to left endpoints by uniform continuity, and dividing by \(p\), gives the atomic normalization. There are at most \(aW_N/p+1\) admissible lags below \(aW_N\), so one lets \(a\downarrow0\) deterministically. This proves vague convergence in probability and the stated test convergence. It is not convergence in mass on the entire half-line.

## 5. Count on the logarithmically larger scale

Put \(a_N=N\log\log N/\log N\), and take the central band \(\mathcal B=\{q:p\mid q,\ Q\le q\le U\}\), where
\[
 Q=W_N\log\log N,\qquad U=N/\log\log N.
\]
Here \(n_q\sim N,\ \log q\sim\log N\) uniformly, and \(\log(U/Q)=\log\log N-2\log\log\log N\). With \(T_N=\sum_{q\in\mathcal B}M_q\), formula (5) yields
\[
 \mathbb E T_N\sim (2/p)a_N .
 \tag{8}
\]
The factor \(1/p\) is the spacing in \(\sum_{q\in\mathcal B}1/q\sim p^{-1}\log(U/Q)\). Also \(\sup_{\mathcal B}\lambda_q=O(1/\log\log N)=o(1)\).

**Weighted second moment of all band markers.** Take the common \(\ell=\lfloor Q/(\log N)^8\rfloor\), so \(\ell=o(K_q)\) throughout the band and \(\theta_\ell=O(1/\log N)\). In computing \(\operatorname{Var}T_N\), nonneighboring covariance terms are zero and each neighboring covariance is bounded above by the joint probability; the diagonal variance terms sum to at most \(\mathbb E T_N\). Same-type terms sum to \(o(a_N)\) using (6) and \(\sum_{\mathcal B}1/q=O(\log\log N)\). For different types, allow \(N+1\) choices of the first start for every shift. Applying (7) with its survival factor on good shifts, their combined contribution is at most
\[
 C N\theta_\ell^2\sum_{Q\le q<r\le U}\frac{1+\log(1+q/(r-q))}{q}
 \le C N U(\log N)^{-2}(1+\log(U/Q))=o(a_N^2).
\]
To check the sum, for fixed \(q\) dominate \(\sum_{\delta\le U-q}\log(1+q/\delta)\) by \(\sum_{\delta\le U}\log(2U/\delta)=O(U)\); then sum \(1/q\) over the band. We have harmlessly ignored the admissible spacing in all upper bounds. For bad shifts with \(\delta\ge8\ell\), sum the raw bound \(C\ell/(q\delta)\) per pair of lengths. For all pairs with \(\delta<8\ell\), use (7) in full and the crude \(\log(1+q/\delta)\le C\log N\). The two discarded ranges contribute in total at most
\[
 C N\ell\log N(1+\log(U/Q))=o(a_N^2).
\]
This proves \(\operatorname{Var}T_N=o(a_N^2)\), covering different lengths with arbitrarily close scaled values as well as actual window containment.

**Erase multiplicities and the tails.** By nonneighbor independence and (6),
\(\mathbb E[M_q(M_q-1)]\le\lambda_q^2+B_2(q)\). Summing on the band gives \(o(a_N)\) by the maximum \(\lambda_q=o(1)\), (8), and the same-type bound. Hence replacing \(M_q\) by its indicator of positivity costs \(o(a_N)\) in \(L^1\). Replacing that indicator by \(1_{\{q\in A_N\}}\) costs at most \(\sum_{\mathcal B}K_qP_q(0)=O(N/(\log N)^4)=o(a_N)\) in \(L^1\). Finally the lags below \(W_N\) contribute only \(O(W_N)=o(a_N)\) deterministically. For every admissible \(W_N\le q\le N\), uniformly (4)–(5) give
\[
 \mathbb P(q\in A_N)\le \lambda_q+K_qP_q(0)
     \le C W_N/q + C(\log N)^{-4},
\]
even if \(n_q=0\). Summing on \(W_N\le q<Q\) and \(U<q\le N\) gives
\(O(W_N[1+\log\log\log N]+N/(\log N)^4)=o(a_N)\).
Thus the full count differs from \(T_N\) by \(o(a_N)\) in \(L^1\). Its \(L^1\) law follows from (8) and the variance bound for \(T_N\). No variance asymptotic or second-moment assertion for the full count is needed.
