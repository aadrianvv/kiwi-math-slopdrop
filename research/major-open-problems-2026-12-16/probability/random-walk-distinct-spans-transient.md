# The distinct loop-length profile of transient simple random walks

17 December 2026. Research draft, independently proof-checked.

## 1. Statement and comparison to prior

Let \(S_0,\ldots,S_N\) be the simple symmetric nearest-neighbor walk on \(\mathbb Z^d\), \(d\ge3\) fixed. Let
\[
 A_N=\{q\in\{0,\ldots,N\}:S_{k+q}=S_k\text{ for some }0\le k\le N-q\}
\]
be the set of its distinct return lengths. Only even lengths are possible. Write
\[
 W_N=N^{2/d},\qquad
 G_d(0)=\sum_{m\ge0}\mathbb P(S_m=0),\qquad
 \kappa_d=\frac{2(d/(2\pi))^{d/2}}{G_d(0)} .
\]

**Theorem.** If \(q_N\) is even and \(q_N/W_N\to u\in(0,\infty)\), then
\[
 \mathbb P(q_N\in A_N)\ \longrightarrow\ 1-\exp(-\kappa_d u^{-d/2}).
 \tag{1}
\]
For finitely many such lengths with distinct positive limits, their indicators are asymptotically independent. In particular
\[
 \frac1{W_N}\sum_{q\in A_N}\delta_{q/W_N}
 \ \longrightarrow\ \frac12\left(1-e^{-\kappa_d u^{-d/2}}\right)\,du
 \tag{2}
\]
weakly in probability on \([0,\infty)\), with \(L^1\) convergence against every bounded continuous test function. Thus
\[
 \frac{|A_N|}{N^{2/d}}
 \ \longrightarrow\
 \frac12\,\kappa_d^{\,2/d}\Gamma(1-2/d)
 \quad\text{in }L^1.
 \tag{3}
\]
These are distinct lengths, not the total number of self-intersecting pairs of times, the range, or the greatest length.

Evans–Pitman–Tang's [Open Problem 3.11](https://www.columbia.edu/~wt2319/Spans.pdf#page=15) asks for the distribution of the number of distinct spans, in the section where \(A_N\) is defined for linear simple random walk. The result here is a sharp leading law for its higher-dimensional analogue, not a claim about finite-\(N\) laws or their original one-dimensional conjecture. Earlier work such as [Ertaş–Kantor, *Statistics of largest loops in a random walk*](https://arxiv.org/abs/cond-mat/9609085) concerns the longest length and does not give the distinct-length profile. Targeted searches for exact higher-dimensional return-length profiles, rather than range and intersections counted with multiplicity, did not locate this theorem; that is not proof of priority.

## 2. One length and the declumping constant

Put \(p_m(x)=\mathbb P(S_m=x)\). The simple-walk lattice local CLT (for example [Lawler–Limic, *Random Walk: A Modern Introduction*, §2.1](https://www.math.uchicago.edu/~lawler/srwbook.pdf)) gives
\[
 \sup_x p_m(x)\le C_d(m+1)^{-d/2},
 \qquad
 p_m(x)\sim 2(d/(2\pi))^{d/2}m^{-d/2}
\]
as \(m\to\infty\) for fixed \(x\) along the admissible parity \(m\equiv \sum_j x_j\pmod2\). The factor two is the period, and the covariance per step is \(I_d/d\). In particular \(N p_{q_N}(0)\to 2(d/(2\pi))^{d/2}u^{-d/2}\).

Fix an integer \(K\ge1\), to be taken to infinity **after** \(N\to\infty\). For even \(q=q_N\), and \(0\le k\le N-q\), use the indicators
\[
 X_k(q)=\mathbf1_{\{S_{k+q}=S_k\}},\qquad
 Y_k(q)=X_k(q)\prod_{1\le j\le\min(K,k)}(1-X_{k-j}(q)).
\]
Thus at least one \(X\) occurs if and only if at least one \(Y\) occurs, by using the first return window. For \(k\ge K\), condition on \(X_k(q)=1\), i.e. the \(q\) increments in the current window sum to zero. Its last \(K\) increments, in reverse order, tend jointly to \(K\) independent simple-walk increments: for any prescribed fixed suffix with sum \(v\), its independent mass is multiplied under this condition by \(p_{q-K}(-v)/p_q(0)\to1\), where the parity is admissible because \(q\) is even. The \(K\) increments preceding the window are independent of this bridge and unchanged. The return test for the shifted window \(k-j\), given the current return, is equality of the sums of these \(j\) entering and \(j\) departing increments. Therefore
\[
 \frac{\mathbb E Y_k(q)}{p_q(0)}\ \longrightarrow\
 \theta_K:=\mathbb P(Z_j\ne0\text{ for }1\le j\le K),
\]
where \(Z\) is the difference of two independent simple walks, from zero. This ratio is independent of \(k\ge K\). The total expectation of markers with \(k<K\) is at most \(Kp_q(0)\). Moreover
\[
 \mathbb P(Z_j=0)=\sum_x p_j(x)^2=p_{2j}(0).
\]
Therefore \(Z\) is transient for \(d\ge3\), and the usual renewal identity at zero gives
\(\theta_K\downarrow \mathbb P(Z_j\ne0\ \forall j\ge1)=1/G_d(0)\); the odd return probabilities of \(S\) vanish. The mean marker count for fixed \(K\) tends to
\(\lambda_K(u)=\theta_K\,2(d/(2\pi))^{d/2}u^{-d/2}\).

## 3. One- and several-length void probabilities

Use the dependency-neighborhood form of [Arratia–Goldstein–Gordon (1989), Theorem 1](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf). For Bernoulli markers supported on increment intervals, each marker is jointly independent of all markers whose intervals do not overlap its own, so \(b_3=0\). For a count of mean \(\lambda\), the error in its void probability relative to \(e^{-\lambda}\) is at most \(b_1+b_2\), with the usual sums of products of means and of joint probabilities over dependency neighborhoods.

The support interval of \(Y_k(q)\) is contained in increments \(\max(1,k-K+1),\ldots,k+q\). As every marker has mean at most \(p_q(0)=O(N^{-1})\) when \(q/W_N\to u>0\), the resulting \(b_1\) is \(O(N(q+K)N^{-2})=o(1)\). Two markers at the same length with \(1\le h\le K\) cannot both occur because the later one excludes the earlier return. For the remaining overlaps, when \(1\le h<q\) the two underlying return windows decompose into independent exclusive portions of length \(h,h\) and common portion of length \(q-h\). The exact joint probability (regardless of the initial time) is
\[
 \mathbb P(X_k(q)=X_{k+h}(q)=1)=
 \sum_x p_h(x)^2 p_{q-h}(-x).
\]
If \(h\le q/2\), use the uniform bound for \(p_{q-h}\) and \(\sum p_h(x)^2=p_{2h}(0)\), giving \(C q^{-d/2}h^{-d/2}\). If \(q/2<h<q\), bound \(p_h(x)^2\) uniformly and sum \(p_{q-h}\), giving \(C q^{-d}\). For \(q\le h\le q+K\) the underlying \(X\) windows are independent and again the bound is \(O(q^{-d})\), even if the markers' larger intervals overlap. Since \(Nq^{-d/2}=O(1)\) and \(q=o(N)\), this proves
\[
 b_2\le C\sum_{h>K}h^{-d/2}+o_N(1).
 \tag{4}
\]
Consequently, first taking \(N\to\infty\) with \(K\) fixed and then \(K\to\infty\), the void probability of the actual return windows tends to \(e^{-\kappa_d u^{-d/2}}\). We use \(\{X\text{ absent}\}=\{Y\text{ absent}\}\) for every \(K\); no convergence statement at varying \(K\) was needed. This proves (1).

For two different even lengths \(q,r\) with distinct limits in \((0,\infty)\), the same-type contributions above remain valid in the combined family. Every pair of underlying windows has independent random sums on the first-only indices, common indices, and second-only indices (a portion need not itself be contiguous). Suppose \(r>q\); their respective lengths are \(q-m,m,r-m\), where \(m\) is the overlap length. The two return equations have coefficient columns \((1,0),(1,1),(0,1)\) on those sums. The second-only length is at least \(r-q\), and at least one of the two other lengths is at least \(q/2\). Both these chosen lengths are at least \(cW_N\) for large \(N\), uniformly over relative starting positions, and their coefficient columns are independent. Conditional on the third sum, both chosen sums are thus prescribed, so the joint probability is at most \(C W_N^{-d}=C N^{-2}\). This applies also if one window contains another, or if they are disjoint. The number of cross-type neighboring marker pairs is \(O(N(q+r+K))\), giving \(o(1)\) extra contribution to \(b_2\). The same argument by finitely many pairs works for any finite list with distinct limits. Applying the void approximation to any subset of the types and passing \(N\) then \(K\) to infinity gives a product of their individual limiting void probabilities. Inclusion–exclusion gives the stated joint independence of the limiting occurrence indicators. No such independence is asserted for lengths with coalescing scaled limits.

## 4. From occurrence indicators to the profile and count

For \(0<a<b<\infty\), fill intervals of length \(2/W_N\) starting at \(q/W_N\) for even \(q\) by the indicator \(\mathbf1_{\{q\in A_N\}}\). Equation (1) gives pointwise convergence of their expected height on \([a,b]\) to the displayed profile without the factor \(1/2\). The covariance of the heights at two distinct positive limiting coordinates tends to zero by §3. Bounded convergence in the single and double integrals shows that integrating this histogram against any fixed continuous bounded test on \([a,b]\) converges in \(L^2\) to integration against the limiting height. With our atomic normalizing factor \(1/W_N\) rather than \(2/W_N\), the result is half that integral: uniform continuity of the test on the compact interval allows moving the histogram mass to its left endpoints with \(o(1)\) error, and partial cells at \(a,b\) contribute \(O(1/W_N)\).

The part below \(aW_N\) contains at most \(aW_N/2+1\) possible lengths deterministically. For the upper tail a union over starting times, without declumping, gives
\[
 \frac1{W_N}\sum_{q\ge bW_N}\mathbb P(q\in A_N)
 \le \frac{C N}{W_N}\sum_{q\ge bW_N}q^{-d/2}
 \le C' b^{1-d/2}
\]
for all large \(N\). These prove \(L^1\) convergence for every bounded continuous test by first restricting to \([a,b]\) and then sending \(a\downarrow0,b\uparrow\infty\). The uniform expected tail control and convergence for compactly supported tests also give weak convergence of the random measures in probability. Taking the constant test 1, substituting \(v=\kappa_d u^{-d/2}\) in the limit integral, and integrating by parts yields (3). The factor \(1/2\) in the measure and count is due to the spacing two of admissible lengths; it is separate from the period factor two in the return probability.
