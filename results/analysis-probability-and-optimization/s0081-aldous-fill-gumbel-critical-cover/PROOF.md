# A critical two-clique cover law refutes Aldous–Fill’s proposed removal of the relaxation condition

The [remark after Theorem 7.9 in Aldous–Fill, Chapter 7, dated January 1994](https://www.stat.berkeley.edu/users/aldous/RWG/Book_Ralph/Ch7.S1.html) (printed pp. 245–246) proposes retaining the standard Gumbel limit for \((C-\tau_0\log n)/\tau_0\) under only (a), \(\min_{j\ne i}\mathbb E_iT_j=\tau_0(1-o(1))\), dropping (b), \(\tau_{\rm rel}/\tau_0=o(1/\log n)\). Here \(\tau_0=\mathbb E_\pi T_y\) for any target \(y\) in the transitive setting. We refute the remark with **simple unweighted vertex-transitive graphs**, satisfying in fact the uniform two-sided estimate \( \mathbb E_xT_y/\tau_0\to1\) for distinct \(x,y\). Our relaxation time is exactly at the scale excluded by (b), and we give the limit at the original centering and scale.

For any \(c>0\) take two \(m\)-vertex cliques indexed by \(0,1\), with colors \(a\in\mathbb Z/m\mathbb Z\). Let \(k=k_m\sim c\log m\) be a positive integer and add all cross edges
\[
        (0,a)\mathrel{\sim}(1,a+s),\qquad s\in\{0,\dots,k-1\}.
\]
Eventually \(k<m\), so there are no loops or multiple edges. Color translations and \((b,a)\mapsto(1-b,-a)\) are graph automorphisms acting transitively. Let \(C\) be the simple random walk cover time, in discrete steps or with constant rate-one exponential steps in continuous time, with hitting means in matching units. Then
\[
 \boxed{\quad \lim_{m\to\infty}
 \mathbb P\!\left(\frac{C-\tau_0\log(2m)}{\tau_0}\le x\right)
 =\mathbb E\exp\!\left[-e^{-x-1/(4c)}\cosh Z\right],
 \qquad Z\sim N\!\left(0,\frac1{2c}\right). \quad}                    \tag{1}
\]
This is not the standard Gumbel. Both the original and new statements allow any starting vertex here by transitivity.

**Prior scope.** Aldous–Fill’s own Example 7.7 uses two time scales in a product of complete graphs, for an expectation bound in a different regime. [Berestycki–Hermon–Teyssier, *On the universality of fluctuations for the cover time*, arXiv:2202.02255v4, Theorem 1.2 and §6](https://arxiv.org/pdf/2202.02255#page=55) characterize bounded-degree transitive Gumbel universality by a diameter condition and give a strongly uniformly transient non-Gumbel cycle–expander product. Neither the degree regime nor their strong uniform transience hypothesis is the nearly equal mean hitting condition (a). In fact condition (a) is impossible for simple transitive graphs of uniformly bounded degree: for \(d\)-regular graphs the average hitting mean over neighbours of a target is \(n-1\), by the mean return-time identity, whereas \(\tau_0\ge n(1+1/(2d))-5/2\) by applying \(1/(1-\lambda)\ge1+\lambda+\lambda^2/2\) to the nontrivial eigenvalues of the simple-walk transition matrix (trace zero and squared trace \(n/d\)). Targeted searches did not locate the following critical limit or a prior explicit counterexample to this exact remark under (a). This is separate from Problem 7.10 about the last vertex and from the upper bound in Problem 7.6.

## 1. Exact graph clock and the hitting parameters

First run every graph edge at jump rate \(1/m\). The path can be constructed by a rate-one Poisson clock of horizontal refreshes, each choosing an independent uniform color in the current clique. A refresh to the present color is an invisible null event; the rate for each distinct color in that clique is exactly \(1/m\). Independently a rate-\(q=k/m\) Poisson clock switches cliques and chooses an independent uniform shift \(s\) in \(\{0,\dots,k-1\}\), adding it on moves from 0 to 1 and subtracting it for the reverse. All cross-edge rates are then exactly \(1/m\).

In the orthogonal sum of functions constant on each clique and functions with color mean zero in each clique, the positive generator \(L\) on the first subspace has eigenvalues \(0,2q\). On the second subspace it is \(I+L_v\) where \(L_v\) is the positive cross-edge Laplacian, with operator norm at most \(2q\) because its transition across a flip is a symmetric stochastic operator on the full graph. The subspace is invariant since each cross map is a permutation of colors. Let \(L^+\) denote the symmetric inverse on the perpendicular of the global constants, zero on constants. Then
\[
 \tau_{\rm rel}=\frac1{2q},\qquad
 \tau_0=\operatorname{tr}L^+=2m-2+\frac1{2q}+O(mq).
                                                                    \tag{2}
\]
The Poisson equation for hitting \(y\) gives \(\mathbb E_xT_y=2m[(L^+)_{yy}-(L^+)_{xy}]=\tau_0-2m(L^+)_{xy}\), where the diagonal is constant by transitivity. On the color-mean-zero subspace \(L^+\) differs from its identity projection by norm at most \(2q\); off-diagonal entries of that projection are bounded by \(1/m\). The slow rank-one projection onto the difference of the two clique constants has entries of absolute value \(1/(2m)\). Thus \(|2m(L^+)_{xy}|\le 2+4mq+1/(2q)=o(m)\) for \(x\ne y\). This checks (a) as claimed, and \((\tau_{\rm rel}/\tau_0)\log(2m)\to1/(4c)>0\).

## 2. Conditional coupon collectors and inherited entries

The sign \(B_t=\pm1\) of the current clique is a two-state chain flipping at rate \(q\). Write \(A_\pm(t)\) for its two occupation times and \(D(t)=A_+(t)-t/2\). Conditional on its path, horizontal marks split into \(2m\) independent Poisson counts: in each clique all \(m\) colors have mean count \(A_\pm(t)/m\). Thus the counts of vertices still missing from the horizontal marks are conditionally independent \(\operatorname{Bin}(m,e^{-A_\pm(t)/m})\).

A vertex can also be visited by the initial state or by inheriting a color after a clique flip. Let \(N_i(t)\) be the total number of horizontal marks in clique \(i\), and \(J(t)\) the number of flips. Conditional on the bit path, horizontal event times, and shifts, every inherited entry color is either a translate of the initial deterministic color or a translate of **one** uniform color label from the most recent horizontal refresh. Ignore that one label if it belongs to the destination clique’s list of horizontal draws. Every other label in that list is independent of the entry color, so the probability that the entry color is absent from the whole list is at most \((1-1/m)^{(N_i(t)-1)_+}\). The same bound is valid for the initial color. Therefore the conditional probability of rescuing even one missing horizontal coupon is bounded by
\[
 \min\!\left(1,(1+J(t))\,\max_i(1-1/m)^{(N_i(t)-1)_+}\right).        \tag{3}
\]
This does not require independence among the inherited entries.

Put \(t=2m(\log(2m)+x)\) with fixed real \(x\). The integrated sign CLT gives
\[
 D(t)/m=\frac{1}{2m}\int_0^t B_s\,ds\ \Longrightarrow\
 N(0,1/(2c)).
\]
Indeed time-change to the unit-rate flip chain; for that chain \(B_u-B_0+2\int_0^u B_sds\) is a martingale with jumps of magnitude 2 and predictable quadratic variation \(4u\), so the integral divided by \(\sqrt{u}\) tends to a standard Gaussian. Here \(qt\to\infty\) and \(t/(4qm^2)\to1/(2c)\). Also \(J(t)=O_{\mathbb P}(\log^2 m)\) and, conditional on the bit, \(N_i(t)\) is Poisson of mean \(A_i(t)\); it differs from \(A_i(t)\) by \(o_{\mathbb P}(m)\). Hence \(N_i(t)/m=\log(2m)+O_{\mathbb P}(1)\) for each clique, and (3) tends to zero in probability, thus also in expectation. So the surplus visits do not change the limiting cover event.

Since \(A_\pm(t)/m=\log(2m)+x\pm D(t)/m\), the two conditional binomial means are \(\frac12e^{-x\mp D(t)/m}\). On bounded ranges of \(D(t)/m\), the conditional probability of zero missing vertices in both cliques converges uniformly to \(\exp[-e^{-x}\cosh(D(t)/m)]\); tightness gives the same integrated limit without restriction. This proves \(\mathbb P(C\le 2m(\log(2m)+x))\to\mathbb E e^{-e^{-x}\cosh Z}\) in our graph clock. It also gives independent Poisson missing counts in the two cliques conditional on the limiting Gaussian imbalance, at this same fixed observation-time window.

## 3. The original centering and time units

From (2),
\[
 \frac{\tau_0}{2m}\to1,\qquad
 \left(\frac{\tau_0}{2m}-1\right)\log(2m)\to\frac1{4c}.
\]
Thus the preceding cover law gives (1) at \(t=\tau_0(\log(2m)+x)\). Setting \(W=e^{-1/(4c)}\cosh Z\), we have \(\mathbb EW=1\) but \(W\) is not constant. Strict Jensen gives \(\mathbb E e^{-e^{-x}W}>e^{-e^{-x}}\) at every finite \(x\), proving the discrepancy at the literal normalization.

Every graph vertex has degree \(m-1+k\). Our total actual jump rate \((m-1+k)/m\) is constant, so passing to rate-one continuous time exactly rescales \(C,\tau_0,\tau_{\rm rel}\) by the same factor. For discrete time, embed the usual simple random walk as the actual jump chain with independent rate-one exponential holding times; continuous and discrete hitting expectations then agree. By Matthews’ upper bound and the uniform \(O(m)\) hitting means above, the expected discrete cover time is \(O(m\log m)\). The expected square of the difference between the continuous time and discrete step count under this coupling equals the expected step count, so their difference is \(o_{\mathbb P}(m)\). This establishes the discrete version of (1) and checks condition (a) in the original convention as well.
