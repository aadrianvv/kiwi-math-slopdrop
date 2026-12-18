# Capacity of a random-walk sausage at every exponent

Let \(S\) be nearest-neighbor symmetric simple random walk on \(\mathbb Z^d\), \(R_n=\{S_0,\dots,S_n\}\), and use the capacity of the kernel \((1+|x-y|)^{-\gamma}\):
\[
\operatorname{Cap}_\gamma(B)=\left[\inf_{\nu\in\mathcal P(B)}
                  \sum_{v,w\in B}\nu(v)\nu(w)(1+|v-w|)^{-\gamma}\right]^{-1}.
\]
**Theorem.** For every real \(2<\gamma<d\) and finite nonempty \(A\subset\mathbb Z^d\),
\[
 \lim_{n\to\infty}\frac{\operatorname{Cap}_\gamma(R_n+A)}{n}
   \asymp_{d,\gamma}\operatorname{Cap}_{\gamma-2}(A)
 \quad\text{almost surely and in }L^1.
 \tag{1}
\]
This is the “General \(\gamma\)-capacity” question of [Asselah–Okada–Schapira–Sousi, §7](https://math.univ-lyon1.fr/~schapira/articlespdf/Spitzer.PTRF.pdf#page=32), DOI [10.1007/s00440-024-01352-7](https://doi.org/10.1007/s00440-024-01352-7), first preprint [arXiv:2308.12948](https://arxiv.org/abs/2308.12948). Their Lemma 2.2 already proves deterministic almost-sure existence and the lower bound, and Theorem 1.3 gives both bounds when \(\gamma=d-2k\). Their (2.5) iterates integer-order mean sausage rates. The new step is to use **fractional** walks to identify comparison capacities at all real orders and to compose their rates. The [exact distant-hitting companion](asselah-okada-schapira-sousi-additive-walk-exact-hitting.md) supplies the Palm/sausage bridge; the needed long-jump variation is detailed here. No sharp multiplicative coefficient in (1) is asserted.

## 1. Fractional walk Green functions, with an exact composition law

Write \(P\) for the simple-walk transition operator. For \(0<\alpha\le2\), put
\[
P_\alpha=I-(I-P)^{\alpha/2}
=\sum_{m\ge1}(-1)^{m-1}\binom{\alpha/2}{m}P^m .
\tag{2}
\]
All coefficients are nonnegative and sum to one, by the binomial series and monotone convergence as its real argument increases to one; for \(\alpha=2\) this is \(P\). Thus \(P_\alpha\) is the operator of a symmetric translation-invariant walk (ordinary discrete subordination). The kernel of the Green function of this walk is \(K_\alpha\), where for any \(0<\sigma<d\) we set
\[
K_\sigma(z)=\sum_{m\ge0}
       \frac{\Gamma(m+\sigma/2)}{\Gamma(\sigma/2)\Gamma(m+1)}\,p_m(z),
\qquad p_m(z)=P^m(0,z).
\tag{3}
\]
Indeed the scalar nonnegative series obtained by summing all powers of \(1-(1-z)^{\alpha/2}\) is \((1-z)^{-\alpha/2}\), so coefficient matching and Tonelli give (3). The same coefficient multiplication gives
\(K_\sigma*K_\tau=K_{\sigma+\tau}\) whenever \(\sigma+\tau<d\). Set \(K_0=\delta_0\).

For \(0<\sigma<d\),
\[
K_\sigma(z)\asymp_{d,\sigma}(1+|z|)^{\sigma-d},
\qquad
K_\sigma(z)\sim
\frac{(d/2)^{\sigma/2}\Gamma((d-\sigma)/2)}
     {\pi^{d/2}\Gamma(\sigma/2)}
\,|z|^{\sigma-d}\quad(|z|\to\infty).
\tag{4}
\]
This is the Riemann-sum proof of [the exact hitting companion, §1](asselah-okada-schapira-sousi-additive-walk-exact-hitting.md#1-green-facts-and-an-exact-size-bias) with the binomial coefficient's integer \(k\) replaced by \(\sigma/2\). Specifically the gamma ratio is asymptotic to \(m^{\sigma/2-1}/\Gamma(\sigma/2)\), the bipartite LLT supplies the matching-parity factor \(2\) and exponential kernel, and the uniform heat bound \(C m^{-d/2}e^{-c|z|^2/m}\) controls the two end tails. This also gives the upper power bound everywhere; positivity at every fixed site gives the full comparison.

## 2. Mixed walk rates and capacity

Let \(\boldsymbol\alpha=(\alpha_1,\ldots,\alpha_r)\) with \(0<\alpha_i\le2\), \(\sigma=\sum_i\alpha_i<d\), and let \(R^i_n\) be the independent \(P_{\alpha_i}\)-walk ranges. For finite nonempty \(B\) define \(f_{\boldsymbol\alpha}(B)\) by the mean rectangular sausage law
\[
 f_{\boldsymbol\alpha}(B)=
 \lim_{\min_i n_i\to\infty}
     \frac{\mathbb E|B+R^1_{n_1}+\cdots+R^r_{n_r}|}{\prod_i(n_i+1)}.
\tag{5}
\]
We have
\[
 f_{\boldsymbol\alpha}(B)=
 \lim_{|x|\to\infty}\frac{\Pr((x+\sum_i R^i_\infty)\cap B\ne\varnothing)}
 {K_\sigma(x)}
 \asymp_{d,\boldsymbol\alpha}\operatorname{Cap}_{d-\sigma}(B).
\tag{6}
\]

For the equality, extend the companion proof as follows. The mean hit count is \(\sum_{a\in B}K_\sigma(a-x)\), by (3). Under the size-biased law with one marked hit, fix a window of \(R\) steps on either side of the mark in every axis. A specified increment pattern \(\omega\) and mark value \(a\) with the window defined (all marked times at least \(R\)) have mass
\[
\frac{\Pr_{\rm iid}(\omega)K_\sigma(a-x-D(\omega))}
{\sum_{b\in B}K_\sigma(b-x)},
\]
where \(D(\omega)\) is its total prescribed pre-mark displacement. Although the pattern union is now countably infinite, every fixed pattern has finite displacement. The displayed mass tends to \(\Pr_{\rm iid}(\omega)/|B|\) by (4), and these limit masses sum to one. By convergence of point masses to a probability on a countable set (include a cemetery for undefined windows), this is total variation convergence. In particular the time-face exception has probability tending to zero; no bounded-increment tail estimate for that exception is needed.

Likewise the pair-time minimum decomposition of §3 of the companion uses disjoint increments on the two branches. If the coordinate sets in the two branches have total orders \(\vartheta,\sigma-\vartheta\), the nontruncated branch factor is \(K_\vartheta(w)K_{\sigma-\vartheta}(w+e)\), with \(e\) the fixed difference of the two marked sites and the common base \(K_\sigma(y-w)\). For \(\vartheta=0,\sigma\) this pins \(w\), and otherwise it is summably dominated by \(C_e(1+|w|)^{\sigma-2d}\). Requiring a coordinate time displacement \(>R\) lets the summed branch factor decrease pointwise to zero, since the full factor is finite. On \(|w|\le|y|/2\) the base divided by \(K_\sigma(y)\) is bounded. On \(|w|>|y|/2,\ |y-w|\le|y|/2\) the contribution is at most \(C_e|y|^{2\sigma-2d}=o(K_\sigma(y))\), by the \(O(|y|^\sigma)\) base sum there. The rest is bounded by a constant times \(K_\sigma(y)\) and a vanishing summable power tail. This yields exactly the same full centered marked-hit law and reciprocal tilt as in that proof, and the ratio in (6) equals the sum over \(a\) of the expected reciprocal two-sided hit count.

For (5), the identity expressing a finite range sum cardinality as the sum of reciprocal multiplicities, word for word as in §4 of the companion, applies to every rectangle. The expected reciprocal of the count for an interior tuple is bracketed by the reciprocals of the infinite two-sided count and the two-sided radius-\(R\) count on a single auxiliary sample. The fraction of tuples within \(R\) of any time face is at most \(\sum_i2R/(n_i+1)\), and the limiting count is finite by (4). This gives the same reciprocal sum and proves (5), **uniformly as the smallest side length goes to infinity**.

For the comparison in (6) we use exactly the prior [Bai–Chen–Peres, Theorem 1.1](https://arxiv.org/pdf/2412.16415#page=2), which transfers one-set hitting comparisons to the Minkowski sum of independent random sets. For a single \(P_{\alpha_i}\) walk, last exit gives hit probabilities from a distant point comparable to \((1+|x|)^{\alpha_i-d}\operatorname{Cap}_{d-\alpha_i}(B)\), uniformly for \(0\in B,\ |x|\ge2\operatorname{diam}(B)\) (taking the diameter at least one). To see this with this kernel, the equilibrium mass \(e_B\) satisfies \(K_{\alpha_i}*e_B=1\) on \(B\), from last exit started in \(B\), and \(\sum e_B\) equals the energy capacity for \(K_{\alpha_i}\). The normalized \(e_B\) minimizes the energy: the cross term with a signed zero-total-mass difference is zero, and \(K_{\alpha_i}\) is positive definite by its nonnegative Fourier multiplier \((1-\widehat p)^{-\alpha_i/2}\), integrable since \(\alpha_i<d\). Compare energies by (4) for probability measures and apply the same last-exit formula from the distant point. In Bai–Chen–Peres' notation both exponents of the \(i\)-th set equal \(d-\alpha_i\), so their sum is \(rd-\sigma>(r-1)d\), and their conclusion is the comparison with power \(|x|^{\sigma-d}\) and capacity \(\operatorname{Cap}_{d-\sigma}\). Divide by \(K_\sigma(x)\), take the limit, and translate general \(B\) to contain zero. This gives (6). Bai–Chen–Peres already give the comparability of hitting probabilities, not the mixed sausage identity or (1).

## 3. Add the ordinary walk

Take a finite list \(\boldsymbol\alpha\) with sum \(\sigma=d-\gamma\) and entries in \((0,2]\), e.g. enough equal pieces. Append an independent ordinary axis of order \(2\); the new total order is still \(<d\) since \(\gamma>2\). For \(A\) fixed, (5) for this longer list and the original list imply
\[
f_{(\boldsymbol\alpha,2)}(A)=
   \lim_{n\to\infty}\frac{\mathbb E f_{\boldsymbol\alpha}(A+R_n)}{n+1}.
\tag{7}
\]
Indeed fix \(n\), condition on the ordinary range \(R_n\), take the other sides to infinity, and use the bound \(|A+R_n|\le(n+1)|A|\) for the normalized inner expectations. The outer limit is \(f_{(\boldsymbol\alpha,2)}(A)\) because the convergence in (5) for the longer list is uniform once **all** sides are above a fixed cutoff, so the iterated limits agree. Apply (6) to both sides of (7) with constants independent of the sets. The left-hand side is comparable to \(\operatorname{Cap}_{\gamma-2}(A)\), and its converging sequence on the right is termwise comparable to \(\mathbb E \operatorname{Cap}_\gamma(A+R_n)/(n+1)\). Finally the limit in Lemma 2.2 of Asselah–Okada–Schapira–Sousi exists almost surely, is deterministic by ergodic subadditivity, and equals the expectation limit by \(\operatorname{Cap}_\gamma(A+R_n)\le |A|(n+1)\). This proves (1).
