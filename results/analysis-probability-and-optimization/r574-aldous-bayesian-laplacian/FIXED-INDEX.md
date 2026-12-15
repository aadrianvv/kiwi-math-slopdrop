# Fixed-index noisy eigenvalues on arbitrary high-girth regular graphs

Companion to [the fixed-time posterior profile](PROOF.md) and [its empirical comparison](COMPARISON.md). It removes the asymptotically optimal base-gap assumption rather than changing the local tree variational problem.

Let \(G_n\) be deterministic connected simple \(d\)-regular graphs on \(n\to\infty\) vertices, \(d\ge3\) fixed, with girth tending to infinity. No expander assumption is imposed. Use the positive unnormalized Laplacian, and write \(\lambda_j^0\) for the \(j\)-th eigenvalue of \(G_n\). Observe independent \(N_e\sim\mathrm{Pois}(t)\) on the true edges, with \(t=t_n>0\), \(t/\log n\to c\in(0,\infty)\). The noisy weights \(W_e\) are either \(N_e/t\) or the independent conditional posterior draws \(\mathrm{Gamma}(N_e+1,\mathrm{rate}\ t+\beta)\) with fixed \(\beta\ge0\). Use \(J(w)=1-w+w\log w\) (empirical, \(0\log0=0\)) or \(J(w)=(1-\sqrt w)^2\) (posterior), respectively. The tree profile is
\[
 F_J(B)=\inf_{\substack{0\le w_e\le1,\ w=1\text{ off a finite edge set}\\
                       \sum_eJ(w_e)\le B}}\inf\sigma_{\ell^2(\mathbb T_d)}(L_w).
\]
Then for every fixed integer \(j\ge1\),
\[
  \lambda_j(L_W)-\min\{\lambda_j^0,F_J(1/c)\}\ \longrightarrow\ 0
        \quad\text{in probability and }L^1.
\tag{1}
\]
Eigenvalues are ordered from zero with multiplicities, so the empirical Laplacian can retain extra zeros. This is an absolute, not relative, comparison when true eigenvalues vanish. The true eigenvalues themselves need not converge.

### Proof

The finite-list product large deviation estimates and the continuity of \(F_J\) at \(B=1/c>0\) are those proved in [PROOF.md, §2](PROOF.md) and [COMPARISON.md, §2](COMPARISON.md). In particular, positive prescribed weights of total cost strictly less than \(B\) occur near any fixed tree pattern with probability at least \(n^{-1+\epsilon}\) for some fixed \(\epsilon>0\), and \(F_J(B)\) can be approximated by strictly positive finite profiles with strict budget. Both one-edge models have means \(1+O(1/t)\) and variances \(O(1/t)\).

For the upper bound by \(F_J(B)\), choose a fixed finitely supported test with Rayleigh quotient close to \(F_J(B)\) under such a profile. Greedy separation supplies linearly many disjoint candidate balls with the necessary incident-edge pattern, since the girth tends to infinity. With probability tending to one at least \(j\) balls realize the profile to the prescribed accuracy. Take the balls far enough apart that the copied test supports share no incident edge; then the span of the \(j\) copied tests has Rayleigh quotient bounded by the largest copied quotient. The min–max principle gives this upper bound.

For the upper bound by \(\lambda_j^0\), compress the noisy form to the deterministic first \(j\) true eigenvectors, with orthogonal projection \(Q\) to their span. For an oriented edge \(e=xy\) put \(b_e=\mathbf1_x-\mathbf1_y\). The squared Hilbert–Schmidt fluctuation of the compressed form has expectation
\[
 \sum_e\operatorname{Var}(W_e)\,\|Qb_e\|^4
 \ \le\ O(1/t)\sum_e\|Qb_e\|^2=O_d(j/t),
\]
using independence, \(\|b_e\|^2=2\), and \(\|L_G\|\le2d\). The compressed expectation differs in norm from the true compression by \(O(1/t)\). This proves the other upper bound.

For the lower bound, pass to a subsequence on which \(\lambda_j^0\ge\lambda+\varepsilon\) for some fixed \(\varepsilon>0\) and where \(0<\lambda<F_J(B)\) is fixed. Let \(Q_-\) project onto the first \(j-1\) true eigenvectors and let \(V\) be their orthogonal complement. Choose a baseline \(a_0=1-\eta\) for sufficiently small \(\eta>0\), and a cost slack \(\delta>0\) as in [PROOF.md, §4](PROOF.md). Thus every tree defect profile with this background, finitely many exceptions in \([0,a_0]\), and cost at most \(B+\delta\), has bottom at least \(\lambda+g/2\), where \(g=F_J(B)-\lambda>0\). The positive inverses of \(a_0L_{1,T}-\lambda\) on the tree and of \(a_0L_G-\lambda\) on \(V\) can both be approximated by the same polynomial \(P\) in the respective unweighted Laplacian, since their spectra before rescaling are above a common \(b>\lambda/a_0\). In particular \(a_0\) can be chosen so that \(a_0(\lambda+\varepsilon)>\lambda\). Use approximation error small relative to the strict tree defect-matrix gap \(g/(2\|a_0 L_{1,T}-\lambda\|)\) from square-root conjugation.

Cap all \(W_e\) at \(a_0\), keeping a bad-edge column \(\sqrt{a_0-W_e}\,b_e\) in \(M\) when \(W_e<a_0\). The full polynomial defect matrix \(M^*P(L_G)M\) has norm bounded away from one with high probability by the block argument of [PROOF.md, §4](PROOF.md): finite propagation across bad-edge clusters, bounded cluster size and cost \(\le B+\delta\) by finite-edge large-deviation union bounds, and exact transplantation of each fixed-size block to the tree. The block argument is on the full space, but the inverse comparison in this version is on \(V\). Its only additional polynomial error is
\[
 M^*P(L_G)M-M^*(I-Q_-)P(L_G)(I-Q_-)M
       =M^*Q_-P(L_G)Q_-M .
\]
This matrix has norm at most \(\|P\|_{L^\infty([0,2d])}\|Q_-M\|^2\). It goes to zero in probability since
\[
 \mathbb E\|Q_-M\|^2_{\mathrm{HS}}
   \le a_0\,\mathbb P(W_e<a_0)\sum_e\|Q_-b_e\|^2
   \le 2d\,a_0(j-1)\,\mathbb P(W_e<a_0)=o(1).
\tag{2}
\]
This is independent of any delocalization of the low true eigenvectors. The probability tends to zero by the one-edge large-deviation upper bound or convergence of the one-edge weights to one. The same inverse-approximation norm bound as in [PROOF.md, §4](PROOF.md), using \(\|M\|^2\le2d\), now gives
\[
 \|M^*\Pi_V[(a_0L_G-\lambda)|_V]^{-1}\Pi_V M\|<1
\]
with probability tending to one. Square-root conjugation on \(V\) proves that the shifted capped form is nonnegative on this codimension-\((j-1)\) space. Uncapping only increases the form, so \(\lambda_j(L_W)\ge\lambda\) on the same event. If \(F_J(B)\) or a subsequential limit of \(\lambda_j^0\) is zero, the nonnegative lower bound suffices. Otherwise take \(\lambda\) up to the minimum of those limits. Compactness of the bounded true eigenvalue sequence and the two upper bounds give (1) in probability. The trace inequality \(\lambda_j(L_W)\le\mathrm{tr}(L_W)/(n-j+1)\) and the uniform second moment of the edge weights give uniform integrability for fixed \(j\), completing the \(L^1\) assertion.

### Relation to prior work

The interpretation is still the one-time known-support model in [Aldous's spectral gap problem](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html). The local tree block analysis is the same as the regular optimal-gap profile, not a second independent solve. The extra point in (2) is that finitely many sub-band true modes, which can arise on high-girth graphs with global bottlenecks, survive at absolute scale without preventing the rare local spectrum; no probability over the underlying graph or assumption of eigenvector delocalization is needed. This note does not use any random-lift spectral result.
