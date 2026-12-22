# Rank-constrained volume sampling and affine-flat weak coresets

17 December 2026. Companion to the sharp geometric-median coreset theorem. This draft proves the Guruswami–Sinop relative factor even when the approximating matrix must have the target rank and lie in the selected column span. It then gives an explicit \(O((j+1)/\varepsilon)\) affine-span weak coreset for fitting a \(j\)-flat under every aggregate of powers \(1\le\rho\le2\). The flat upper factor is exact for \(j=0\); for \(j>0\), a matching first-order lower factor is proved, not equality at all parameters.

## 1. Rank-constrained column approximation

Let \(X\) be a real \(m\times N\) matrix, \(1\le k\le r\le N\), and \(X_k\) a truncated singular-value decomposition of rank at most \(k\). There is a subset \(S\) of at most \(r\) columns, with orthogonal projection \(P_S\) onto the column span, such that the explicit rank-at-most-\(k\) comparison matrix satisfies
\[
 \|X-P_SX_k\|_F^2
 \le \left(1+\frac{k}{r-k+1}\right)\|X-X_k\|_F^2.               \tag{1}
\]
When \(\operatorname{rank}X\le r\), choose a column basis (and any extra columns if exactly \(r\) are desired). Otherwise let the eigenvalues of \(XX^\mathsf T\) be \(\lambda_1\ge\cdots\ge\lambda_m\ge0\), and let \(u_i\) be corresponding orthonormal eigenvectors chosen compatibly with \(X_k\). Put \(T=\sum_{i>k}\lambda_i\) and \(e_r=e_r(\lambda)>0\), the elementary symmetric polynomial. Sample an \(r\)-subset \(S\) with probability \(\det(X_S^\mathsf T X_S)/e_r\). The normalization follows by principal minors of \(X^\mathsf TX\), which has the same nonzero eigenvalues as \(XX^\mathsf T\). Zero-weight subsets do not matter.

Appending a vector \(u_i\) as a new column gives, by the Gram determinant identity,
\[
 \sum_{|S|=r}\det(X_S^\mathsf T X_S)\|(I-P_S)u_i\|^2
 =e_{r+1}(XX^\mathsf T+u_i u_i^\mathsf T)-e_{r+1}(XX^\mathsf T)
 =e_r(\lambda_{-i}).                                            \tag{2}
\]
The first difference retains exactly the principal Gram minors that use the appended column, which are the summands on the left by orthogonal projection, also zero for a dependent \(X_S\). The second identity increases just the eigenvalue in direction \(u_i\) by one. This holds with repeated eigenvalues and uses symmetric polynomials of matrices as spectral polynomials.

For \(i\le k\), let \(A\) run over \(r\)-subsets of spectral indices omitting \(i\), with product \(\lambda_A\). There are at least \(r-k+1\) indices \(j>k\) in every such \(A\). For a fixed \(i\) each pair \(A,j\) corresponds bijectively to \(A'=A\setminus\{j\}\cup\{i\}\), \(j>k\), \(j\notin A'\), and \(\lambda_i\lambda_A=\lambda_j\lambda_{A'}\). Hence
\[
 (r-k+1)\lambda_i e_r(\lambda_{-i})
 \le \sum_{A'\ni i,\ |A'|=r}\lambda_{A'}\sum_{j>k,\ j\notin A'}\lambda_j
 \le e_r(\lambda)T.                                             \tag{3}
\]
Finally \(X-X_k\) and every left multiplication of \(X_k\) have orthogonal row spaces (right singular support), so
\[
 \|X-P_SX_k\|_F^2=T+\sum_{i\le k}\lambda_i\|(I-P_S)u_i\|^2.
\]
Apply (2)–(3) to expectation. This proves (1), not merely the bound for a projection of all of \(X\) of possibly much larger rank. It also proves the expected error of this explicit rank-\(k\) truncation under the existing volume-sampling law. It does not claim a faster sampler or a new spectral-norm theorem.

**Prior.** [Guruswami–Sinop, SODA 2012, Theorem 4.1 and comparison on PDF p. 2](https://arxiv.org/pdf/1104.1732#page=2) give this numerical factor for the full projection \(P_S X\), explicitly contrasting its unconstrained rank with the rank-constrained results of [Boutsidis–Drineas–Magdon-Ismail, SIAM J. Comput. 43 (2014), Theorem 5](https://www.cs.rpi.edu/~magdon/ps/journal/ColumnReconstructionSIAM2014.pdf#page=4), whose relative bound \(1+\varepsilon\) uses \(r\sim 2k/\varepsilon\) columns. The former already has the Cauchy–Binet symmetric-polynomial expression for total projection error. The new step here is to use the direction-resolved variant of that calculation on the best rank-\(k\) truncation, with the direct tail exchange (3). The lower bounds already in these source papers include \(k+1\) at \(r=k\) and \(1+(1-o(1))k/r\) in the large-\(r\) regime, even if the full selected span is allowed. Thus (1) has the optimal first-order constant as \(r/k\to\infty\), not a claim of equality for intermediate \(r\). Targeted searches for the exact constrained upper factor did not locate it; this is not a certificate of priority in follow-up CSSP literature.

## 2. From homogeneous matrices to weighted affine least squares

Let \(p_1,\ldots,p_N\in\mathbb R^d\) be finite nonempty, \(w_i>0\), and \(1\le j+1\le r\), with \(j\le d\). Given any affine flat \(F\) of dimension at most \(j\), there is a flat \(G\) of dimension at most \(j\) in the affine span of at most \(r\) data points such that
\[
 \sum_i w_i d(p_i,G)^2
 \le B_{j,r}\sum_i w_i d(p_i,F)^2,\qquad B_{j,r}=1+\frac{j+1}{r-j}.   \tag{4}
\]
The case \(r>N\) just take all the data and the affine span of the projections of \(F\) onto their affine hull, with costs no greater. For \(r\le N\), let \(X_L\) have columns \(\sqrt{w_i}(p_i,L)\) for \(L>0\). The comparison columns \(\sqrt{w_i}(\pi_F p_i,L)\) form a matrix of rank at most \(j+1\) with square error \(\sum_i w_i d(p_i,F)^2=:Q\); this gives an upper bound for the best rank-\((j+1)\) error. By (1) choose \(S_L\), \(|S_L|\le r\), and a rank-\((j+1)\)-or-less matrix \(Y_L\) in the selected column span with square error at most \(B_{j,r}Q\). Pass along \(L\to\infty\) to a subsequence with a single fixed subset \(S\), since the list is finite.

Write its columns as \(\sqrt{w_i}(y_{i,L},L t_{i,L})\). The uniform square error controls \(y_{i,L}\) for each \(i\), and \(t_{i,L}=1+O_i(1/L)\). For large \(L\), divide by \(t_{i,L}\) to obtain vectors \((y_{i,L}/t_{i,L},L)\) in the span of \(Y_L\), hence also of \(\{(p_s,L):s\in S\}\). Therefore the first coordinates lie in \(\operatorname{aff}(p_s:s\in S)\), and all of them lie in one affine space of dimension at most \(j\): it is the nonempty slice at last coordinate \(L\) of a linear space of dimension at most \(j+1\). Taking a further subsequence, all those bounded first coordinates converge to \(y_i\) in the same fixed affine hull. The matrix of their differences has rank at most \(j\) by vanishing of minors. Since rescaling changed each coordinate by \(o(1)\), \(\sum_i w_i\|p_i-y_i\|^2\le B_{j,r}Q\). Set \(G=\operatorname{aff}(y_i)\) to obtain (4). This proves an affine approximation, not a linear span after forgetting the homogeneous coordinate.

## 3. Affine weak coresets for \(1\le\rho\le2\)

Let \(a_i>0\), \(F_\rho(H)=\sum_i a_i d(p_i,H)^\rho\), and let the minimum run over affine flats \(H\) of dimension at most \(j\). For every \(r\ge j+1\) there is a subset of size at most \(r\) whose affine span contains such a flat \(G\) with
\[
 F_\rho(G)^{1/\rho}\le\sqrt{1+\frac{j+1}{r-j}}\
      \min_H F_\rho(H)^{1/\rho}.                                  \tag{5}
\]
In particular \(r=j+\lceil(j+1)/(2\varepsilon+\varepsilon^2)\rceil\) suffices for a \((1+\varepsilon)\) approximation in this aggregate. “Of dimension at most \(j\)” only avoids a trivial deficient affine-hull case. If the data affine hull has dimension at least \(j\), the subset giving (4) can be chosen of affine dimension at least \(j\) (a positive volume \(r\)-draw on the lifted independent columns, or a basis if the lifted rank is at most \(r\)); then a lower-dimensional returned flat may be enlarged inside its span.

Here are the zero-residual and limit details. Given \(\delta>0\) and any comparison flat \(F\), put \(b_i=d(p_i,F)^2+\delta^2>0\), \(U_\delta=\sum_i a_i b_i^{\rho/2}\), and \(w_i=a_i b_i^{\rho/2-1}\). Apply (4) with these finite positive weights. Since \(B_{j,r}\ge1\), adding \(\delta^2\sum_i w_i\) to both squared residual sums preserves the comparison with this factor. Concavity with probabilities \(a_i b_i^{\rho/2}/U_\delta\) gives
\[
 \sum_i a_i(d(p_i,G_\delta)^2+\delta^2)^{\rho/2}
 \le U_\delta
      \left(\frac{\sum_i w_i(d(p_i,G_\delta)^2+\delta^2)}
                   {U_\delta}\right)^{\rho/2}
 \le B_{j,r}^{\rho/2}U_\delta .
\]
This argument does not need stationarity of the optimum flat. Fix an optimal \(F\) (or take any comparison and then use the infimum). For \(\delta\downarrow0\), along a subsequence the subset is fixed, and for each \(i\) a nearest point \(y_{i,\delta}\in G_\delta\) lies in a fixed bounded ball by the displayed cost. Taking limits of all nearest points in that fixed affine hull yields a flat \(G\) of dimension at most \(j\) by the same minors argument; the resulting aggregate is at most the liminf of the right side and gives (5). The same bounded-projection compactness in the full data ambient space proves the optimum exists. No algorithm to find optimal robust fitting weights or to approximate all possible query flats is claimed.

**Matching first-order lower bound.** Fix \(q=j+1\) and budget \(r\ge q\). Take \(q\) disjoint orthogonal \(N\)-dimensional coordinate blocks and an additional anchor copy of \(\mathbb R^q\). Put \(p_{g,i}=(L e_g,e_{g,i})\) for \(g=1,\ldots,q\), \(i=1,\ldots,N\), with all point weights equal. The \(q\) points \((L e_g,m_g)\), \(m_g=N^{-1}\sum_i e_{g,i}\), span a \(j\)-flat of cost at most \(qN(1-1/N)^{\rho/2}\). If a selected set of at most \(r\) vertices misses any group, its affine span lies in the corresponding zero anchor coordinate, so all \(N\) points of that group are at distance at least \(L\).

Otherwise let \(s_g\ge1\) be the counts selected from group \(g\), with \(\sum_g s_g\le r\). For a point of the selected affine hull with anchor coordinates \(L(\alpha_1,\ldots,\alpha_q)\), its block \(g\) lies in the span of the \(s_g\) selected coordinate vectors with coordinate sum \(\alpha_g\); the \(\alpha_g\) sum to one. Conversely these describe the full affine hull. For any unselected \(p_{h,i}\), the squared nearest distance to that hull is thus
\[
 \min_{\sum\alpha_g=1}
 \left[L^2\|\alpha-e_h\|^2+1+\sum_{g=1}^q\alpha_g^2/s_g\right].
\]
Indeed the unselected block basis vector is orthogonal to all chosen coordinates, and for the sum \(\alpha_g\) the least squared norm is \(\alpha_g^2/s_g\). Testing \(\alpha=e_h\) bounds the minimum, so as \(L\to\infty\) each minimizing \(\alpha\) tends to \(e_h\), yielding limit \(1+1/s_h\). Cost to any flat inside this hull is at least cost to the hull. With \(N\) fixed and \(L\to\infty\), then \(N\to\infty\), the ratio in the \(\rho\)-power cost is bounded below by
\[
 \min_{s_g\ge1,\ \sum_g s_g\le r}
      q^{-1}\sum_g (1+1/s_g)^{\rho/2}
 \ \ge\ (1+q/r)^{\rho/2}.
\]
The first comparison is uniform because the list of count vectors is finite, and the second is Jensen for the decreasing convex function \(t\mapsto(1+1/t)^{\rho/2}\) for \(t>0\) (differentiate twice). The missing-group case diverges first. This demonstrates the optimal \(j+1\) scaling and first-order constant for (5) as \(r/(j+1)\to\infty\). It leaves a gap between these two explicit factors at general finite \(j,r\).

**Direct comparators.** [Kerber–Raghvendra, §3 and Appendix A](https://arxiv.org/pdf/1407.2063) use the same weak coreset definition; their 0-flat lower test and squared endpoint are credited in the point manuscript. [Deshpande–Varadarajan](https://homepage.divms.uiowa.edu/~kvaradar/paps/pfinal.pdf) and [Clarkson–Woodruff](https://arxiv.org/pdf/1510.06073#page=2) give sample-span or low-dimensional reduction bounds for related \(p\)-subspace objectives, with algorithms and often wider losses. The assertion here is the explicit affine-span factor (5) and matching first-order lower, not an algorithmic improvement over those papers. The homogeneous \(\rho=2\) seed is classical column-subset selection; the robust transfer is the finite weighted Jensen argument above.
