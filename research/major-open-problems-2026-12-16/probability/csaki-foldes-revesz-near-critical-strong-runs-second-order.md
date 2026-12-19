# Runs of strong cutpoints at critical drift: the sharp second-order upper class

**Research draft; 19 December 2026.** The [Földes author-hosted version of Csáki–Földes–Révész (2008 preprint, JTP 2010), §5(2), PDF p. 15](https://www.math.csi.cuny.edu/~foldes/pdf/%20Cutpoints.pdf#page=15) asks whether near-critical walks still have increasing runs of strong cutpoints and how the lengths depend on \(\beta\). The [arXiv version, Theorem C, PDF p. 4](https://arxiv.org/pdf/0810.3123v2#page=4) already quotes growing runs at the first-order threshold for the distinct drift \(B/(4i)\), \(B>1\) above the fair transition probability. [Lo–Menshikov–Wade, Thm. 1.2](https://alea.math.cnrs.fr/articles/v19/19-19.pdf#page=3) give \((h,k)\) cut intervals with fixed \(h,k\) under a strict Lamperti moment margin, likewise distinct from this drift. Here we give a sharp second-order almost-sure occurrence threshold for the specific near-critical family, including occurrence **at** the threshold. This is a companion to the [full cutoff test](csaki-foldes-revesz-cutpoint-integral-test-without-regularity.md), [local-time limsup](csaki-foldes-revesz-cutpoint-local-time-sharp-limsup.md), and [ordinary cutpoint last-cluster law](wang-near-critical-cutpoint-counts-last-cluster-law.md).

Use the notation of those papers: \(\mathcal C\) is the set of ordinary cutpoints (exactly one upcrossing), \(C_i=\{i\in\mathcal C\}\), \(S_i\) the event of a strong cutpoint (exactly one total visit), \(Q_i\) the independent first-hit segment from \(i\) to \(i+1\), and \(\xi(i)\) total local time. Let \(L_i\) denote the length of the longest consecutive run of positive strong sites ending at \(i\), with \(L_i=0\) if \(i\) is not strong. In this note take the actual right transition probability
\[
 p_i=\frac12+\frac1{4i}\left(1+\frac{c}{(\log\log i)^\beta}\right)
 \quad\text{eventually},\qquad 0<\beta\le1,\qquad c>0.
 \tag{1}
\]
Finite initial transitions may be any irreducible nearest-neighbor probabilities with reflection at \(0\). Set \(W_i=\log\log(i\vee3)\); all logs are natural.

**Almost-sure theorem.** For each fixed \(\gamma\ge0\), at the integer threshold
\[
 \ell_i=\left\lceil\frac{W_i+\gamma\log W_i}{\log2}\right\rceil
 \quad\text{for all sufficiently large }i, \tag{2}
\]
both events \(\{L_i\ge\ell_i\}\) and \(\{C_i,\ \xi(i)\ge\ell_i\}\) occur infinitely often almost surely if \(\beta+\gamma\le1\), and only finitely often almost surely if \(\beta+\gamma>1\). In the divergent case each event count is asymptotic almost surely to its own expectation. Thus the limits superior of \(((\log2)L_i-W_i)/\log W_i\) over all \(i\) and of \(((\log2)\xi(i)-W_i)/\log W_i\) along ordinary cutpoints both equal \(1-\beta\). In particular \(\beta=1\) gives coefficient zero and occurrence at the exact rounded threshold with \(\gamma=0\).

## 1. Scale estimates

Write \(\rho_i=(1-p_i)/p_i\), \(D(i,j)=\sum_{k=i}^{j-1}\prod_{u=i+1}^k\rho_u\), \(D(i)=D(i,\infty)\), and let \(L(i)=W_i^\beta\) (distinct from the run length \(L_i\)). Then
\[
 D(i)\sim iL(i)/c. \tag{5}
\]
For a verification when \(c\ne1\), \(\log\rho_i=-i^{-1}-c/(iL(i))+O(i^{-2})\), hence \(\prod_{u=1}^i\rho_u\sim A\,i^{-1}f(i)\) with \(A>0\) and \(f(x)=\exp[-c\int_{x_0}^x du/(uL(u))]\). The sum-to-integral errors in the exponent converge by monotonicity of the drift summands. We have \(L(x)f(x)\to0\) (bound the integral below by \(\log(x/x_0)/L(x)\)), and differentiate \(L(x)f(x)\): its derivative is \(f(x)(L'(x)-c/x)\sim-c f(x)/x\). Integrating the derivative bounds on the tail yields \(\int_i^\infty f(x)\,dx/x\sim L(i)f(i)/c\); comparison of the decreasing summand with this integral gives (5) after dividing the scale tail by the scale at \(i\).

We will use two estimates from the harmonic-excess proof in [§2 of the last-cluster manuscript](wang-near-critical-cutpoint-counts-last-cluster-law.md). They hold with (5), not just \(c=1\), since that proof uses \(D(i)\asymp iL(i)\), uniform comparability of \(L\) on \([\sqrt j,j]\), and \(\rho_i=1+O(1/i)\). Specifically, for \(j\to\infty\),
\[
 \sum_{i=3}^{j}\frac1{\log i}
       \left(\frac1{D(i,j+1)}-\frac1{D(i)}\right)=1+o(1), \tag{6}
\]
and, with \(m_j=\lfloor j/(\log j)^3\rfloor\),
\[
 \sum_{1\le i<j-m_j+1}\frac1{D(i,j+1)}=o(\log j). \tag{7}
\]
The change from \(m_j=\lfloor j/\log j\rfloor\) there only changes the near contribution to \(\log m_j/\log j\to1\), and the intervening diagonal harmonic sum from \(j/2\) up to \(j-m_j\) remains \(O(\log\log j)\) before weighting. Contributions below \(j/2\) are unchanged, using the exact product identity for \(D(i,j+1)\); the unweighted background sum there is \(o(\log j)\) because \(L(i)\to\infty\).

## 2. Run and local-time occurrence counts

A strong cutpoint is equivalently \(C_i\cap C_{i-1}\): either formulation says that after first visiting \(i\) there is an immediate right step and then the path stays above \(i\). For \(i=1\) use the ordinary cut test at \(0\) also. In particular a run of \(\ell_i\) strong sites ending at \(i\) is equivalent to \(C_i\) and each \(Q_u\) for \(i-\ell_i+1\le u\le i\) being an immediate right step. Write \(A_i^{\rm run}\) for this event and \(w_i=\prod_{u=i-\ell_i+1}^{i}p_u\). Thus \(\mathbb P(A_i^{\rm run})=w_i/D(i)\). If \(i<j\) and \(i\le j-\ell_j\), the two immediate-step windows are disjoint. Given \(A_j^{\rm run}\), having the earlier cut \(C_i\) reduces to avoiding \(i\) from \(i+1\) to \(j-\ell_j+1\). Earlier immediate steps use indices at most \(i\), independent of this constraint, so exactly
\[
 \mathbb P(A_i^{\rm run}\mid A_j^{\rm run})=\frac{w_i}{D(i,j-\ell_j+1)}. \tag{8}
\]
This includes \(i=j-\ell_j\), when the finite avoidance constraint is empty. If instead \(j-\ell_j<i<j\), then \(\ell_i\ge\ell_j-1\) for all large \(j\), since the underlying real threshold in (2) varies by \(o(1)\) over these \(O(W_j+\log W_j)\) sites. The union of the two immediate-step windows extends at least \(j-i-1\) sites to the left of the window of \(A_j^{\rm run}\). These extra \(Q_u\)'s are still independently sampled under \(A_j^{\rm run}\). Eventually \(p_u\le 3/4\), so the conditional probability of the earlier run is at most \((3/4)^{j-i-1}\). The sum of these bounds over overlapping windows is bounded by an absolute constant; finitely many cases at the start are harmless.

From (1), \(w_i=(1+o(1))2^{-\ell_i}\), hence \(w_i\le C/\log i\) for \(\gamma\ge0\). Equation (6) with endpoint \(j-\ell_j\) bounds the sum, over disjoint earlier windows, of \(w_i[D(i,j-\ell_j+1)^{-1}-D(i)^{-1}]\) by a constant. For every \(j\), summing pair covariance over earlier indices is therefore at most \(C\mathbb P(A_j^{\rm run})\), including the overlap bound. With \(Z_n=\sum_{i\le n}{\bf1}_{A_i^{\rm run}}\) (initial indices omitted), \(\operatorname{Var}Z_n\le C\mathbb E Z_n\). The expected term is within constant factors of \(1/[i\log i\,W_i^{\beta+\gamma}]\) by (2), (5). This series diverges exactly at \(\beta+\gamma\le1\). If it converges, Borel–Cantelli gives only finitely many runs. Otherwise Chebyshev along the first indices where \(\mathbb E Z_n\) crosses \(k^2\), followed by monotonic squeezing, gives \(Z_n/\mathbb E Z_n\to1\) almost surely.

For the local-time event, the reverse conditional probability given \(\sigma(Q_j:j>i)\) is \(t_i{\bf1}_{C_i}\), with \(t_i=(1-p_i)^{\ell_i-1}\) by the geometric visit count in \(Q_i\). We have \(t_i\asymp2^{-\ell_i}\) and \(t_i\le C/\log i\). The centered differences of the event indicators and these reverse conditional probabilities are pairwise orthogonal with sum of variances at most \(\sum t_i/D(i)\). Also the variance of the sum of conditional probabilities is \(O(\sum t_i/D(i))\): apply (6) to the exact ordinary cutpoint covariance formula, weighting an earlier index by \(t_i\le C/\log i\). Hence the same unweighted count strong law and first Borel–Cantelli apply. The limit superior statements now follow from occurrence at \(\gamma=1-\beta\) and the eventual upper bounds for a countable sequence \(\gamma\downarrow1-\beta\) from above.

