# Arbitrarily high-order onset of multitype Galton–Watson walk speed

This is a companion to the [multitype speed formula](PROOF.md), not a second answer to Lyons–Pemantle–Peres Question 2.4. Use the same finite-mean irreducible supercritical offspring model and the same parent bias \(\lambda\). Write \(E=\{a:q_a>0\}\), \(D_E=DF(q)_{E,E}\), and \(\lambda_c=\rho(D_E)\). Assume \(\lambda_c>0\). Let \(h\) be the largest Jordan block at the real eigenvalue \(\lambda_c\) of \(D_E\).

**Theorem.** There is an explicit \(0<K<\infty\), given below by a convergent scalar integral iteration and a finite matrix coefficient at the endpoint, such that
\[
  v(\lambda)\sim K^{-1}(\lambda-\lambda_c)^h
 \qquad (\lambda\downarrow\lambda_c,\ \lambda>\lambda_c).
\]
Every integer \(h\ge1\) occurs for an irreducible bounded-offspring original tree. In the one-type case the onset is linear, in agreement with the separate exact one-sided derivative in the [biased-tree analyticity draft](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/lyons-pemantle-peres-biased-tree-speed-analyticity-and-trap-endpoint.md). The older one-type one-sided linear estimate cited there is prior. No assertion is made for \(\lambda_c=0\) or varying offspring laws.

## 1. Uniformity up to the lower endpoint

Fix \(\lambda_c<L<1\). For all \(\lambda\in[\lambda_c,L]\) every surviving tree has \(B\ge1-\lambda\ge1-L\). In the proof of the speed formula, the harmonic tree law \(\Pi_\lambda\) and its density \(B g_{\lambda,a}(B)\) exist throughout this closed interval: the stationarity and ergodicity proof does not require finite time per step. Construct \(g_\lambda\) by subsequential Cesàro limits on \(I=[1-L,1]\), which is invariant under all \(\varphi_s\) in this interval. On \(I\) that proof gives monotonicity and the derivative bound \(|g'_a|\le g_a/x\) (or the same Lipschitz bound by difference quotients). It gives uniformly bounded \(g_{\lambda,a}(1)\) since \(\mathbb E_a B\ge (1-L)(1-q_a)\), and a uniform lower bound for \(\max_a g_{\lambda,a}(1)\) by normalization and \(B g_a(B)\le g_a(1)\). Whenever \(A_{ab}>0\), invariance at \(x=1\) gives
\[
 g_{\lambda,b}(1)\ge g_{\lambda,a}(1)\,\mathbb E_a[N_b/(L+\nu)],
\]
where \(N_b\) counts children of type \(b\). Thus irreducibility propagates a fixed positive lower bound for all \(g_{\lambda,a}\) on \(I\). Uniform bounds on \(I\), including Lipschitz, now follow. They also bound \(B g_a(B)\) above and below on survival.

The escape values vary continuously with \(\lambda\) for each fixed tree surviving in this range. Indeed run the depth truncations with boundary one on infinite descendant vertices and zero on finite ones (on finite branches keep the exact value zero throughout). On the positive coordinates, the log-sum is nonexpanding in the sup norm and the log escape map has derivative \(1-B\le L\) in log-sum. Thus the log iteration approximates the true escape value uniformly to \(O(L^n)\) after \(n\) levels, since both terminal positive inputs lie between \(1-L\) and 1. Each finite truncation depends continuously on \(\lambda\).

For any sequence \(\lambda_j\downarrow\lambda_c\), take a uniformly convergent subsequence of \(g_{\lambda_j}\) on \(I\), using the just proved bounds. Its limit satisfies \(\mathcal R_{\lambda_c}g=g\) on \(I\) by dominated convergence (the marked lists have finite expected size; their sibling escape values vary continuously). It is normalized, hence gives the unique harmonic tree law \(\Pi_{\lambda_c}\) from the speed proof. Therefore all such subsequential limits agree when evaluated on the escape values of actually surviving trees, \(P_a\)-almost surely for each type. We will not require pointwise uniqueness off the support of these escape laws.

## 2. Exact finite-trap resolvent and its endpoint coefficient

Use the operators \(\mathcal R,\mathcal R_2\) of the speed formula and write \(\varphi=\varphi_s(x)\). Define
\[
 H_{\lambda,b}(x)=\sum_a\int
   \frac{\varphi\, g_{\lambda,a}(\varphi)}{\lambda+x+s}\,M_{ab}(ds).
\]
At \(x=s=0\) the integrand is defined as zero without evaluating \(g(0)\). For \(x\in I\) put \(U_\lambda^+(x)=\sum_{n\ge0}\mathcal R_{2,\lambda}^n H_\lambda(x)\). This series is uniformly convergent for the stated \(\lambda\) on \(I\): \(H\) is uniformly bounded there by finite means, and the Doob kernel from the speed proof gives \(\|\mathcal R_2^n{\bf1}\|_I\le C L^n\). At \(x=0\), for types in \(E\), the nonnegative series \(U_\lambda(0)=\sum_{n\ge0}\mathcal R_{2,\lambda}^n H_\lambda(0)\) for \(\lambda>\lambda_c\) splits at its first nonzero sibling sum:
\[
 U_{\lambda,E}(0)=(I-D_E^\top/\lambda)^{-1}z_\lambda,\qquad
 (z_\lambda)_b=H_{\lambda,b}(0)+\sum_a\int_{s>0}
             \frac{\lambda}{(\lambda+s)^2}
             U_{\lambda,a}^+(\varphi_s(0))\,M_{ab}(ds).
 \tag{1}
\]
Zero-sibling transitions from a type in \(E\) stay in \(E\), while the first positive one sends escape into \(I\). Thus no \(g\) at zero is needed.

The vector \(z_\lambda\) has a limit \(z_c\) obtained from the same formulas at \(\lambda_c\) (the resolvent itself is not used to define \(z_c\)). For a fixed finite number of transfer steps and a uniformly converging subsequence of \(g_\lambda\), dominated convergence follows on their underlying sampled marked chains by escape-value continuity and finite means; the distinction \(s>0\) is exactly the survival of at least one sibling, independent of \(\lambda\) here. The uniform geometric tail handles the infinite series. To see the limit is independent of the chosen subsequence, each integral for component \(b\in E\) may be expressed using an actual marked tree path with a bottom child of type \(b\) conditioned to be extinct. Its escape is exactly zero for all \(\lambda\), and the branch paths sampled by the product of marked kernels are the ordinary Galton–Watson measures summed over marked paths and conditioned on bottom extinction, divided by \(q_b>0\). Whenever the top escape is positive, the value \(g_{\lambda_c}\) is evaluated at the escape of a surviving tree on such a path, hence outside any \(P_a\)-null exceptional set. Path weights are finite products of scalar factors; the finite path measure is absolutely continuous relative to the ordinary law with the indicated finite marking and conditioning. Thus uniqueness of the stationary density on actual trees suffices.

In the mean clock \(\int\ell_\lambda\,d\Pi_\lambda\), the contribution of the initial \(1\) and of \(\sum_i(1-B_i)\) divided by \(\lambda+S\) is uniformly bounded by finite means and the endpoint density bounds. The contribution of \(\sum_i J(T_i)\) is
\(\sum_b\mathbb E_b[H_{\lambda,b}(B)J_\lambda]\), by marking a child. Expand \(J\) in depths and use the exact depth factorization of the speed proof. The result is
\[
 \sum_b\mathbb E_b\left[\frac{\lambda+\nu}{\lambda}(1-B)^2\,U_{\lambda,b}(B)\right].
\]
The positive-\(B\) part is uniformly bounded by the geometric estimate and finite means. The zero-\(B\) part is \(c_\lambda^\top U_{\lambda,E}(0)\), with \(c_\lambda=q_E+D_E q_E/\lambda\) by the extinction-conditioned generation law (or the marked-child expectation at the root). Let
\[
 P_h=\lim_{\lambda\downarrow\lambda_c}(\lambda-\lambda_c)^h(I-D_E^\top/\lambda)^{-1}.
\]
It exists by the finite Jordan form and is nonzero and entrywise nonnegative, the latter by the nonnegative geometric series for each \(\lambda>\lambda_c\). Hence the coefficient of \((\lambda-\lambda_c)^{-h}\) in the mean clock is
\[
 K=c_{\lambda_c}^\top P_h z_c.
\]

For strict positivity, some fixed coordinate has a finite-tree expected cost of order at least \((\lambda-\lambda_c)^{-h}\), because
\[
 \left(\mathbb E_b[J_\lambda;\text{extinction}]\right)_{b\in E}
       =(I-D_E/\lambda)^{-1}c_\lambda .
\]
This follows from the same depth expansion when every positive-depth vertex is extinct; \(c_\lambda\) has strictly positive coordinates and the leading transpose pole is nonzero nonnegative. As in the original slow-phase proof, expose that coordinate as an attached finite trap by following a supported path of marked child types from a branching list and taking its last branching list. One sibling of its selected child can survive; the selected child follows the remaining prescribed unary lists into the pole-attaining extinction type. These conditions have fixed positive probability, independent of \(\lambda\); the root list length is fixed, the surviving root density is uniformly bounded below, and each unary link multiplies the downstream finite cost by \(\lambda^{-1}\). Thus the mean clock is bounded below by a positive constant times the full pole, giving \(K>0\). Since the speed is the reciprocal of the mean clock, this proves the equivalent.

## 3. Every positive integer exponent occurs

Fix \(h\ge1\). Type \(O\) always has two \(O\) children and one child of type 1. For each type \(i=1,\ldots,h\), let its offspring be one child of type \(i\) with probability \(1/4\), one of type \(i+1\) with probability \(1/4\) if \(i<h\), one of type \(O\) with probability \(1/4\), and no offspring in the remaining probability. Type \(O\) is immortal, the finite types can all die, and the full mean type graph is irreducible and supercritical. The restricted extinction Jacobian on the finite types is upper bidiagonal with diagonal and every superdiagonal entry \(1/4\), a single Jordan block of order \(h\). Thus the positive threshold is \(1/4\) and the speed turns on at exactly power \(h\).

The two-sided-order mechanism and all-powers example were independently identified in a same-campaign follow-up; the exact coefficient above uses a separate compactness and on-support argument. No additional ranked result is claimed.
