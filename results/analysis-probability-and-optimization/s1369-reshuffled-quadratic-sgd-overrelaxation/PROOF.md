# The exact last-iterate order for reshuffled quadratic SGD, including overrelaxation

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

Let \(H_1,\ldots,H_N\) be self-adjoint operators on a real or complex Hilbert space, with \(0\preceq H_i\preceq L I\), \(L>0\). For a common minimizer \(x_\star\), write \(f_i(x)-f_i(x_\star)=\tfrac12\langle H_i(x-x_\star),x-x_\star\rangle\), \(F=N^{-1}\sum_i f_i\). Fix \(0<\eta<2/L\) and iterate \(x_j-x_\star=(I-\eta H_{i_j})(x_{j-1}-x_\star)\). Set
\[
 D=\|x_0-x_\star\|,\quad a=\eta L,\quad \delta=2-a,\quad
 R=\max\{1,a/(2-a)\},\quad C_0=(1+\sqrt3)^2 .
\]
If \(i_1,\ldots,i_k\) is the prefix of a uniform random permutation, then at every \(1\le k\le N\), including after the entire pass,
\[
 \mathbb E\,[F(x_k)-F(x_\star)]\ \le\
 \frac{C_0R D^2}{2\eta\delta k}
 \ \le\ \frac{C_0D^2}{\eta\delta^2 k}.                         \tag{1}
\]
The same bound holds for the mean of the losses on the already visited tasks (the standard single-pass forgetting when projections fit their current tasks exactly). Under independent uniform draws with replacement the stronger bound \(3RD^2/[2\eta\delta(k+1)]\) holds for \(k\ge0\); more generally this holds for the population loss with arbitrary iid sampling weights. These are universal last-iterate, not averaged-iterate, bounds.

**Precise antecedents and scope.** [Dereziński–Dong, June 2026, arXiv:2606.29593, Theorem 3.1 and Corollary 3.2](https://arxiv.org/html/2606.29593v1#S3) prove the exact \(1/k\) last-iterate rate for iid finite-dimensional positive-contraction updates, including orthogonal-projection Kaczmarz, by a deterministic deletion/Cauchy argument. [Zhong–Zhou, November 2026, arXiv:2611.14811, §1.2 and after Corollary 2.2](https://arxiv.org/html/2611.14811v1#S1.SS2) explicitly note that this proof adapts to sampling without replacement for quadratic losses at stepsizes no larger than \(1/L\). We do not claim the rate in that range as new. [Schliserman–Koren, October 2026, arXiv:2610.25469, Theorem 2](https://arxiv.org/html/2610.25469v1#S4) prove the iid quadratic last-iterate rate for every \(\eta<2/L\) with prefactor of order \(1/(\eta\delta^3)\); their proof does not cover sampling without replacement. Zhong–Zhou's full-step single-pass theorem for general smooth convex losses has polylogarithmic loss in \(k\), and [Attia et al., §3.1 Theorem 3](https://arxiv.org/html/2507.11274v2#S3.SS1) previously obtained the \(O(k^{-1/2})\) greedy-step result for general smooth convex losses. The contribution here is the full overrelaxed interval \(1/L<\eta<2/L\) with no logarithms for without-replacement quadratics, the improved quadratic \(\delta\)-dependence, and the full operator bound below. The proof explicitly adapts Dereziński–Dong's deterministic lemma and combines it with a direct mean-square deletion estimate for the visited tasks. It does not address nonlinear projections, noninterpolating noise, or random reshuffling over many passes with a \(1/(\text{total steps})\) rate.

## 1. A deterministic signed deletion bound

Let \(B_1,\ldots,B_m\) be any finite sequence of self-adjoint contractions with \(-bI\preceq B_j\preceq I\), \(0\le b<1\), and \(R=(1+b)/(1-b)\). Write \(W=B_m\cdots B_1\), let \(O_t\) be this product with \(B_t\) omitted, and let \(A_t=O_t-W\). For all \(v\),
\[
 \left\|\sum_t A_t\right\|\le R,\qquad
 \sum_t\|A_t v\|^2\le R\|v\|^2.                                  \tag{2}
\]
For the first inequality extend scalars when necessary and consider the polynomial \(\prod_{j=m}^{1}[B_j+z(I-B_j)]\). It is contractive for \(|z|\le 1/R\): for any \(\lambda\in[-b,1]\) we have \(|\lambda+z(1-\lambda)|\le|\lambda|+(1-\lambda)/R\le1\). Its derivative at zero is \(\sum_t A_t\), so the bound follows from Cauchy's estimate. For the second, with \(v_{t-1}=B_{t-1}\cdots B_1v\), remove the contractive suffix in
\[
 \|A_t v\| \le \|(I-B_t)v_{t-1}\|.
\]
The spectral inequality \((I-B_t)^2\preceq R(I-B_t^2)\) makes the sum telescope to at most \(R(\|v\|^2-\|Wv\|^2)\).

For every bounded operator \(X\), even if nonsymmetric, expand \(O_t=W+A_t\). The two mixed terms have norm at most \(2R\|X\|\) in total. The sum \(\sum A_t^* X A_t\) has norm at most \(R\|X\|\) by testing against two vectors and using Cauchy–Schwarz with (2). Thus
\[
 \left\|\sum_{t=1}^m (O_t^*XO_t-W^*XW)\right\|\le 3R\|X\| .       \tag{3}
\]
The constants hold on all matrix amplifications by replacing each \(B_j\) by \(B_j\otimes I\).

For an exchangeable finite sequence \(B_{i_1},\ldots,B_{i_m}\), write \(W_k=B_{i_k}\cdots B_{i_1}\), \(W_0=I\), and \(\Phi_k(X)=\mathbb E W_k^* X W_k\). Each \(O_t\) has the law of \(W_{m-1}\), since all ordered subwords of length \(m-1\) are equidistributed. Averaging (3) therefore yields
\[
 \|\Phi_{k}-\Phi_{k+1}\|_{\mathrm{cb}}\le 3R/(k+1).               \tag{4}
\]
Here the completely bounded norm is the supremum over matrix amplifications; the ordinary operator norm bound suffices for (1). When \(b\uparrow1\), the factor \((1-b)^{-1}\) is necessary in (4), already for the deterministic \(B=\operatorname{diag}(1,-b)\) and the off-diagonal matrix unit \(X\). The difference on that \(X\) is \((1+b)(-b)^kX\), which at \(k\) of order \((1-b)^{-1}\) proves the assertion.

## 2. From a genuinely fresh task to the whole population

In (2)–(4) take \(B_i=I-\eta H_i\), with \(b=\max(0,a-1)\), so \(R\) agrees with the displayed value in the theorem. The fresh-task energy identity, for either sampling scheme when one more draw is available, is
\[
 \eta\delta\,\mathbb E\langle H_{i_{k+1}}W_k v,W_k v\rangle
 \le \mathbb E(\|W_kv\|^2-\|W_{k+1}v\|^2)
 \le \frac{3R\|v\|^2}{k+1},                                     \tag{5}
\]
using \(I-B_i^2=\eta H_i(2I-\eta H_i)\succeq\eta\delta H_i\) and (4) at \(X=I\). Under iid sampling the fresh task evaluates the population loss. Under a uniform permutation it only evaluates the remaining tasks. To control the visited ones, take an additional uniform \(t\in\{1,\ldots,k\}\), define \(O_t\) from the current length-\(k\) word, and pair that product with the omitted task \(i_t\). The joint law of the ordered list in \(O_t\) and the omitted index is the law of the first \(k-1\) tasks and their next new task: move the \(t\)-th index to the last position in the uniform ordered \(k\)-tuple. By (5) at time \(k-1\) and (2),
\[
 \begin{aligned}
 \big(\mathbb E\|H_{i_t}^{1/2} W_k v\|^2\big)^{1/2}
 &\le \big(\mathbb E\|H_{i_t}^{1/2}O_t v\|^2\big)^{1/2}
        +\big(\mathbb E\|H_{i_t}^{1/2}A_t v\|^2\big)^{1/2}\\
 &\le \left(\sqrt{\frac{3R}{\eta\delta k}}
            +\sqrt{\frac{LR}{k}}\right)\|v\|.
 \end{aligned}
\]
Now \(\eta L\delta=a(2-a)\le1\). Squaring gives at most \(C_0R\|v\|^2/(\eta\delta k)\) for the mean visited quadratic form. For \(k<N\), conditionally on the prefix, \(i_{k+1}\) is uniform among the other \(N-k\) rows. The population mean is the weighted combination of these two parts; for \(k=N\) it is precisely the visited mean, and only time \(k-1\) in (5) was used for that part. Put \(v=x_0-x_\star\) and divide by two. The inequality \(R\delta=\max(\delta,a)\le2\) yields the second expression in (1).

## 3. Calibration and Kaczmarz

The power \(k^{-1}\) for either sampling scheme is optimal at each fixed learning rate: take every \(H_i=(2\eta k)^{-1}I\) on the active direction, use enough copies \(N\ge k\), and choose \(k\) large enough that the curvature is at most \(L\). The loss equals \(D^2(1-1/(2k))^{2k}/(4\eta k)\). The spectral upper bound can be exactly \(L\) by adjoining an inactive coordinate. Separately, taking every \(H_i=L I\) shows that a factor of at least order \(\delta^{-1}\) in a uniform loss bound \(C D^2/(\eta k)\) is necessary as \(\delta\downarrow0\): use \(k\) of order \(\delta^{-1}\), when \(|1-a|^{2k}=(1-\delta)^{2k}\) is bounded away from zero. We do not assert sharpness of the quadratic-loss exponent \(\delta^{-2}\).

For uniform orthogonal or overrelaxed projections onto affine subspaces with a shared point, \(H_i\) is the orthogonal projection onto the normal subspace, \(L=1\), and twice the population loss is the mean squared distance to the original subspaces. In row Kaczmarz that is the mean of \(|a_i^*x-b_i|^2/\|a_i\|^2\); for equal row norms it is the usual Frobenius-normalized squared residual. If \(1<\eta<2\), this provides the no-log last-iterate guarantee for one shuffled pass with overrelaxation. Unequal row norms do not magically yield norm-proportional sampling from a uniform permutation.
