# Three cover-time regimes for dense fibers over an arbitrary finite transitive macrograph

Let \(R\) be any fixed finite connected simple vertex-transitive graph on \(\ell\ge2\) vertices, with degree \(d\), (unweighted continuous edge-rate-one) Laplacian \(L_R\), and inverse \(L_R^+\) on the orthogonal complement of constants. Blow each vertex into a clique on the colors \(\mathbb Z/m\mathbb Z\). For each \(R\)-edge join the two cliques by the distinct cyclic matchings indexed by a symmetric set \(S_m=-S_m\) of \(k=k_m\) shifts. Suppose \(k\to\infty\), \(k\log m=o(m)\). These graphs are simple and vertex transitive: macro automorphisms and common color translations act, and symmetry of the shift set ensures no orientation of a macro edge was chosen. For example take \(\pm1,\dots,\pm\lfloor k/2\rfloor\) and add zero if \(k\) is odd.

Use the clock of rate \(1/m\) per edge in the formulas below, and let \(C_m\) be the cover time, \(n=\ell m\), \(\tau_0=\mathbb E_\pi T_y\) the common stationary mean hitting time. The standard simple random walk time unit multiplies these times and the displayed deterministic centers/scales by \((m-1+dk)/m\); all conclusions hold also for its jump count with centers/scales in those units.

* **Fast exchange**, \(k/\log m\to\infty\): \((C_m-\tau_0\log n)/\tau_0\) converges to the standard Gumbel.
* **Critical exchange**, \(k/\log m\to c\in(0,\infty)\): let \(Z\) be centered Gaussian with covariance \(2L_R^+/c\), and put \(b_c=\operatorname{tr}(L_R^+)/(\ell c)\). At the literal Aldous–Fill centering and scale the limiting distribution function is
  \[
  \lim\mathbb P\big((C_m-\tau_0\log n)/\tau_0\le x\big)
    =\mathbb E\exp\!\left[-e^{-x}\frac1\ell
                           \sum_{i=1}^{\ell}e^{-Z_i-b_c}\right].
  \tag{1}
  \]
  The random multiplier has mean one and is not constant, so the limit differs from the standard Gumbel.
* **Slow exchange**, \(k/\log m\to0\): if \(Z^0\) is centered Gaussian with covariance \(2L_R^+\), then
  \[
     \frac{C_m-\ell m\log m}{\ell m\sqrt{\log m/k}}
          \ \Longrightarrow\ \max_{1\le i\le\ell}(-Z_i^0).           \tag{2}
  \]
  In this case \((C_m-\tau_0\log n)/\tau_0\to-\infty\) in probability; using the original centering instead of the center in (2) would bury these Gaussian-maximum fluctuations.

All regimes have the uniform nearly constant mean hitting times of hypothesis (a) in [Aldous–Fill, 1994, Theorem 7.9 and following remark](https://www.stat.berkeley.edu/users/aldous/RWG/Book_Ralph/Ch7.S1.html). This extends the two-clique critical counterexample already in the same research package, not an additional solution of the same question. Their Example 7.7 is the close original antecedent for a two-scale product and studies a different expectation regime; [Berestycki–Hermon–Teyssier](https://arxiv.org/abs/2202.02255) give a bounded-degree diameter criterion and a cycle–expander non-Gumbel example, not these explicit limits.

## 1. Exact graph dynamics and spectrum to the required precision

All graph edges running at rate \(1/m\) are equivalently constructed with independent rate-one horizontal refreshes to independent uniform colors (the self-refresh is invisible) and macro jumps along each incident \(R\)-edge at rate \(q=k/m\). The latter carry an independent uniform color shift from \(S_m\). The macro chain \(B\) has generator \(-qL_R\) and is independent of the horizontal clock and its labels.

Let \(L\) be the positive generator on the full graph. On the macro-only subspace it is \(qL_R\), and on the invariant orthogonal subspace of zero color mean in every clique it is \(I+L_v\), with \(L_v\) the vertical positive Laplacian, \(0\le L_v\le 2dq I\). Invariance follows because each shift permutes colors; the norm bound follows from the symmetric normalized vertical transition operator. In particular
\[
 \tau_0=\operatorname{tr}L^+
       =\ell(m-1)+q^{-1}\operatorname{tr}L_R^+ + O_R(mq).
                                                                    \tag{3}
\]
Indeed each \((1+\lambda)^{-1}\) for the color subspace is \(1+O_R(q)\). The hitting-time Poisson equation gives \(\mathbb E_xT_y=\tau_0-n(L^+)_{xy}\), with flat diagonal by transitivity. For \(x\ne y\), the color projection has entries at most \(1/m\) in absolute value, the error on its range has operator norm \(O_R(q)\), and a macro entry of \(L^+\) is \((L_R^+)_{ij}/(mq)\). Consequently \(n|(L^+)_{xy}|=O_R(1+mq+q^{-1})=o(m)\) for distinct states. This proves the claimed hypothesis (a). The relaxation time equals \(1/(q\lambda_2(R))\) for large \(m\).

## 2. Macro occupation and inherited marks

Write \(A_i(t)\) for the time spent in macrostate \(i\) by time \(t\), and \(N_i(t)\) for its number of horizontal refreshes. Given the macro path, all horizontal color counts in distinct state–color pairs are independent Poisson of mean \(A_i(t)/m\) in fiber \(i\). For every deterministic \(t\sim\ell m\log m\), the finite-state additive-functional CLT gives
\[
 \left(\frac{A_i(t)-t/\ell}{m\sqrt{\log m/k}}\right)_{i=1}^{\ell}
               \Longrightarrow N(0,\,2L_R^+).                       \tag{4}
\]
Indeed after accelerating the macro clock by \(q\), integrate centered indicators over time \(qt\to\infty\). Their per-unit-time asymptotic covariance under the uniform invariant law is \(2L_R^+/\ell\), by the finite reversible Poisson equation and its martingale CLT (the integrated correlations are \(\int_0^\infty(e^{-sL_R}-\Pi)\,ds=L_R^+\)). The bounded Poisson corrector contributes \(o(\sqrt{qt})\) and the stationary mean brackets follow from the finite chain’s ergodic theorem, for every starting macrostate. Scaling by \(q^{-1}\sqrt{qt}/(m\sqrt{\log m/k})\to\sqrt\ell\) gives (4).

Condition now also on horizontal event times and vertical shifts, leaving the independent color labels unobserved. Let \(M_i\) be the number of missing colors in the horizontal list of fiber \(i\), with conditional mean \(a_i=m(1-1/m)^{N_i(t)}\) and variance at most \(a_i\), since distinct missing-color indicators have nonpositive covariance \((1-2/m)^{N_i}-(1-1/m)^{2N_i}\). Let \(J\) count the macro jumps. Each initial or inherited entry color is either a translate of the initial deterministic color or a translate of the label of one past horizontal refresh; that label depends in its index only on the clocks. If that chosen label lies in the destination fiber’s horizontal list, drop it when testing for an absent color. All other horizontal labels there are independent of this entry color. Thus the number of horizontally missing colors rescued by some entry in fiber \(i\) has conditional expectation at most
\[
 (J+1)(1-1/m)^{(N_i(t)-1)_+}
           \le \frac{J+1}{m(1-1/m)}\,a_i .                           \tag{5}
\]
No independence between entries is used. Because \(J=O_{\mathbb P}(k\log m)=o_{\mathbb P}(m)\), (5) controls rescues relatively to the missing expectation even when the latter diverges. In particular on events with \(a_i\) large, Chebyshev and Markov bound the conditional probability of covering \(i\) by \(4/a_i+2(J+1)/(m(1-1/m))\). Finally \(N_i(t)-A_i(t)=O_{\mathbb P}(\sqrt{m\log m})=o_{\mathbb P}(m)\) by the conditional Poisson variance; these estimates are simultaneous over the fixed number of fibers.

## 3. Limits and centering

In the fast and critical cases take \(t=\ell m(\log n+x)\). Formula (4) makes \((A_i(t)-t/\ell)/m\) tend respectively to 0 or to \(Z\). Conditional on just the macro path, the probability of no missing horizontal marks is
\(\prod_i(1-e^{-A_i(t)/m})^m\). Since \(m e^{-A_i/m}=\ell^{-1}e^{-x-(A_i-t/\ell)/m}\), these probabilities give the standard Gumbel in the fast case and the right side of (1) without \(b_c\) in the critical case. For both, all \(a_i\) are tight by the concentration of \(N_i-A_i\), and (5) implies that the probability of any rescue tends to zero (bound it by the minimum of one and the conditional expected total). Now
\[
 \left(\frac{\tau_0}{\ell m}-1\right)\log n
   = \frac{\operatorname{tr}L_R^+}{\ell}\frac{\log n}{k}
                +O_R((1/m+q)\log n).
\]
The right side tends respectively to 0 and to \(b_c\), and \(\tau_0/(\ell m)\to1\), giving the stated center and scale. The Gaussian lives on the sum-zero space, with nondegenerate covariance there. By transitivity \(\operatorname{Var}Z_i/2=b_c\), so the random multiplier in (1) has mean one; its nonconstancy follows because \(\sum e^{-Z_i}\) is nonconstant on the sum-zero space. Strict Jensen then proves the non-Gumbel claim.

In the slow case write \(b=m\sqrt{\log m/k}\), so \(b/m\to\infty\), and take \(t=\ell m\log m+\ell bx\). The vector \(((A_i(t)-m\log m)/b)_i\) tends to \(x\mathbf1+Z^0\), by (4). On the event all coordinates exceed any fixed \(\varepsilon>0\), the horizontal coupon probability of any omission tends to zero, since each \(m e^{-A_i/m}\le e^{-\varepsilon b/m}\). On the event at least one coordinate is below \(-\varepsilon\), its conditional mean \(a_i\) grows without bound in probability: \(N_i-A_i=o_{\mathbb P}(m)\) and \(\log a_i=\log m-N_i/m+o_{\mathbb P}(1)\) since \(N_i=O_{\mathbb P}(m\log m)\). The bound after (5) on that fiber then rules out cover with probability tending to one. The bands of width \(\varepsilon\) around each threshold can be discarded as \(\varepsilon\downarrow0\) since all Gaussian coordinates are continuous. This proves (2). In (3) the centering term \(q^{-1}\operatorname{tr}L_R^+\log n\) is asymptotic to \(m(\log m/k)\operatorname{tr}L_R^+\), which dominates \(\ell b\). The difference \(\ell m\log n-\ell m\log m\) and the remainder terms of (3) multiplied by \(\log n\) are negligible against it. Thus the original Gumbel normalization diverges to \(-\infty\).

Actual jumps have constant rate \(\rho_m=(m-1+dk)/m\), so a rate-one exponential simple walk is obtained by multiplying times by this constant. On the latter clock the difference from the discrete step count is \(o_{\mathbb P}(m)\): the independent exponential clock has mean-square difference equal to the expected step count, which is \(O_R(m\log m)\) by Matthews and the uniform hitting means above. Both fluctuation scales are at least of order \(m\), so the same limits transfer.
