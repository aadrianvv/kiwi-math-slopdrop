# A fixed-step grid with persistent relative gaps is distributionally efficient only on a null set

Proof companion, 18 December 2026; independently checked by a second internal reader. This sharpens the compact-interval and Baire-category obstruction in the [efficient limit-law note](pasupathy-fixed-geometric-step-efficient-limit-law-obstruction.md), in the same model for [Pasupathy, Honnappa and Hunter (2019), Question 2, p. 309](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0046#page=3). The new claim is Lebesgue nullity, not just meagreness. The drift proof keeps their bounded inverse-step energy but works at the observable sample mean under every prior, rather than requiring a uniform interior for a truncated posterior. There is no uniform-integrability hypothesis.

**Theorem.** Let \(g_0>g_1>\cdots\downarrow0\) be a fixed grid and \(Z_i\) independent \(N(\theta,\sigma^2)\), with \(\sigma>0\) fixed. From a fixed start, let the raw iterate satisfy
\[
 X_{k+1}=(1-h_k)X_k+h_kZ_{k+1},\quad h_k\in\{g_j:j\ge0\},\quad h_{k+1}\le h_k .
\]
The step at count \(k\) may use all first \(k\) observations and an independent seed. If \(g_{j+1}/g_j\) does not tend to \(1\), then for every such algorithm the set of \(\theta\in\mathbb R\) for which
\[
 \sqrt k(X_k-\theta)\Longrightarrow N(0,\sigma^2)
 \tag{1}
\]
is Lebesgue null. In particular this holds for every fixed geometric grid, even if levels are skipped adaptively. If \(g_{j+1}/g_j\to1\), a deterministic nonincreasing schedule gives (1) for every \(\theta\). Only the raw outputs at all sample counts are considered.

## 1. The observable sample mean cannot be tracked along all counts

Rescale \(X,Z,\theta\) by \(\sigma\) to take \(\sigma=1\). Give \(\Theta\) any prior independent of the Gaussian observation noise and the seed; write \(D_k=X_k-\bar Z_k\), \(R_k=\bar Z_k-\Theta\). In this section the prior need not have a density: \(\mathbb E R_k^2=1/k\) exactly, and \(G_{k+1}=Z_{k+1}-\Theta\) is standard Gaussian independent of \((\Theta,\mathcal F_k)\), where \(\mathcal F_k\) contains the observations through count \(k\) and the seed. The recursion is
\[
 D_{k+1}=(1-h_k)D_k+(h_k-c_k)(G_{k+1}-R_k),\qquad c_k=\frac1{k+1}.
 \tag{2}
\]
We show that \(\sqrt kD_k\) cannot converge to zero in joint probability.

Choose \(\rho<1\) and infinitely many \(j\) with \(g_{j+1}/g_j\le\rho\). Write \(m=g_j^{-1}\), \(\delta=(1-\rho)/8\), \(u=\lceil(1+\delta)m\rceil\), \(w=\lfloor(1+2\delta)m\rfloor\). For \(u\le k\le w\), an allowed \(h\) either has \(kh\ge1+\delta\) or has \(kh\le(1+2\delta)\rho\le1-\delta\). Thus for large \(m\), \(|h-c_k|\ge c_\rho/m\). With \(\kappa=\max(h,1/m)\), this implies
\[
 c\,\kappa\ \le s^2:=(h-c_k)^2/\kappa\ \le \kappa,
 \tag{3}
\]
with \(c>0\) depending on \(\rho\): use \(\kappa\le2/m\) for \(h\le2/m\), and \(h-c_k\ge h/2\) otherwise. The upper bound uses \(\max(h,c_k)\le\kappa\).

For \(f(x)=1-e^{-x^2}\) and \(\kappa_k=\max(h_k,1/m)\), use
\[
 B_k=(m\kappa_k)^{-1} f(D_k/\sqrt{\kappa_k}).
\]
This is nonnegative and bounded by one. Both factors are nondecreasing when \(\kappa_k\) decreases with \(D_k\) held fixed. We can therefore lower-bound the next energy by keeping \(\kappa_k\) fixed even if the algorithm shrinks after observing \(Z_{k+1}\).

For a standard normal \(G\) put \(f_s(y)=\mathbb E f(y+sG)=1-(1+2s^2)^{-1/2}e^{-y^2/(1+2s^2)}\). With \(x=D_k/\sqrt{\kappa_k}\), \(y=(1-h_k)x\) and \(s=(h_k-c_k)/\sqrt{\kappa_k}\), there are constants \(b>0\), \(C<\infty\), \(\epsilon_0>0\) depending only on \(\rho,g_0\) such that
\[
 f_s(y)-f(x)\ge -C\kappa_k\quad\hbox{always},\qquad
 f_s(y)-f(x)\ge b\kappa_k\quad\hbox{if }|x|\le\epsilon_0.
 \tag{4}
\]
For the global bound the noise costs at most \(\|f''\|_\infty s^2/2\), and scaling from \(x\) to \((1-h_k)x\) costs \(O(h_k)\) uniformly: differentiate \(f(ax)\) for \(a\in[1/2,1]\) when \(h_k\le1/2\), and use \(0\le f\le1\) otherwise. For small \(x\) the variance derivative of \(f_s(y)\) is bounded below by a positive constant on \(|y|\le1/2,\ 0\le s^2\le\max(g_0,1)\). This and (3) give a positive multiple of \(\kappa_k\); the scaling cost is at most \(2h_kx^2\), which can be absorbed by choosing \(\epsilon_0\) small.

It remains to include the shift \(d=-(h_k-c_k)R_k/\sqrt{\kappa_k}\) in (2). The first two derivatives of \(f_s\) are bounded uniformly in \(s\), and \(f_s'(0)=0\). For \(0<\epsilon\le\epsilon_0\), let \(p_k=\mathbb P(|x|>\epsilon)\). Taylor's theorem, \(|y|\le (1+g_0)|x|\), and \(|d|\le\sqrt{\kappa_k}|R_k|\) give
\[
 \mathbb E\frac{|f_s(y+d)-f_s(y)|}{m\kappa_k}
 \le\frac{C(\epsilon+\sqrt{p_k})}{m}+\frac{C}{m^2}.
 \tag{5}
\]
Indeed the first-order term is bounded by \(C(\epsilon+1_{\{|x|>\epsilon\}})|R_k|/(m\sqrt{\kappa_k})\) and the second by \(CR_k^2/m\); apply Cauchy–Schwarz with \(\mathbb E R_k^2=1/k\), \(k\ge m\), \(\kappa_k\ge1/m\). Independence of \(R_k\) and the step is neither used nor true in general.

Condition on \((\Theta,\mathcal F_k)\) in (2), apply (4) and (5), and then average. The result is
\[
 \mathbb E(B_{k+1}-B_k)\ge \frac{b}{m}
   -\frac{C(\epsilon+\sqrt{p_k}+p_k)}{m}-\frac{C}{m^2}.
\]
If \(\sqrt kD_k\to0\) in probability, then \(|x|\le\sqrt k|D_k|\) gives \(\max_{u\le k\le w}p_k\to0\) for each fixed \(\epsilon>0\). Choose \(\epsilon\) so small that \(C\epsilon<b/4\), and sum over the block of asymptotic length \(\delta m\). Nonnegativity at \(u\) gives \(\liminf\mathbb E B_{w+1}\ge b\delta/2>0\). But \(B_{w+1}\le f(\sqrt{w+1}D_{w+1})\to0\) in mean under the prospective convergence, a contradiction.

## 2. Lebesgue density converts distributional efficiency into tracking

The set in (1) is Borel. Indeed, for each count and bounded continuous test, the expectation is continuous in \(\theta\), by translating the test's argument and the Gaussian observation density (the estimator as a function of the observations and seed is fixed). Weak convergence can be tested by a countable convergence-determining class. If this set has positive measure, let \(S\) be a bounded Borel subset of it of positive measure, and put the prior \(\Theta\) uniform on \(S\).

Given \(\mathcal F_k\), the posterior of \(\Theta\) is \(N(\bar Z_k,1/k)\) conditioned to lie in \(S\). For Lebesgue-almost every \(\theta\in S\), the mass that the unconditioned normal puts outside \(S\) tends to zero in observation probability under this \(\theta\). To see this take a Lebesgue density point \(\theta\) of \(S\) and restrict to the event \(|\sqrt{k}(\bar Z_k-\theta)|\le C_1\), whose complement has fixed normal tail as small as desired. A normal draw written \(\bar Z_k+v/\sqrt k\), \(|v|\le C_2\), falls outside \(S\) with probability at most a constant times
\[
 \sqrt k\left|S^c\cap\big[\theta-(C_1+C_2)/\sqrt k,\ \theta+(C_1+C_2)/\sqrt k\big]\right|=o(1).
\]
The remaining normal tail is made small by \(C_2\). Since this discarded mass is bounded by one, its expectation under the prior mixture tends to zero. Total variation between the standard normal and the conditional law of \(\sqrt k(\bar Z_k-\Theta)\) is precisely the discarded mass.

Thus for each real \(t\), conditioning on \(\mathcal F_k\) and using measurability of \(D_k\) gives
\[
 \mathbb E e^{it\sqrt k(X_k-\Theta)}
 =e^{-t^2/2}\mathbb E e^{it\sqrt kD_k}+o(1).
\]
By (1) on \(S\) and bounded convergence over the prior, the left side tends to \(e^{-t^2/2}\). Its nonzero limit factor gives \(\mathbb E e^{it\sqrt kD_k}\to1\) for every \(t\); Lévy's continuity theorem yields convergence to zero in probability. This contradicts Section 1 and proves nullity.

## 3. The dense-ratio converse and scope

When \(g_{j+1}/g_j\to1\), choose the smallest grid point \(h_k\ge1/(k+1)\) once that target is at most \(g_0\), and use \(g_0\) earlier. This schedule is nonincreasing and \((k+1)h_k\to1\). In particular \(0<h_k<1\) for all sufficiently large \(k\). The bias is \(O(k^{-1})\) by the deterministic product bound from \(h_k\ge1/(k+1)\). For \(v_k=k\operatorname{Var}(X_k)\) at unit noise,
\[
 v_{k+1}=a_kv_k+b_k,\qquad
 a_k=(1+1/k)(1-h_k)^2,\qquad b_k=(k+1)h_k^2 .
\]
Here \(1-a_k\sim k^{-1}\), \(b_k/(1-a_k)\to1\). Comparison with the constants \(1\pm\epsilon\) after large \(k\), and \(\prod a_k=0\) on each infinite tail, give \(v_k\to1\). The outputs are Gaussian for this deterministic schedule, so (1) follows.

The original question is about the raw fixed-drop adaptive method. The [MSE obstruction](pasupathy-fixed-geometric-step-cramer-rao-obstruction.md) separately covers the mean-square formulation, and the [limit-law note](pasupathy-fixed-geometric-step-efficient-limit-law-obstruction.md) supplies the complementary meagreness result. Neither a stopped output nor an averaged iterate is constrained by the statement here. The deterministic finite-horizon risk results in [Ge, Kakade, Kidambi and Netrapalli, NeurIPS 2019](https://proceedings.neurips.cc/paper_files/paper/2019/hash/2f4059ce1227f021edc5d9c6f0f17dc1-Abstract.html) concern different efficiency and information regimes, not this weak-limit obstruction.
