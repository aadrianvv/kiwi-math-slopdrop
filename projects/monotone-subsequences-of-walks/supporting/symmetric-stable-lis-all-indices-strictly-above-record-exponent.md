# Every non-Gaussian symmetric stable walk beats the \(\sqrt N\) LIS exponent

Let \(S\) be a real walk with iid increments of a nondegenerate **strictly** \(\alpha\)-stable law, \(0<\alpha<2\), with jumps of both signs in its stable Lévy process. Strict stability here means \(S_n\stackrel d=n^{1/\alpha} S_1\) with no centering. Let \(\rho=\Pr(S_1>0)\in(0,1)\). For \(r>0\) let \(L_N(r)\) be the longest subsequence of \(S_0,\dots,S_{N-1}\) with successive increases at least \(r\); the ordinary strict LIS dominates it.

**Theorem.** For each such law there is \(\epsilon>0\), independent of the fixed margin \(r>0\), such that
\[
  \mathbb E L_N(r)\ \gtrsim_{\mathrm{law},r} N^{\,\rho(1+\epsilon)},\qquad
  \liminf_{N\to\infty}\frac{\log L_N(r)}{\log N}\ge\rho(1+\epsilon)
                           \quad\text{almost surely}.                              \tag{1}
\]
In particular every symmetric index \(0<\alpha<2\), not just small indices, gives an exponent strictly above \(1/2\), even with a fixed positive margin. For \(1<\alpha<2\) no existence of the ordinary exponent is asserted.

**Biased Cauchy scope.** If the increment has unit-scale Cauchy law of location \(\mu\in\mathbb R\), then it is strictly 1-stable in the stated sense and \(\rho(\mu)=\tfrac12+\arctan(\mu)/\pi\). For every fixed \(\mu\) the ordinary and fixed-margin logarithmic mean and almost-sure exponents exist, agree, and satisfy
\[
                            \rho(\mu)<\beta(\mu)<1.                                 \tag{2}
\]
This does not evaluate \(\beta(\mu)\). The Gaussian endpoint \(\alpha=2\) and strictly stable laws with no positive jumps are not covered by the strict-gain argument.

**Positioning.** [Pemantle–Peres, *Non-universality for longest increasing subsequences of a random walk*, Theorem 6.1](https://arxiv.org/pdf/1602.02207#page=9) prove a strict gain for sufficiently small stable indices, using dominance by a single very large jump. Here the gain holds for all symmetric indices, by retaining a large completed ladder height as space for a later chain buried in a still-killed excursion. The clipped-reward amplification is the method of the [main planar greedy improvement P5e](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/supporting/walks/planar-lower.md) in a different stable one-dimensional setting. [Mendonça, §VII of arXiv:2605.29185v2](https://arxiv.org/pdf/2605.29185v2#page=8) specifically suggests the biased Cauchy model and notes its drift-dependent record exponent; the separate conclusion (2) goes beyond that record benchmark. Targeted searches did not locate the all-index lower bound or the biased Cauchy exponent theorem.

## 1. Killed-path inputs with correct height and time scales

Write \(\tau_0=\inf\{j\ge1:S_j>0\}\) and \(\tau=\inf\{j\ge1:S_j\ge1\}\), with \(H=S_\tau\). Strict stability and continuity give \(\Pr(S_j>0)=\rho\) and zero tie probability. The Sparre Andersen–Spitzer identity therefore gives
\[
   \sum_{n\ge0}\Pr(\tau_0>n)z^n
    =\exp\left[\sum_{j\ge1}\frac{z^j}{j}\Pr(S_j\le0)\right]
    =(1-z)^{-(1-\rho)} ,
\]
so \(\Pr(\tau_0>n)=\Gamma(n+1-\rho)/(\Gamma(1-\rho)\Gamma(n+1))\asymp n^{-\rho}\). This is the strict record waiting-time exponent. The unit-threshold time obeys the same order: one has \(\tau\ge\tau_0\), and prepending an independent step at most \(-1\) to \(n\) steps which stay below 1 gives
\[
                    \Pr(X_1\le-1)\Pr(\tau>n)\le\Pr(\tau_0>n+1).
\]
In particular all the successive unit-threshold ladder trials are finite almost surely.

We need a deep endpoint **conditional on the killed path not having crossed**. The meander invariance principle of [Chaumont–Doney, Theorem 6 and (4.16)](https://arxiv.org/pdf/0903.3705#page=18), applied to \(-S\), gives convergence of \(-S_n/n^{1/\alpha}\) under \(\tau_0>n\) to a finite strictly positive meander endpoint. The strict and weak discrete conditioning are identical here by continuity. The strictly stable Lévy process has both signs regular at zero: its positive and negative sign probabilities at every time are fixed and strictly positive, and the germ zero–one law then makes the instantaneous entrance into each open half-line almost sure (equivalently apply the Rogozin criterion in the same paper). It does not drift to either infinite endpoint, again by those constant sign probabilities. This verifies the meander hypotheses, including for Cauchy location drift. The usual rescaled walk convergence here can also be realized by sampling the same strictly stable Lévy process on mesh \(1/n\), with \(J_1\) convergence. The terminal evaluation is continuous in \(J_1\).

Consequently for some fixed \(0<b<B<\infty\), all large \(n\) have a fixed positive conditional probability of \(-S_n/n^{1/\alpha}\in[b,B]\). Given any large fixed \(D>0\), choose \(A_0\) so large that \(b A_0^{1/\alpha}>D\) and \(m_R=\lceil A_0 R^\alpha\rceil\) is always large enough, \(R\ge1\). With a fixed \(D'>D\) absorbing the upper endpoint and rounding, this yields
\[
 \Pr(\tau_0>m_R,\ -D'R\le S_{m_R}\le-DR)\ge c_{D,D'}R^{-\alpha\rho}.                \tag{3}
\]

We also claim, for any fixed sufficiently large \(L\),
\[
                                 \Pr(H\ge LR)\ge c_L R^{-\alpha\rho}.               \tag{4}
\]
Use the deep event of (3). Put \(N_R=\lfloor R^\alpha\rfloor\) and consider the next \(N_R\) increments. For any one index in that block, require that increment to exceed \((L+D'+D)R\), and require the partial sums of the other \(N_R-1\) increments, in their chronological order, to stay within \(DR/4\) of zero. For large enough fixed \(D\) the latter event has probability at least \(1/2\), uniformly in \(R\): by self-similarity the normalized partial sums are samples of the limiting stable path at times up to one, whose supremum on that compact interval is almost surely finite. The designated jump has probability at least \(c R^{-\alpha}\) by the stable right tail. To justify just this lower estimate, separate from the Lévy process all positive Poisson jumps larger than twice the tested level. The independent remainder on a unit interval is tight as that level tends to infinity, since the removed process is zero with probability tending to one. Exactly one removed jump and a remainder greater than minus the level have probability bounded below by a constant times the jump intensity, of order \(R^{-\alpha}\). Constants can be decreased on bounded \(R\).

The events for distinct designated indices are disjoint: every other individual increment has magnitude at most \(DR/2\), by the partial-sum bound. Thus their union has probability bounded below independently of \(R\). Before the designated jump the path is below zero even with the whole negative starting value in (3); immediately after it the value exceeds \(LR\). It is therefore the actual first crossing of level 1, not just a large unconditional increment in an unknown slab. Some of these sufficient events constrain increments after that crossing, which is harmless for this lower bound; the resulting ladder-height event in (4) itself is measurable on the stopped slab.

## 2. A later hidden chain funded by an earlier record jump

Let \(T_0=0\) and \(T_{i+1}\) be the first \(j>T_i\) with \(S_j-S_{T_i}\ge1\). The stopped slabs between these times, translated to their own starts, are iid. By the upper tail bound on \(\tau\), truncating each wait at \(A k^{1/\rho}\) and applying a union bound plus Markov gives
\[
                  \Pr(T_k>A k^{1/\rho})\le C A^{-\rho}\qquad(A\ge1).
\]
Indeed the truncated mean is \(O((A k^{1/\rho})^{1-\rho})\). With \(R=k^{1/(\alpha\rho)}\) it follows that for large fixed \(C_0\)
\[
                     \Pr\big(\max_{j\le T_k}|S_j|>C_0R\big)\le1/16,                \tag{5}
\]
uniformly in \(k\): first bound \(T_k\) by a large fixed multiple of \(k^{1/\rho}\), then use the compact-time supremum of the scaled stable path.

Let \(F_k\) be the maximum number of **increases** in a unit-margin chain anchored at both times 0 and \(T_k\). Then \(F_k\ge k\) and anchored chains concatenate additively across adjoining slabs. For \(0<\epsilon\le1/10\), put \(V_k=k^{1+\epsilon}\) and \(p_k=\mathbb E\min(F_k,V_k)/V_k\). When \(p_k\ge1/4\), \(\Pr(F_k\ge V_k/8)\ge1/8\); together with (5), the event of this reward and the range cap has probability at least \(1/16\).

Choose \(D>64C_0\) large enough for the height lemma, and fix \(D'\) and \(m_R\) as in (3), followed by \(L>D'+32C_0+2\). The following two tests use disjoint groups of the original iid stopped slabs.

* Among the first \(k\) slabs, require one of height at least \(LR\). By (4) each trial has probability at least \(c/k\), so this happens with probability bounded below.
* Among the next \(k\) slabs, require a special slab. Starting at its own baseline, require (3), so by its deterministic internal time \(m_R\) it is still killed below the original threshold and lies in \([-D'R,-DR]\) relative to baseline. Then restart at this deep point and realize **32 successive blocks of \(k\) fresh unit-threshold ladder trials relative to their own starts**, each with an anchored chain of \(V_k/8\) increases and range at most \(C_0R\). Given the successful deep prefix, the strong Markov property gives probability at least \(16^{-32}\) for these tests. Throughout all their paths the value relative to the original baseline is in \([-(D'+32C_0)R,-(D-32C_0)R]\), hence below the original threshold. The whole special event is a test of the stopped slab: if its original crossing intervenes, mark failure without reading subsequent increments; simultaneous success of the relative trials automatically precludes that early crossing. This gives probability at least \(c'/k\) on each original slab. The \(k\) tests are independent and independent of the first group's test.

When both groups succeed, the earlier ladder height makes the special slab's baseline at least \(LR\) above the original time-zero point. The whole inserted chain is thus more than one above time zero, while its values are more than one below the special slab's baseline and hence more than one below its closing record. All subsequent original ladder heights are positive, so time \(T_{2k}\) may be appended, and the original time zero may be prepended. The 32 inner anchored chains alone give \(4V_k\) increases. We have therefore proved the bonus bound
\[
                    \Pr(F_{2k}\ge4V_k)\ge\delta>0
                    \qquad\text{whenever }p_k\ge1/4,                               \tag{6}
\]
with \(\delta\) depending on the law but independent of \(k\) and \(\epsilon\).

## 3. Clipping, amplification, and the Cauchy exponent

For three successive \(k\)-slab blocks let \(Z_i\) be their individual anchored rewards clipped at \(V_k\). Always \(\min(F_{3k},V_{3k})\ge Z_1+Z_2+Z_3\) by concatenation. Apply (6) to **the last two** blocks, independently of \(Z_1\). On that event the left side equals \(V_{3k}\) because \(3^{1+\epsilon}<4\); its excess over the right side is at least \(V_k-Z_1\). Therefore
\[
                    p_{3k}\ge\frac{3p_k+\delta(1-p_k)}{3^{1+\epsilon}} .
\]
Choose \(0<\epsilon\le1/10\) so that \(3^\epsilon\le1+\delta\) and \(\rho(1+\epsilon)<1\). The displayed right side is increasing in \(p_k\) and at \(1/4\) is at least \(1/4\). Since \(p_1=1\), this inducts along powers of three. For every such \(k\), with probability at least \(1/16\), both \(F_k\ge k^{1+\epsilon}/8\) and \(T_k\le A k^{1/\rho}\) for one fixed large \(A\). Taking the largest such \(k\) whose observation horizon fits into \(N\) proves the stated power as a constant-probability lower bound and hence in expectation for unit margin. For general fixed \(r\), retain every \(\max(1,\lceil r\rceil)\)-th item to get the same exponent. For the almost-sure lower exponent, take \(N=2^j\) and try the same lower event independently in \(2^{\lfloor\sqrt j\rfloor}\) consecutive blocks with \(N^{1-o(1)}\) observations each. The failure probability is summable, so Borel–Cantelli and monotonicity between dyadic sizes prove (1).

In the unit-scale Cauchy location family, the density of a \(t\)-step displacement is \(p_t(x)=t/[\pi(t^2+(x-\mu t)^2)]\asymp_\mu t/(t+|x|)^2\) uniformly in \(x,t>0\). Thus the [fixed-index bridge argument](stable-walk-lis-fixed-index-exponent.md) applies without change in its comparisons: scaling is exact, the bridge likelihood on a confined prefix has a uniform lower bound by these density estimates, and the confinement follows from the compact-time supremum of the location-shifted stable process. At time horizon \(n\) the expected visits to each fixed-width interval are \(O_\mu(\log n)\); restarted batches and union over first interior visits bound simultaneous occupancies by \(O_\mu(\log^2 n)\). Hence the fixed-margin supermultiplicativity and the logarithmic thinning argument give the common ordinary and fixed-margin exponent in mean and almost surely as in that proof. Its strict upper loss from one also applies: in the three-block argument the negative connector still has fixed positive probability of lying below any fixed negative multiple of the scale, and each confined high-score outer block still has fixed positive probability. The strict lower inequality in (2) is now exactly (1) with \(\rho=\tfrac12+\arctan(\mu)/\pi\).
