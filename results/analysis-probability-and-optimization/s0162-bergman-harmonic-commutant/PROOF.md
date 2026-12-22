# The full bounded-symbol Bergman commutant via a measurable diameter trace

Research companion, 17 December 2026, to *A counterexample to the Axler–Čučković–Rao Bergman commutant question* and its weighted-disk annex. We upgrade the continuous-symbol characterization to all bounded measurable symbols. The new input is total-variation convergence of the horizontal first-hit laws at dyadic heights. The negative answer to the 2000 question is already in the continuous paper.

Let \(J=T_{z+\bar z}\) on \(A^2(\mathbb D)\). In the upper half-disk let \((X_t,Y_t)\) solve
\[
 dX_t=\sqrt2\,dW_t^1,\qquad
 dY_t=\sqrt2\,dW_t^2-\frac{2(X_t^2+Y_t^2)}
                 {Y_t(1-X_t^2-Y_t^2)}\,dt
\]
until its first hit \(\tau\) of the open diameter. The construction and the fact that \(X_\tau\in(-1,1)\) almost surely are in §2 of the continuous-symbol paper; we retain its notation. For \(0<h<y\) write \(\tau_h\) for the first hit of height \(h\) and \(\mu_{x,y;h}\) for the law of \(X_{\tau_h}\), with \(\mu_{x,y;0}\) the exit law on the diameter. All total variation norms below are variation norms of signed measures, with no factor of \(1/2\).

**Theorem.** Each \(\mu_{x,y;0}\) is absolutely continuous with respect to Lebesgue measure. The map
\[
 g\in L^\infty(-1,1)\longmapsto
 f_g(x,y)=\int g\,d\mu_{x,|y|;0}\quad (y\ne0) \tag{1}
\]
is a unital positive linear isometric bijection onto the bounded measurable symbols \(f\), modulo equality a.e., for which \([T_f,J]=0\). Its inverse is the weak-* limit in \(L^\infty(-1,1)\) of \(f(x,h)\) as \(h\downarrow0\), using the smooth upper-half representative and extension by zero outside the horizontal disk slice. The claim is an isometry on **symbols**; no operator-norm isometry or product rule for Toeplitz operators is asserted.

## 1. A localized dyadic chain and transition estimates

Fix a compact horizontal interval \(I\Subset(-1,1)\) and \(d>0\) small enough that \(I\times[0,d]\) is contained in the open disk. Use a smooth nonnegative cutoff supported in a slightly larger disk chart and equal to one on this rectangle to extend the downward drift
\[
 b(x,y)=\frac{2(x^2+y^2)}{y(1-x^2-y^2)}
\]
to a nonnegative smooth drift \(\widehat b\) on \(\mathbb R\times(0,\infty)\), satisfying \(|\partial_x\widehat b(x,y)|\le C/y\). The upper end \(d\) is arbitrary but is fixed in the construction. For a starting height \(0<h\le d/2\), run the auxiliary diffusion \(dX=\sqrt2\,dW^1,\ dY=\sqrt2\,dW^2-\widehat b\,dt\) from \((x,h)\) until \(\sigma_h\), its first hit of \(h/2\) or \(d\). Its horizontal displacement has law \(\kappa_h(x,\cdot)\). For chaining these transitions, retain the horizontal coordinate and reset the height to \(h/2\) at either hit. If the hit was the lower one this reset does nothing; the upper reset is only a device for a global probability kernel used in the proof.

Three estimates hold uniformly in \(x\):
\[
 \mathbb E_x\sigma_h\le C h,\qquad
 \int |v|\,d\kappa_h(x,v)\le C h\bigl(1+|\log h|\bigr),\qquad
 \|\kappa_h(x,\cdot)-\kappa_h(x',\cdot)\|_{\rm TV}
             \le C h^{-1/2}|x-x'|. \tag{2}
\]
For the time estimate use the monotone concave comparison function \(V(y)=(y-h/2)(2d-h/2-y)/2\) on \([h/2,d]\): it is nonnegative, with \(V''=-1,V'\ge0\), so its generator is at most \(-1\). Itô's formula stopped at \(\sigma_h\wedge T\), then \(T\to\infty\), bounds the mean by \(V(h)=O(h)\).

For the displacement, \(\sigma_h\) is no later than the Brownian first passage downward by \(h/2\) driven by \(W^2\), since the drift is nonpositive before stopping. The hitting-time survival bound is \(C h/\sqrt t\), by the reflection principle. If \(T_u\) is the first time the independent horizontal Brownian displacement has modulus \(u\), Brownian scaling gives \(\mathbb E[T_u^{-1/2}]=C/u\); finiteness for \(u=1\) follows from the Gaussian small-time tail of \(T_1\). Thus \(\mathbb P(|X_{\sigma_h}-x|>u)\le C h/u\). For larger \(u\), the martingale maximal bound and the first estimate also give \(C h/u^2\) (use the stopped Brownian second moment \(2\mathbb E\sigma_h\)). Integrate the better of these two estimates and the trivial bound one over \(u>0\) to obtain (2).

For the last estimate compare paths in the coordinate of their horizontal **displacement**, not absolute position. The horizontal Brownian motion and its law do not change. At the same displacement and vertical path the two downward drifts differ by at most \(C|x-x'|/h\) up to stopping, by the \(x\)-derivative bound and \(Y\ge h/2\). Girsanov up to \(\sigma_h\wedge T\) gives a relative entropy bound \(C |x-x'|^2 h^{-2}\mathbb E_x(\sigma_h\wedge T)\) for the stopped path laws. Indeed on the fixed time interval the shift is bounded, and is taken to be zero after stopping, so the exponential martingale is valid; the energy bound is computed under the first starting-position law. The exit rule is the same in the displacement coordinates. Pinsker's inequality and the time estimate give the TV bound for the stopped laws, hence also for the displacement at stopping, by letting \(T\to\infty\) using the uniform mean bound. No conditional independence after a stopping time is assumed in this comparison.

## 2. TV convergence in the auxiliary chain

Let \(P_h\) be the kernel that takes horizontal position \(x\) to \(x+v\), \(v\sim\kappa_h(x,\cdot)\), with the auxiliary rule above. If a probability measure \(\nu\) has a BV density and \(V(\nu)\) is the total variation of its distributional derivative, then
\[
 V(\nu P_h)\le V(\nu)+C h^{-1/2}. \tag{3}
\]
In fact let \(\mathsf T_t\) denote translation on measures. Substitute \(x'=x+t\) in the translated output and use the displacement-kernel estimate in (2) and Markov contraction. This gives
\[
 \|\mathsf T_t(\nu P_h)-\nu P_h\|_{\rm TV}
 \le \|\mathsf T_t\nu-\nu\|_{\rm TV}+C h^{-1/2}|t|.
\]
The right side is at most \((V(\nu)+Ch^{-1/2})|t|\). A finite measure whose translates satisfy such a bound has a BV density with that derivative bound: mollify, use the estimate on the mollified difference quotients, and pass by local BV compactness and distributional convergence. This also verifies rather than presumes absolute continuity of every auxiliary state used in (3).

Start the chain with a probability density \(\nu_0\) of finite BV variation, and put \(h_k=2^{-k}h_0\), \(\nu_{k+1}=\nu_k P_{h_k}\). Equation (3) gives \(V(\nu_k)+V(\nu_{k+1})\le C_{\nu_0}h_k^{-1/2}\), with constant independent of \(h_0\le d/2\), since the geometric sum is bounded by a fixed multiple of its last term. The canonical step coupling moves the point by expected absolute distance at most \(C h_k(1+|\log h_k|)\). For a fixed smooth probability mollifier \(\eta_\epsilon\) on \(\mathbb R\) of scale \(\epsilon\), the \(L^1\)-translation bound of its kernel gives
\[
 \|(\nu_{k+1}-\nu_k)*\eta_\epsilon\|_{\rm TV}
 \le C\epsilon^{-1}h_k(1+|\log h_k|).
\]
The error upon undoing mollification is at most \(C\epsilon(V(\nu_k)+V(\nu_{k+1}))\), by BV translation. Choose \(\epsilon=h_k^{3/4}\sqrt{1+|\log h_k|}\); it follows that
\[
 \|\nu_{k+1}-\nu_k\|_{\rm TV}
 \le C_{\nu_0} h_k^{1/4}\sqrt{1+|\log h_k|}. \tag{4}
\]
These bounds sum to \(O_{\nu_0}(h_0^{1/4}\sqrt{1+|\log h_0|})\), so the chain converges in TV, with this bound on the distance from its limit to \(\nu_0\). It also converges in TV for any initial \(L^1\) density: approximate it in TV by smooth probability densities and use contraction at every later step. No rate for rough initial densities is needed.

## 3. Transferring to the true hit laws

For each fixed \((x,y)\in\mathbb D_+\) and \(0<h<y\), the law \(\mu_{x,y;h}\) is absolutely continuous. Almost surely the path to \(\tau_h\) lies in one of a countable collection of stopped compact charts \(y\ge h,\ R\le1-\epsilon_j,\ t\le T_j\), because the actual radial diffusion stays in \((0,1)\) on finite time intervals. In each such chart the drift is bounded, and local finite-time Girsanov compares the stopped law absolutely continuously to the two independent coordinate Brownian motions. For the latter, the horizontal law at the first hit of level \(h\) is a mixture of Gaussian densities at strictly positive times (the vertical driver is independent), and restriction to the chart event preserves absolute continuity. The countable union proves the claim.

We claim
\[
 \mu_{x,y;2^{-k}}\ \longrightarrow\ \mu_{x,y;0}
       \quad\text{in total variation as }k\to\infty \tag{5}
\]
(only levels below the initial height are used). Indeed, \(\tau_h\uparrow\tau\) and \(X_{\tau_h}\to X_\tau\) almost surely as \(h\downarrow0\), by continuity before and at exit. Choose a compact interval \(I_0\Subset(-1,1)\) on which \(X_\tau\) lies with probability at least \(1-\epsilon\). At sufficiently small dyadic height \(h_0\), the entrance distribution lies with probability at least \(1-2\epsilon\) in a slightly larger interval \(I_1\Subset I\Subset(-1,1)\). Choose the auxiliary strip above this \(I\). Conditional on starting at \(h_0\) in \(I_1\), the probability of leaving the rectangle \(I\times(0,d)\) before the diameter is \(O(h_0)\), with constants depending on the chosen fixed intervals and \(d\). For the sides, use the horizontal supremum bound \(C h_0/u\) until the independent vertical Brownian first zero, just as before; for the upper side, the downward drift comparison bounds the probability by the Brownian probability of reaching \(d\) before zero, \(h_0/d\).

By strong Markov couple the true lower-level hits to the auxiliary chain starting from the **same** distribution \(\mu_{x,y;h_0}\). Use the same Brownian drivers until the rectangle is left. Except on probability \(2\epsilon+O(h_0)\) the whole trajectory to the diameter stays in the agreeing region, so every later auxiliary hit then coincides with the true one. The auxiliary initial law has an \(L^1\) density by the previous paragraph, so §2 makes its later laws Cauchy in TV. The true later laws are therefore Cauchy up to error \(O(\epsilon+h_0)\); since \(\epsilon\) was arbitrary this proves they are Cauchy in TV. The TV limit is the already identified weak limit \(\mu_{x,y;0}\), proving (5), which also shows this limit is absolutely continuous.

The same comparison, now starting at height \(h\) with a smooth compactly supported probability density \(\nu_0(dx)\) on \((-1,1)\), gives
\[
 \left\|\int \mu_{x,h;0}\,\nu_0(dx)-\nu_0\right\|_{\rm TV}\longrightarrow0
                    \quad(h\downarrow0). \tag{6}
\]
Here choose the rectangle around the fixed compact support, so the initial distribution always lies in \(I_1\) and the coupling failure probability is \(O(h)\). Run auxiliary levels \(2^{-k}h\), use the quantitative sum (4), uniformly in \(h\), and compare to the true weak limit, which is the averaged exit law by bounded convergence. For the last comparison one may either use (5) with dyadic multiples of \(h\) (same proof), or use lower semicontinuity of total variation under weak convergence. This proves (6) without using any pointwise Lebesgue differentiation theorem for the degenerate diffusion.

## 4. Bijection and weak-* trace

For \(g\in L^\infty(-1,1)\), (5) makes (1) independent of the chosen Borel version. By strong Markov it is smooth and solves the upper-half equation, and it is bounded. Reflect it evenly and use exactly the weak odd-test diameter argument and logarithmic rim cutoff of §3 in the continuous-symbol proof; both arguments use boundedness, not pointwise trace regularity. Thus its zero extension satisfies the distributional commutator criterion, so \(T_{f_g}\) commutes with \(J\). By (6), \(\int f_g(x,h)\rho(x)\,dx\to\int g(x)\rho(x)\,dx\) for every smooth compactly supported probability density. Linear combinations and the uniform \(L^\infty\) bound prove weak-* convergence on all \(L^1(-1,1)\), with extension by zero off the slice as stated. In particular the map is injective and norm preserving (the reverse norm bound follows from the weak-* limit).

Conversely, any bounded measurable commuting symbol has a.e. reflection symmetry by §1 of the continuous paper and a smooth upper-half representative by the distribution criterion and local elliptic regularity. Optional stopping of this bounded harmonic representative at each fixed positive-height hit (localize first away from the circle and in time) yields
\[
 f(x,y)=\int f(v,h)\,d\mu_{x,y;h}(v),\qquad 0<h<y.
\]
At positive \(h\) the sample lies strictly inside the upper disk almost surely, so no boundary continuity is required. Extend \(f(\cdot,2^{-k})\) by zero off its slice and choose one weak-* subsequence in \(L^\infty(-1,1)\), possible by the separability of \(L^1\). Call the limit \(g\). By (5), replace the hit laws by \(\mu_{x,y;0}\) with an error going to zero uniformly in the test height for this fixed start, bounded by \(\|f\|_\infty\) times their TV difference. This fixed law has an \(L^1\) density, so weak-* convergence yields (1). The argument applies to every starting point with the same chosen subsequence. The already proved trace result for \(f_g\) removes the subsequence dependence and finishes the complete bounded-symbol characterization.

## 5. The same measurable trace for the weighted disks

For every \(\alpha\ge0\), the theorem also holds on \(A^2_\alpha(\mathbb D)\) for \(J_\alpha=T_{z+\bar z}\), with exit drift
\[
 b_\alpha(x,y)=\frac{2(R+\alpha)}{y(1-R)},\qquad R=x^2+y^2 .
\]
We use the commutator criterion and even reflection of the weighted-disk annex to the continuous-symbol paper. The normalized radial diffusion has variance coefficient \(8R\) and drift \(4(1-2R-\alpha)/(1-R)\), so its scale derivative is proportional to \(R^{\alpha-1}(1-R)^{-\alpha-1}\). The rim is inaccessible by the divergent scale integral at \(1\). Reaching \(R=0\), if it happens, is an allowed hit of the open diameter. In fact the result below gives no atom there. Finite vertical lifetime, continuity to exit, and the uniform exit-from-strip estimate follow as before from \(b_\alpha\ge0\). To see continuity even at this possible endpoint, \(X\) is Brownian and the nondecreasing time integral of \(b_\alpha\) is bounded up to the finite lifetime, since \(Y\ge0\) and \(W^2\) is continuous. On an interior rectangle multiply \(2(R+\alpha)/(1-R)\) by a nonnegative smooth cutoff supported strictly inside the disk and equal to one on the rectangle, extend by zero in the upper plane, and divide by \(y\). This is exactly the drift hypothesis of §§1–3. Thus the same proof gives absolute continuity and weak-* diameter trace.

For completeness, the weak gluing of the bounded even extension has no new weighted boundary term. In the criterion of the weighted annex, write \(\delta=1-R\), \(w=\delta^\alpha\) and test the zero extension of \(w f\) against
\[
 Q_\alpha^*\psi
  =y\delta\Delta\psi-4(\alpha+1)y(x\partial_x+y\partial_y)\psi
         +2(\alpha+1)\partial_y\psi-4(\alpha+1)^2y\psi .
\]
Keep a fixed rim cutoff first. Only odd \(\psi\) contributes, and the diameter-cutoff errors have pointwise size \(O(1)\) on \(y=O(\epsilon)\), so their integrated size is \(O(\epsilon)\) by \(\psi=O(y)\) and the leading factor \(y\). For the rim cutoff \(\chi_\epsilon(\delta)\) used in the continuous-symbol paper, the part of \(w[Q_\alpha^*,\chi_\epsilon]\psi\) multiplying \(\psi\) is
\[
 4y\big[R(\delta^{\alpha+1}\chi_\epsilon')'
                 -(\alpha+2)\delta^{\alpha+1}\chi_\epsilon'\big]\psi .
\]
The derivative-of-\(\psi\) part is \(2y\delta^{\alpha+1}\nabla\chi_\epsilon\cdot\nabla\psi\). On \(\epsilon^2<\delta<\epsilon\), the logarithmic cutoff has \(|\delta\chi_\epsilon'|\le C/|\log\epsilon|\) and \(\int|(\delta\chi_\epsilon')'|\,d\delta\le C/|\log\epsilon|\). Expand \((\delta^{\alpha+1}\chi_\epsilon')'\) and, for \(\alpha>0\), also use \(\alpha\int_0^\epsilon\delta^{\alpha-1}\,d\delta=\epsilon^\alpha\); for \(\alpha=0\) that additional term is absent. Hence every commutator error tends to zero in \(L^1\). This applies to any bounded payoff, before its trace is identified. The weighted converse is again bounded stopping at positive levels and the same single weak-* subsequence of horizontal slices.
