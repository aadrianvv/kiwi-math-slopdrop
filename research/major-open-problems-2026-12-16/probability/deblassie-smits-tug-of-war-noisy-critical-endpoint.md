# Noisy tug-of-war also has infinite mean at the exact critical wedge

Consider the literal noisy DeBlassie–Smits game from [their published §2](https://link.springer.com/content/pdf/10.1007/s00440-011-0400-5.pdf#page=6), with finite parameter \(1<p<\infty\). At their conjectured critical angle
\[
 \eta_p=\pi\left(1-\sqrt{\frac{p-1}{2p}}\right)
\]
and for **every** step size, there is a deep axial start and one deterministic Borel strategy of Player I, independent of Player II, for which the expected duration is infinite against every Player II. This fills the equality case left out of the strict threshold formulation of DeBlassie–Smits Theorem 1.3 and of [the sharp-threshold manuscript](deblassie-smits-tug-of-war-sharp-wedge-angle.md). It does not concern the noiseless \(p=\infty\) critical endpoint or assert the result from every starting point.

The key is a logarithmic test function based on the smooth degree-two \(p\)-harmonic profile. The raw profile times a logarithm is not sufficient: a fixed-step cubic drift error would scale with the logarithm at a fixed start. Subtracting a square-root correction makes the favorable drift large enough, even near the angular boundary. The cutoff annulus, where the gradient of the logarithmic test may vanish, instead has a uniform one-sided Hessian bound.

## 1. Correcting the critical harmonic profile

By spatial scaling take \(\varepsilon=1\), and let \(\alpha=1+\sup_{\mathrm{supp}\,\mu}|z|\), so every ordinary displacement has length at most \(\alpha\). Write \(L=\Delta+(p-2)\Delta_\infty\) at noncritical points. At the exact angle there exists a smooth homogeneous \(u(x)=r^2 f(\theta)\) with \(Lu=0\), positive inside \(W=W_{\eta_p}\), zero on its sides and normalized by \(f(0)=1,\ 0<f\le1\). Its angular profile extends smoothly up to the two sides and has nonzero normal derivative there. These are the classical homogeneous-sector facts used by DeBlassie–Smits [p.351](https://link.springer.com/content/pdf/10.1007/s00440-011-0400-5.pdf#page=5); the slope calculation in Section 2 of the sharp-threshold manuscript applies without change at \(\lambda=2\). In particular,
\[
 |\nabla u|\asymp r,\qquad |D^2u|\lesssim1,\qquad |D^3u|\lesssim1/r
 \tag{1}
\]
on the closed wedge away from the vertex. Also \(\mathrm{dist}(x,\partial W)\gtrsim r f(\theta)\), since \(f\) vanishes smoothly on the sides. Constants throughout may depend on \(p,\mu\), the normalized profile and the fixed radial cutoff below, not on the large target radius.

Choose positive constants \(D,A,r_0\), in that order, with \(D\) large, \(A\) much larger than \(D\), and \(r_0\) large relative to both; all precise requirements below have this ordering. Define
\[
 W_0=u-A\sqrt{u},\qquad w=W_0-Dr-r_0^2 .
\]
On the active set \(w>0\), \(r>r_0\) and \(u>Dr\), so \(rf>D\). Choose \(D\) large enough that every displacement ball of radius \(\alpha\) from this set is inside the actual wedge, indeed every active position has distance \(>2\alpha\) from its boundary. By (1) and another fixed lower bound on \(D\), throughout such a ball \(u(y)\asymp u(x)\), \(r(y)\asymp r(x)\), \(f(y)\asymp f(x)\); the uniform comparison follows from \(|u(y)-u(x)|\le C\alpha r(x)\le u(x)/2\). At its center and throughout the ball, \(A/\sqrt u\) and \(D/r\) can be made arbitrarily small by sufficiently large \(r_0\).

On the active set, the gradient of \(W_0\) is a positive multiple of that of \(u\). The chain rule gives
\[
 LW_0=(p-1)\frac{A}{4u^{3/2}}|\nabla u|^2
       \ge \frac{c A}{r f^{3/2}} .
\]
Subtracting \(Dr+r_0^2\) changes the Hessian by \(O(D/r)\) and the normalized gradient direction by \(O(D/r)\). Since \(|D^2W_0|\le C(1+A/(r f^{3/2}))\), the resulting error in \(L\) is at most \(C D/r+C(D/r) A/(r f^{3/2})\). It follows after enlarging \(A/D\) and then \(r_0\) that
\[
 Lw\ge\frac{c' A}{r f^{3/2}}.
 \tag{2}
\]
The elementary derivative bounds, valid also throughout each one-step ball with the \(r,f\) of its active center up to fixed constants, are
\[
 |\nabla w|\asymp r,\quad |D^2w|\le C\left(1+\frac{A}{r f^{3/2}}\right),\quad
 |D^3w|\le C\left(\frac1r+\frac{A}{r^2 f^{5/2}}\right),\quad D^2 w\succeq -C\,\mathrm{Id}.
 \tag{3}
\]
The last bound uses
\[
 D^2w=\big(1-A/(2\sqrt u)\big)D^2u+
           \frac{A}{4u^{3/2}}\nabla u\otimes\nabla u-D D^2r ;
\]
the potentially large term is positive semidefinite. The \(D/r\le1\) and \(D/r^2\le1/r\) terms are absorbed in (3). Uniformly on the same ball \(|w(y)|\le C u(x)\) since at the center the three subtracted nonnegative terms sum to less than \(u(x)\), and \(r,u\) are comparable along the step. At the center \(0<w\le u\).

## 2. One-step logarithmic barrier estimate

Take a fixed nonnegative smooth radial cutoff \(\chi(s)\), equal to one for \(s\le1/2\) and zero for \(s\ge3/4\), and for \(r>0\) set \(g_R(r)=\chi(r/R)\log(R/r)\), nonnegative. Its spatial derivatives satisfy \(|D^j g_R|\le C_j r^{-j}\), \(j=1,2,3\), uniformly in \(R\). Set \(G_R=w g_R\), and play in the direction of the gradient of \(G_R\) on I wins while \(w>0,\ g_R>0\), taking any legal unit vector if the gradient vanishes. Stop the test at the first exit from this active set. There is no forced boundary move before the stop because of the margin just proved; next positions used to evaluate the test are still inside the true wedge.

We show that at every active position the conditional expected increment in \(G_R\) is bounded below by \(-C\) uniformly in \(R\) and in every opposing move. In the following estimates let \(g=g_R(r)\) at the active center.

**Large \(g\).** Fix a sufficiently large constant \(M\). When \(g\ge M\), \(\nabla G_R=g\nabla w+w\nabla g_R\), and the second term is \(O(rf)\). Thus \(|\nabla G_R|\gtrsim gr\) and its direction differs from that of \(\nabla w\) by \(O(f/g)\). Also \(D^2G_R=g D^2w+O(1)\). Combining (2)–(3),
\[
 LG_R\ \ge\ g Lw -C(1+f|D^2w|)
 \ \ge\ \frac{c' g A}{r f^{3/2}}-C.
 \tag{4}
\]
Here \(A/(r\sqrt f)\le A/\sqrt{D r}\) is bounded by increasing \(r_0\). The same derivative bounds on the full displacement ball, and \(|g_R(y)-g|\le C/r\), give
\[
 |D^2G_R(x)|\le C g\left(1+\frac{A}{r f^{3/2}}\right),\qquad
 \sup_{y\in B(x,\alpha)} |D^3G_R(y)|
 \le C g\left(\frac1r+\frac{A}{r^2 f^{5/2}}\right).
 \tag{5}
\]
For example the product terms \(D^2w\,Dg_R,\ \nabla w\,D^2 g_R,\ wD^3g_R\) have precisely these bounds by (3) and the stated stepwise comparisons.

Against any opponent's move, the noisy gradient Taylor estimate in Section 3 of the main note yields one-step expected increment at least
\[
 \tfrac12 a LG_R -
 C\left(\sup_{B(x,\alpha)} |D^3G_R|+\frac{|D^2G_R(x)|^2}{|\nabla G_R(x)|}\right),
\]
where \(a>0\) is the base transverse noise variance. The two error bounds divided by \(gA/(rf^{3/2})\) are at most
\[
 C\left(\frac{1}{A}+\frac{1}{rf}\right),\qquad
 C\left(\frac{1}{A}+\frac{A}{r^2 f^{3/2}}\right),
\]
respectively. Use \(rf>D\) for the first and \(r^2f^{3/2}>D^{3/2}\sqrt r\) for the second. Choose \(D\), then \(A/D\), then \(r_0\) large enough that these errors are absorbed into the positive term in (4). This proves the claim for large \(g\).

**Bounded \(g\).** If \(g<M\) then \(g_R\le M+1\) on the entire displacement ball after increasing \(r_0\). Since \(g_R\ge0\), (3) and the product rule with \(|w(y)|\le Cr^2\) give \(D^2G_R(y)\succeq-C_M\,\mathrm{Id}\) there. Thus first-order Taylor with integral remainder is bounded below by the linear increment minus a fixed constant. The linear increment averaged over the fair toss is nonnegative when I uses the gradient direction, even if the gradient is zero: the conditional noise is centered and any opposing control vector has norm at most one. This proves the claimed increment bound also in the cutoff region, without dividing by its possibly zero gradient.

## 3. From logarithmically large truncated means to one actual infinite mean

Choose \(x_0\) on the axis sufficiently far that \(w\) is bounded below by a positive constant throughout \(B(x_0,3\alpha)\). For sufficiently large \(R\), every such start has \(G_R\ge c\log R-C\) since \(g_R=\log(R/r)\) on that fixed neighborhood. Let \(\sigma\) be the above active-set exit. At any finite stop \(G_R(X_\sigma)\le0\), and \(G_R\) on the stopped process is bounded for fixed \(R\) (radii are bounded and stay away from zero). Since \(G_R(X_{\sigma\wedge n})+C(\sigma\wedge n)\) is a submartingale, if \(\sigma<\infty\) a.s. the conditional mean duration under this policy is at least
\[
 \mathbb E\tau\ \ge\ \mathbb E\sigma\ \ge\ (c\log R-C')/C.
 \tag{6}
\]
Indeed pass to the limit by bounded convergence in the test function and monotone convergence in the time; if the active exit is infinite with positive probability, the actual lifetime is infinite there and (6) holds as well. Every constant is uniform over the opponent and over starts in that neighborhood. The policy uses only the allowed history.

Finally, exactly as in the noisy part of Section 5 of the main note, on I wins initially choose \(v=0\) until the first observed nonzero vector, which does not move the token during the leading zero phase because \(\mu_0=\delta_0\). If \(N\) is the number of leading zeros then \(\Pr(N\ge n)\ge2^{-n}\). If there is no selection with positive probability, the lifetime is already infinite there. Otherwise the selected position is within \(\alpha\) of \(x_0\): choose the deterministic \(R_N\) preassigned so that the right side of (6) is at least \(4^N\). Conditioning on the selection history and using uniformity against all opponent continuations gives \(\mathbb E\tau\ge\mathbb E4^N=\infty\). This is one Borel strategy for the literal game, not merely unboundedness of an optimization over finite-mean strategies.

**Priority/scope.** The primary papers establish strict bounds, and cite exit behavior of ordinary Brownian motion at its critical angle, not this noisy game at equality even when its normalized parameter is \(p=2\). We credit the classical degree-two sector profile, standard game Taylor argument, and strategy-selection device from the sharp-threshold proof. A targeted search found no matching discrete equality theorem. The smooth finite-\(p\) angular profile is essential to (1); the argument has not been extended to the nonsmooth infinity-harmonic axis at the noiseless critical angle.
