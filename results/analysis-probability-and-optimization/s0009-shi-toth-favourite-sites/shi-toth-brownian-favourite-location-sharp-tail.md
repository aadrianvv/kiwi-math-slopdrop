# The sharp upper tail of the Brownian favourite location: exponent three

Research draft, 18 December 2026. Proposed proof, independently checked internally; not externally refereed.

Let \(B\) be standard Brownian motion on the line with its jointly continuous occupation-density local times \(L_s(y)\), and let \(U\) be its favourite location at time one. Then for all sufficiently large \(x\),
\[
 c x^{-3}e^{-x^2/2}\ \le\ \mathbb P(U>x)\ \le\ C x^{-3}e^{-x^2/2}
 \tag{1}
\]
with absolute positive constants. This answers [Shi–Tóth 2000, Conjecture 2.3, equation (2.3)](https://arxiv.org/pdf/math/0006173#page=5) affirmatively with \(\nu=3\). Their §3.5 credits Borodin with a double Laplace transform and leaves this tail estimate open. [Bertoin–Marsalle 1998](https://www.numdam.org/item/SPS_1998__32__397_0/) treat favourite points for Brownian motion with positive drift, a different setting; their work uses the allied relation to radial Ornstein–Uhlenbeck local times. No exact fixed-time tail match was found in focused searches. This proof does not address Shi–Tóth's distinct integral-test Conjecture 2.4, and (1) claims comparison, not an asymptotic numerical prefactor. In fact the comparison applies to any favourite selection; the usual deterministic-time uniqueness is not needed.

## 1. Spatial local-time estimates for drift and exponential killing

We give the estimates used for both sides, with all normalizations. Let \(Z^{(d)}\) denote the nonnegative spatial diffusion with generator
\[
 {\cal G}_d=2z\,\partial_z^2+(d-2z)\,\partial_z,\qquad d=0\text{ or }2,
\]
with \(Z^{(0)}\) absorbed at zero. Write \(\mathbb P_+\) for Brownian motion with drift \(+1\) and \(\mathbb P_0\) for ordinary Brownian motion. A Brownian hitting time of a positive level \(a\) is \(\tau_a\). Under \(\mathbb P_+\), the field \(L_{\tau_a}(a-s)\), \(s\ge0\), is \(Z^{(2)}\) from zero for \(0\le s\le a\) and then \(Z^{(0)}\) from its terminal value. There is no local time to the right of \(a\).

Here and below the tilted version of the usual Ray–Knight theorems follows as follows. The first Ray–Knight theorem under \(\mathbb P_0\) gives this same description with ordinary squared Bessel generators \(2z\partial_z^2+d\partial_z\), without the drift term \(-2z\partial_z\). The weight for changing to \(\mathbb P_+\) at \(\tau_a\) is \(e^{a-\tau_a/2}\), and \(\tau_a=\int_0^\infty L_{\tau_a}(a-s)\,ds\). For a \(\operatorname{BESQ}(d)\) spatial segment the function \(h(z)=e^{-z/2}\) obeys
\[
 (2z\partial_z^2+d\partial_z-z/2)h=-(d/2)h.
\]
The finite-time Feynman–Kac change by \(h\) has generator \({\cal G}_d\): Itô's formula gives the martingale
\(e^{ds/2-(1/2)\int_0^s Z_r\,dr}h(Z_s)/h(Z_0)\), bounded above on each bounded time interval. On an infinite \(\operatorname{BESQ}(0)\) branch the terminal weighting is just \(e^{-(1/2)\int_0^\infty Z_r\,dr}\), of expectation \(h(Z_0)\), by absorption at zero and dominated convergence in the martingale formula. Integrating that terminal branch therefore gives the required \(h\) terminal weight for the finite dimension-two segment, with factor \(e^{-a}\). These facts prove the claimed transformed description. The time-\(\tau_a\) Girsanov formula follows first on \(\{\tau_a\le s\}\) by finite-time change of measure and stopping, then by \(s\to\infty\).

We will also use a Brownian motion up to an independent exponential time \(E\) of rate \(1/2\). If the endpoint is \(b\) and its local time is \(\ell\), the exponential-time field is described by the same two transformed generators: the branch from \(b\) away from zero is \(Z^{(0)}\) from \(\ell\); the other is \(Z^{(2)}\) from \(\ell\) for spatial length \(|b|\), followed by \(Z^{(0)}\). The initial two branches are conditionally independent. The joint mixing density is \(\frac12 e^{-|b|-\ell}\,db\,d\ell\).

For a derivation, for bounded continuous functions of finitely many local times write \(F_s=F((L_s(y_j))_j)\). The time-dependent occupation identity gives
\[
 \mathbb E_0[F_E\phi(B_E)]
 =\frac12\int_{\mathbb R}\phi(b)\int_0^\infty
   \mathbb E_0[e^{-\tau_b(\ell)/2} F_{\tau_b(\ell)}]\,d\ell\,db,
 \tag{2}
\]
where \(\tau_b(\ell)\) is the inverse of local time \(\ell\) at \(b\). Indeed apply the occupation identity to \(e^{-s/2}F_s\,ds\) by time discretization of this continuous factor on finite intervals, then substitute inverse local time in \(d_s L_s(b)\); bounded convergence extends the identity to the infinite interval. At the ordinary Brownian stopping time \(\tau_b(\ell)\), add the independent first-hit field to the inverse-local-time field of the Brownian motion started at \(b\). The latter has independent \(\operatorname{BESQ}(0)\) branches from \(\ell\), by the second Ray–Knight theorem. Squared Bessel additivity gives the unweighted pair of branches corresponding to the above description. The preceding \(h\)-transform then turns them into the claimed generators and contributes the weight \(e^{-|b|-\ell}\). This proves (2) in all finite-dimensional local-time distributions, and hence for the continuous field. These arguments use the occupation-density convention for which the two ordinary squared Bessel generators are \(2z\partial_z^2+d\partial_z\). The same computation with time-weight \(e^{-\lambda\tau_b(\ell)}\), taking \(h(z)=e^{-\sqrt{\lambda/2}\,z}\), yields
\[
 \mathbb E_0 e^{-\lambda\tau_b(\ell)}
   = e^{-(|b|+\ell)\sqrt{2\lambda}}\qquad(\lambda>0).
 \tag{3}
\]

We record three consequences.

* **Upper bounds on spatial maxima.** For \(Z^{(2)}\) started from zero or from its stationary \(\mathrm{Exp}(1)\) law, the chance it reaches \(m\ge2\) in a spatial interval \([0,a]\) is at most \(C(a+1)m e^{-m}\). In fact \(Z^{(2)}\) is the squared norm of two independent Ornstein–Uhlenbeck coordinates \(dY_i=dW_i-Y_i\,ds\), so in these two cases \(\mathbb P(Z^{(2)}_s\ge m-1)\le e^{-(m-1)}\) at each \(s\). If begun at \(m\), the diffusion stays in \([m-1,m+1]\) for time \(c_0/m\) with probability at least \(1/2\), by stopping at exit, bounding drift over that time by \(3c_0\), and using Doob's inequality with quadratic variation bounded by \(6c_0\) for its martingale part. Take a small absolute \(c_0\). Thus each hit before \(a\) from below yields conditional expected occupation above \(m-1\), up to time \(a+1\), of at least \(c_0/(2m)\). The stationary chance of starting above threshold is itself \(e^{-m}\). This gives the asserted upper bound. For \(Z^{(0)}\) started at \(z<m\), the probability it ever reaches \(m\) is \((e^z-1)/(e^m-1)\), by the scale function and absorption at zero. Its extinction satisfies
\[
 \mathbb P_z(Z^{(0)}_s>0)=1-\exp\{-z/(e^{2s}-1)\}.
 \tag{4}
\]
This follows from the exponential-affine Laplace transform: \(u_s'=-2u_s(1+u_s)\) with \(u_0=\theta\), then let \(\theta\uparrow\infty\) in \(\mathbb E_z e^{-\theta Z^{(0)}_s}=e^{-z u_s}\). With initial law stochastically dominated by \(\mathrm{Exp}(1)\), integrating the scale formula plus the initial upper tail bounds the chance of reaching \(m\) by \(C(m+1)e^{-m}\). In the two profile descriptions above the initial values of these dimension-zero branches are so dominated: for the first-hit field the value at spatial length \(a\) has law \((1-e^{-2a})\mathrm{Exp}(1)\), and at an exponential time the dimension-two segment starts and ends under the stationary law. Consequently, writing \(M_a^{\mathrm{hit}}=\sup_y L_{\tau_a}(y)\) under drift \(+1\) and \(M_E=\sup_y L_E(y)\) under no drift,
\[
 \mathbb P_+(M_a^{\mathrm{hit}}\ge m)\le C(a+1)m e^{-m},
 \qquad \mathbb P_0(M_E\ge m)\le C(m+1)e^{-m}.
 \tag{5}
\]
For the second inequality use \(\mathbb E(|B_E|+1)<\infty\) in the endpoint mixture. For the first-hit field's restriction to \([a-g,a]\) with \(0<g\le a\), the upper bound is \(C(g+1)m e^{-m}\), from the initial spatial segment alone.

* **Lower tails for the maximum before a drifted hit.** For \(a\) large and \(m\ge3\),
\[
 \mathbb P_+(M_a^{\mathrm{hit}}\le m)
 \le C e^{-c a\,m e^{-m}}+C e^{-c a},
 \qquad
 \mathbb E_+[(1+M_a^{\mathrm{hit}})e^{-M_a^{\mathrm{hit}}}]\le C/a .
 \tag{6}
\]
It suffices to use \(Z^{(2)}\) over the spatial interval of length \(a\). Consider independent cycles between successive returns to level 1 after visiting level 2, after the initial hit of 1. Each cycle beginning at 1 has probability comparable to \(m e^{-m}\) of hitting \(m\) on its leg from 2 until return to 1, since the scale derivative is \(e^z/z\) and \(\int_1^m e^z/z\,dz\asymp e^m/m\) for \(m\ge3\). The cycle and initial time have exponential moments. For the upward legs this follows from uniform positive chance, from \(z\in[0,2]\), that the squared Gaussian Ornstein–Uhlenbeck vector after one unit exceeds 2. For the return from 2 to 1, take \(z^\eta\), \(0<\eta\le1/2\): \({\cal G}_2 z^\eta=2\eta^2z^{\eta-1}-2\eta z^\eta\le-\eta z^\eta\) for \(z\ge1\); optional stopping gives the exponential moment at exponent \(\eta\). Thus at least \(\lfloor c_1 a\rfloor\) complete cycles fit with probability \(1-Ce^{-c_2 a}\) by the exponential Markov bound and a small \(c_1\). To bound the weak inequality \(\{M_a^{\mathrm{hit}}\le m\}\), count successful hits to \(m+1\), whose probability is still comparable to \(m e^{-m}\). Independence of completed-cycle clocks is not being asserted after conditioning on their lengths: use the unconditional chance that the first \(\lfloor c_1a\rfloor\) full cycles never succeed, plus the chance they have not all fit. This gives the first part of (6). For the second, integrate
\[
 \mathbb E[(1+M)e^{-M}]=\int_0^\infty m e^{-m}\mathbb P(M\le m)\,dm
\]
with \(M=M_a^{\mathrm{hit}}\). For \(m<3\) use the bound at 3; for \(m\ge3\), the substitution \(v=m e^{-m}\) has \(|v'|\ge (2/3)v\). The integral of \(e^{-cav}\,dv\) is \(O(1/a)\).

* **A high positive-side peak with negligible negative-side competition.** For \(m\to\infty\) let \(g=2\log(m+2)\), and define \(D_m\) for the stopped Brownian path at \(E\) by
\[
 \sup_{1\le y\le2}L_E(y)\ge m,\qquad
 \sup_{y\le0}L_E(y)\le 2m/3,\qquad
 L_E(y)=0\ (y<-g),\qquad E\le m^2 .
\]
Then \(\mathbb P_0(D_m)\ge c\,m e^{-m}\) for all large \(m\).

To prove this last assertion, first fix \(y\in[1,2]\). By (3) at \(\lambda=1/2\), \(\mathbb P_0(L_E(y)\ge m)=e^{-y-m}\) (the equality-at-\(m\) event has probability zero). Conditional on survival to \(\tau_y(m)\), the profile then has the tilted Ray–Knight law described in the derivation of (2), with \(\ell=m,\ b=y\), and an independent ordinary Brownian path from \(y\) continues for a fresh exponential time. On the initial left branch of length \(y\), the value at 0 has mean \(m e^{-2y}+1-e^{-2y}\) and variance \(O(m+1)\) uniformly in \(1\le y\le2\), by the Ornstein–Uhlenbeck Gaussian representation. It is at most \(m/3\) with probability \(1-O(1/m)\). Beyond 0 the branch has dimension zero, and from any \(z\le m/3\) the probability it ever reaches \(m/2\) is \(O(e^{-m/6})\), while its probability of surviving in space to \(g\) is \(O(m e^{-2g})\) by (4). The fresh residual piece adds at most \(m/6\) to the entire profile with probability \(1-o(1)\) by (5) and translation invariance, and fails to hit \(-g\) with probability \(1-e^{-y-g}\) by the Brownian hitting-time Laplace transform. Finally the conditional mean of \(\tau_y(m)\) is \(y+m\) by differentiation in (3), and of the residual exponential time is 2, so the conditional probability of total duration exceeding \(m^2\) is \(O(1/m)\). The three constraints other than the high positive peak therefore hold with conditional probability \(1-o(1)\) uniformly in the chosen \(y\).

For the requisite factor \(m\), take Lebesgue measure of the set of high points \(y\in[1,2]\), assigning zero if any of the three other constraints fails. This nonnegative variable has expectation at least \(c e^{-m}\) by the conditional estimate. Its second moment is at most \(C e^{-m}/m\), as follows. For distinct \(y,z\in[1,2]\), conditional on hitting their two-point set before \(E\), their **total** local time \(L_E(y)+L_E(z)\) is exponential of mean \(1+e^{-|y-z|}\). This is because the inverse of the total local time runs on the two-point set; at each inverse-local-time stopping level the remaining exponential killing time is fresh, and reflection exchanges the two states and leaves the total-local-time law unchanged. Hence the total surviving local time is memoryless. The stated mean from either state follows from \(\mathbb E_x L_E(v)=e^{-|x-v|}\) (Brownian rate-\(1/2\) resolvent). Thus, allowing failure to hit the set,
\[
 \mathbb P_0(L_E(y)\ge m,\ L_E(z)\ge m)
 \le \exp\{-2m/(1+e^{-|y-z|})\}
 \le e^{-m-cm|y-z|}.
\]
Integration over the unit square gives the second moment bound (the diagonal is null). Cauchy–Schwarz for the nonzero event now gives probability at least \(c m e^{-m}\). Every such outcome belongs to \(D_m\), as required.

## 2. An exact stopped change of drift and the upper bound

By Brownian scaling, for \(t=x^2\) the probability in (1) is the chance that the favourite location at time \(t\) of a standard Brownian motion is to the right of spatial level \(t\). It must hit \(t\) by time \(t\). Denote this probability by \(p(t)\), and set \(r=t-\tau_t\) on the hit event. Apply the drift \(+1\) change of measure **only up to the hit**. The Radon–Nikodym weight for the original law up to the hit is \(e^{-t+\tau_t/2}=e^{-t/2}e^{-r/2}\). By strong Markov under the original law the continuation from spatial level \(t\), over remaining time \(r\), is an independent ordinary Brownian motion started at zero in translated coordinates. In particular, for a favourite location to the right of \(t\), the continuation must produce a local time at least the maximum already produced up to \(\tau_{t/2}\). Let \(M_{\mathrm{half}}\) be this preliminary maximum under \(\mathbb P_+\).

Under \(\mathbb P_+\), \(\tau_a\) has the inverse Gaussian density
\[
 f_a(s)=\frac{a}{\sqrt{2\pi}s^{3/2}}\exp[-(a-s)^2/(2s)]\quad(s>0).
 \tag{7}
\]
For \(a\ge1\), \(\sup_{s>0} f_a(s)\le C/\sqrt a\), directly from this formula (on \([a/2,2a]\) use the prefactor; outside use the exponential). Conditional on the entire path through \(\tau_{t/2}\), the rest of the hitting time is independent with density \(f_{t/2}\). Consequently
\[
 p(t)
 \le e^{-t/2}\frac{C}{\sqrt t}\,
     \mathbb E_+\!\left[\int_0^\infty e^{-r/2}
           \mathbb P_0\!\left(\sup_y L_r(y)\ge M_{\mathrm{half}}\right)\,dr\right]
 \le C'e^{-t/2} t^{-3/2}
\]
by recognizing the time integral as twice the exponential-killing probability and then applying (5) and (6). This supplies the fixed-horizon upper bound without any formal de-Poissonization.

## 3. Lower bound by independent crossing blocks

Let \(m=\log t+\log\log t+C_*\) for a sufficiently large absolute constant \(C_*\), and \(g=2\log(m+2)\). Under drift \(+1\) call the past through \(\tau_t\) good if
\[
 \sup_y L_{\tau_t}(y)\le m-1,\qquad
 \sup_{t-g\le y\le t}L_{\tau_t}(y)\le m/6 .
 \tag{8}
\]
We first show that the subprobability law of \(\tau_t\) on this good past dominates \(c\,t^{-1/2}\,ds\) on \([t-m^2,t]\).

Put \(a=t/3\), and split the drifted path at successive first hits of \(a,2a,t\). The three crossing pieces are independent after translating their starting points, and each duration has density \(f_a\). For any event determined by at most two of these three pieces, the law of the sum of the three durations on that event is bounded above by \(C t^{-1/2}\) times the event probability times Lebesgue measure. Condition on the determining pieces and, if necessary, any other piece except one independent remaining duration, whose density has bound (7).

For the first failure in (8), if the last piece never touches \(a\), the full profile on \(y\le a\) equals the profile from the first two pieces there. The probability that the last piece touches \(a\) is at most \(e^{-2a}\), by the lower hitting probability for drift \(+1\) from \(2a\), ignoring its upper stopping location. On \(y>a\) only the last two pieces contribute, since the very first piece has not previously hit \(a\). Each two-piece maximum has the law of a translated (or unshifted) full maximum before a drifted hit of \(2a\). By (5) its probability of exceeding \(m-1\) is at most \(C t m e^{-m}\). Thus the subprobability density of the first failure is bounded by \(C t^{-1/2}(t m e^{-m}+e^{-2a})\), by the unused-piece argument. The second failure concerns a band entirely above \(a\) for large \(t\), and is determined only by the last two pieces. Its probability is \(O((g+1)m e^{-m/6})=o(1)\) by the final spatial band estimate after (5). The unused first piece smooths this failure in the same way. Since \(f_t(s)\ge c_3/\sqrt t\) uniformly for \(s\in[t-m^2,t]\) by (7), and \(t m e^{-m}\le C e^{-C_*}\), choose \(C_*\) large and then \(t\) large. Subtract the two bad subprobability measures from the total. This proves the required uniform lower density for (8).

After a good past, suppose the ordinary Brownian continuation over its remaining time \(r\) satisfies the three spatial conditions defining \(D_m\) in §1 (with \(r\) in place of \(E\)). Then a point at absolute location in \([t+1,t+2]\) has local time at least \(m\). Every point at or left of \(t\) has local time strictly less than \(m\): in \([t-g,t]\) its two contributions sum to at most \(m/6+2m/3=5m/6\), and below \(t-g\) the continuation contributes zero, so the first part of (8) applies. Thus any favourite location is to the right of \(t\). Integrate the stopped Girsanov formula over \(0\le r\le m^2\) using the uniform lower density of (8); the weight \(e^{-r/2}dr\) is twice the exponential law. This gives
\[
 p(t)\ge \frac{c\,e^{-t/2}}{\sqrt t}\ \mathbb P_0(D_m)
       \ge \frac{c'\,e^{-t/2}}{\sqrt t}\,m e^{-m}
       \ge c''\,e^{-t/2}t^{-3/2}.
\]
Together with §2 and \(t=x^2\) this proves (1).
