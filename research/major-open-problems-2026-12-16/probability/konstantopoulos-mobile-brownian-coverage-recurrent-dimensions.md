# Mobile Brownian coverage in the recurrent dimensions

This is the recurrent-dimensional companion to [the transient-dimensional theorem](konstantopoulos-mobile-brownian-coverage-gumbel.md), with the same model: Poisson particles of fixed intensity \(\lambda>0\) in \(\mathbb R^d\), independent Brownian motions with generator \(\Delta/2\), fixed detection radius \(a>0\), and continuum cover time \(T_R\) of \([0,R]^d\). Write \(H_t(K)=\int P_x(\tau_K\le t)\,dx\) for the mean heat content of a compact target \(K\), \(H_a(t)=H_t(B_a)\), and let \(G\) be standard Gumbel, with cdf \(\exp(-e^{-x})\).

* In \(d=2\), put \(L(t)=t/\log^2t\), \(\Gamma_a=4\pi\lambda^2/a^2\), and let \(b_R\) be the unique large solution of
  \[
  \lambda H_a(b_R)-2\log L(b_R)=2\log R+\log\Gamma_a.
  \]
  Then \(s_R=(\log b_R)/(2\pi\lambda)\) and \(b_R\sim(\log R)(\log\log R)/(\pi\lambda)\).
* In \(d=1\), put \(u_R=\log(\lambda R)-2\lambda a\), \(b_R=\pi u_R^2/(8\lambda^2)\), and \(s_R=\pi u_R/(4\lambda^2)\), for all sufficiently large \(R\).

In both cases
\[
  (T_R-b_R)/s_R\ \Rightarrow\ G
\]
with convergence of every fixed positive absolute moment. In particular \(\mathbb ET_R=b_R+\gamma_{\mathrm E}s_R+o(s_R)\) and \(\operatorname{Var}T_R\sim(\pi^2/6)s_R^2\). The planar variance is asymptotic to \((\log\log R)^2/(24\lambda^2)\); the linear variance to \(\pi^4(\log R)^2/(96\lambda^4)\).

The first-order means and weak relative concentration are prior: [Peres–Sinclair–Sousi–Stauffer, Theorem 1.4](https://link.springer.com/content/pdf/10.1007/s00440-012-0428-1.pdf#page=4), answering the earlier mean question of Konstantopoulos. [Gracar–Jahnel–Lüchtrath–Vu, §2.4, p. 7](https://arxiv.org/pdf/2602.22109#page=7) ask about characteristics beyond the mean, including variance. We address their fixed-radius Brownian specialization, not general Lévy motions, random radii, or the large-deviation question. The planar mosaic argument uses the transient companion's mesh method; [Hall's static high-intensity mosaic](https://link.springer.com/content/pdf/10.1007/BF02451430.pdf) is a precursor for the tangent plane mechanism. In dimension one the Boolean interval representation and clump/queue connection are classical: see [Hall's linear mosaic](https://doi.org/10.2307/1427144) and [heavy-traffic clump length results](https://doi.org/10.1016/0304-4149(85)90028-6). The line argument below is a direct proof in the Brownian increasing-length regime, including the moment assertion; we do not claim a new general clump limit.

## 1. Planar first variation on the needed scale

Two elementary heat-content facts will be useful. For every compact target \(K\), reversibility of Brownian motion under Lebesgue measure and the Markov property give
\[
 H_{t+h}(K)-H_t(K)=\int P_y(\tau_K>t)P_y(\tau_K\le h)\,dy .                 \tag{1}
\]
Indeed reverse the path up to \(t\) on the event that the first \(t\) units missed \(K\), then condition on the continuation from the endpoint. Thus \(t\mapsto H_t(K)\) is concave, continuous, locally absolutely continuous on \((0,\infty)\), with \(H_t'(K)\le [H_t(K)-|K|]/t\) a.e. Continuity at zero follows by bounding the difference by \(H_h(K)-|K|\), which vanishes by Gaussian domination and compactness. In \(d=2\) one has \(H_a(t)\sim 2\pi t/\log t\), uniformly for \(a\) in any compact subinterval of \((0,\infty)\), by Brownian scaling and the usual planar sausage formula (e.g. [PSSS, Eq. (8)](https://link.springer.com/content/pdf/10.1007/s00440-012-0428-1.pdf#page=5)). For an alternative normalization check, \(E_r e^{-\xi\tau_{B_a}}=K_0(\sqrt{2\xi}r)/K_0(\sqrt{2\xi}a)\) for \(r>a\), by the decaying radial ODE, and
\[
 \int_0^\infty e^{-\xi t}H_a(t)\,dt
 =\frac{\pi a^2}{\xi}+
 \frac{2\pi aK_1(a\sqrt{2\xi})}{\xi\sqrt{2\xi}\,K_0(a\sqrt{2\xi})}
 \sim\frac{2\pi}{\xi^2\log(1/\xi)}
\]
as \(\xi\downarrow0\); apply Karamata for the nondecreasing function. Hence \(H'_a(t)\sim 2\pi/\log t\) at differentiability points, by the upper/lower secants between \(t\) and \((1\pm \delta)t\), for each fixed \(0<\delta<1\). This verifies existence/uniqueness of the large centering solution and the increment \( \lambda[H_a(b_R+xs_R)-H_a(b_R)]\to x\) for fixed real \(x\). For any target contained in a bounded ball, concavity gives the uniform bound \(H_t'(K)\le C/\log(2+t)\) for \(t\ge1\).

Write \(u_a(t,r)=P_{re_1}(\tau_{B_a}>t)\), \(r\ge a\). Uniformly for \(a\) in compact positive intervals and \(a<r\le a+M\) with \(M\) fixed,
\[
 u_a(t,r)= (2+o(1))\frac{\log(r/a)}{\log t},\quad t\to\infty.               \tag{2}
\]
For \(0<t\le1\) one also has \(u_a(t,r)\le C(r-a)/\sqrt t\); for \(t\ge1\), \(u_a(t,r)\le C(r-a)/\log(2+t)\). For (2), stop in the annulus \(a<|x|<q\). The probability of exiting through \(q\) is exactly \(\log(r/a)/\log(q/a)\), while the expected exit time is
\[
 \frac{a^2-r^2}{2}+\frac{q^2-a^2}{2\log(q/a)}\log(r/a).
\]
Use \(q=\sqrt t/\log t\) and Markov's inequality for the upper bound. For the lower bound use \(q=\sqrt t\log t\) and multiply the outer exit probability by \(P_q(\tau_{B_a}>t)=1-O(e^{-c\log^2t})\), from the reflection bound for a Brownian displacement. For small times, before hitting \(a\) the radial Bessel drift is at most \(1/(2a)\), so compare pathwise with the same one-dimensional Brownian motion plus constant positive drift, started at \(r-a\); its exact first-passage survival is at most \(C(r-a)/\sqrt t\) by reflection. These arguments preserve the factor \(r-a\) even when it is arbitrarily small. For \(r\ge a+c\), \(u_a(t,r)\ge c'/\log t\) uniformly at large \(t\), by radial monotonicity (couple the one-dimensional radial diffusions with the same noise until hitting \(a\)).

Let \(A_t=B_{a_t}\), \(a_t\to a>0\), and let \(K_t\supset A_t\) be radially filled with continuous radius \(a_t+\epsilon_t f_t(\theta)\), where \(\epsilon_t>0\), \(\epsilon_t\to0\), \(0\le f_t\le M\), and \(f_t\to f\) uniformly on the unit circle. Then
\[
 \frac{H_t(K_t)-H_t(A_t)}{\epsilon_t L(t)}
 \ \longrightarrow\ \frac{4\pi}{a}\int f\,d\sigma,                        \tag{3}
\]
where \(\sigma\) is uniform probability on the circle. Here \(t\to\infty\), with no lower bound on \(\epsilon_t\). To prove this, suppress subscripts. For \(D=K,A\) define the measure
\[
 M_D(ds,dy)=\int_{D^c}P_x(\tau_D\in ds,\ B_{\tau_D}\in dy)\,dx .
\]
By the strong Markov property at the first hit of \(K\),
\[
 H_t(K)-H_t(A)=\int_{K\setminus A} u_{a_t}(t,|x|)\,dx+
 \int_{[0,t]\times\partial K} u_{a_t}(t-s,|y|)\,M_K(ds,dy).               \tag{4}
\]
The inside term is \(O(\epsilon_t)\), negligible after division by \(\epsilon_t L(t)\).

Under the maps \((s,y)\mapsto(s/t,y/|y|)\), the measures \(M_A/(t/\log t)\) converge vaguely to \(2\pi\,ds\,\sigma(d\theta)\). Indeed the incoming angular distribution is uniform at each time by rotation, and the time cumulative masses are \(H_{st}(A)-|A|\). The same convergence holds for \(M_K/(t/\log t)\). To see it against a continuous bounded test supported on a bounded time interval \([0,J]\), use a common Brownian motion to hit \(K\), then \(A\). Since \(\tau_K\le\tau_A\), only K-hits by \(Jt\) matter, of integrated mass at most \(H_{Jt}(B_{a_t+\epsilon_tM})=O_J(t/\log t)\). Starting at \(y\in\partial K\), the additional delay exceeds \(\eta t\) with probability at most \(C_\eta\epsilon_t/\log t\) by (2). The arriving angular position at \(A\) differs from \(y/|y|\) by more than \(\eta\) with probability \(O_\eta(\epsilon_t)\): the exterior disk harmonic measure is the interior Poisson kernel at \(a_t^2y/|y|^2\) by inversion, and hence is \(O_\eta(1-a_t/|y|)\) away from that angle. If \(y\in A\) the delay and difference are zero. The excluded starting set \(K\setminus A\) costs \(O(\epsilon_t)\). Uniform continuity of the test with \(\eta\downarrow0\) gives the claimed convergence. Time truncations to \([\delta,1-\delta]\) are also allowed since the limiting time measure has no atoms.

On \(\delta t\le s\le(1-\delta)t\), (2) gives
\[
 u_{a_t}(t-s,a_t+\epsilon_t f_t(\theta))
 =\frac{\epsilon_t}{\log t}\left[\frac2a f(\theta)+o(1)\right]
\]
uniformly in \(s,\theta\). Thus this part of (4), divided by \(\epsilon_t L(t)\), tends to \((1-2\delta)(4\pi/a)\int f\,d\sigma\). For \(s\le\delta t\) use the bound \(C\epsilon_t/\log t\) and \(\limsup M_K([0,\delta t]\times\partial K)/(t/\log t)\le2\pi\delta\). For \(s\ge(1-\delta)t\) the time marginal has density at most \(C/\log t\) by (1), so (2) and the small-time bound dominate this contribution by
\[
 \frac{C\epsilon_t}{\log t}
 \left(\int_0^1 v^{-1/2}\,dv+\int_1^{\max(1,\delta t)}\frac{dv}{\log(2+v)}\right).
\]
The normalized limsup is \(O(\delta)\). Now send \(\delta\downarrow0\) to prove (3).

## 2. Planar mesh Poisson limit, continuum recovery and moments

The exact marked Poisson void probability for all points \(y_i\) to remain undetected by time \(t\) is \(\exp[-\lambda H_t(\bigcup_i(B_{a_t}+y_i))]\). Conditional on vacancy of 0, apply (3) to that union including the origin, with \(y_i=z_i/L(t)\) where \(z_i\) are fixed. Its radial function is \(a_t+L(t)^{-1}[\max(0,\max_i z_i\cdot\theta)+O(1/L(t))]\) uniformly. Thus the finite joint local vacancy law is the zero cell of the stationary isotropic Poisson line mosaic, with outward normals \(\theta\) and distances \(s>0\) of intensity \(\beta_a\sigma(d\theta)\,ds\), \(\beta_a=4\pi\lambda/a\). As in the transient companion's cell argument, line intersections by Mecke have intensity \((\beta_a/2)^2 E|\det(\Theta_1,\Theta_2)|/2=\beta_a^2/(4\pi)\), equal to cell intensity (each bounded cell has one minimum of a generic linear functional; each vertex is such a minimum in exactly one adjacent cell). This is \(\Gamma_a\).

For the uniform two-point bound, we show that for \(a_t\) near \(a\), all \(y\) and all sufficiently large \(t\),
\[
 H_t(B_{a_t}\cup(B_{a_t}+y))-H_t(B_{a_t})
       \ge c L(t)\min(|y|,1).                                            \tag{5}
\]
If \(0<|y|\le r_0\) for small fixed \(r_0\), use (3) with \(\epsilon=|y|\), normalized radial excess tending uniformly to \((\theta\cdot y/|y|)_+\), and rotation. Its joint limit as \(t\to\infty, |y|\to0, a_t\to a\) gives a uniform positive lower coefficient for sufficiently large \(t\) and all \(0<|y|\le r_0\). For \(r=|y|\in[r_0,2a_t+\eta]\), fix \(0<2\eta<r_0\), rotate \(y=re_1\), and enlarge the reference ball to radius \(a_t+2\eta\). At the point \((a_t+2\eta)e_1\), the shifted disk has a uniform positive inside clearance \(\min(r_0-2\eta,\eta)\). It contains a fixed angular patch of a small radial outward bump of that enlarged ball. Choose a fixed nonnegative continuous bump with positive integral, and small amplitude \(\epsilon_0>0\); (3), in its joint uniform form for radii near \(a+2\eta\), gives heat-content difference at least \(c'\epsilon_0 L(t)\) for this radial perturbation, for all \(t\) large. Indeed (3) implies a uniform lower bound for each such fixed profile and all sufficiently small amplitudes, of which \(\epsilon_0\) is one. The event “hit the bump but not the enlarged ball” is contained in “hit \(B_{a_t}+y\) but not \(B_{a_t}\)”; this proves the required lower bound. If \(r>2a_t+\eta\) the two disks are disjoint and separated by \(\eta\). By reflection interchanging the disks, half the integrated first-union-hit mass by \(t/2\) hits the shifted one first (including time-zero starts in the disks). At that hit, the subsequent probability to avoid the original disk through \(t\) is at least \(c'/\log t\) by (2) and radial monotonicity. The incoming mass is at least \(H_{a_t}(t/2)/2\). This proves (5) uniformly even at distances tending to infinity.

Here is the mesh step with the planar scales made explicit. Along \(t\asymp\log R\log\log R\), write \(p_t=e^{-\lambda H_{a_t}(t)}\) and suppose \(R^2L(t)^2p_t\to\Lambda\in(0,\infty)\). Put a grid of spacing \(c_0/L(t)\) in \([0,R]^2\) with fixed \(c_0>0\). A representative is a vacant grid point with no lexicographically previous vacant grid point within distance 1. Some representative exists if and only if there is any vacant grid point. A pair within distance 1 cannot both be representatives. Conditional on vacancy of an interior point (at distance \(>1\) from the boundary), its representative probability tends to \(p(c_0)\), the probability that the line-mosaic zero cell contains no earlier point of the \(c_0\)-grid. Finite lists converge by inclusion-exclusion and the local void law; all other points within distance 1 cost a summable union bound \(\sum_{|k|>K}e^{-c'c_0|k|}\) by (5). The missing edge strip contributes \(O(R L(t)^2p_t)=o(1)\). The mean count tends to \(\Lambda p(c_0)/c_0^2\); \(p(c_0)>0\) since finitely many suitable nearby planes can enclose 0 in a ball smaller than the grid spacing with positive probability.

Discard all Brownian marks of maximum displacement greater than \((\log R)^2\); the probability that any discarded mark affects the cube is \(O(R^{-M})\) for every fixed \(M\), uniformly when \(t\asymp\log R\log\log R\). For example use Campbell and the bound \((R+2a+2S)^2\) on the volume of initial positions of a mark with maximum \(S\) that hits the cube, then the Gaussian tail of \(S/\sqrt t\). Dependencies of the truncated indicators lie in a neighborhood of radius \(2((\log R)^2+O(1))\), of polylogarithmic grid size. For pairs in the neighborhood beyond distance 1, the joint probability is at most \(p_t \exp(-c L(t))+O(R^{-M})\) by (5). The error also bounds any discrepancy of truncated and full indicators; retain the exact zero bound at distances \(\le1\). Here \(L(t)\asymp\log R/\log\log R\), so this joint probability summed over all local pairs tends to zero, as does the sum of products of the marginal probabilities. The dependency-graph Poisson bound therefore gives grid coverage probability tending to
\[
 \exp\{-\Lambda p(c_0)/c_0^2\}.
\]
The stationary random-shift grid argument from the transient companion yields \(p(c_0)/c_0^2\to\Gamma_a\): the left-hand side is the intensity of cells containing a grid point (send the first grid point to the cell's distinguished vertex), and each bounded open cell eventually meets every grid shift. Finite vertex intensity allows dominated convergence on the vertex count in a unit window. For clarity, cells are bounded a.s. by lines in finitely many directional cones around each rational point, and each open cell contains a rational point.

At \(t=b_R+xs_R\) for fixed real \(x\), \(\Lambda=e^{-x}/\Gamma_a\) with \(a_t=a\) by the centering and (1). Every continuum point is within \(\sqrt2\,c_0/L(t)\) of the grid (round each coordinate down). Thus coverage of the lower-radius grid \(a_t=a-\sqrt2\,c_0/L(t)\) suffices for continuum coverage at \(a\), and the latter implies coverage of the grid at \(a\). By the concentric case of (3), \(\Lambda\) for the lower radius is multiplied in the limit by \(\exp(\sqrt2\,c_0\beta_a)\). Sending first \(R\to\infty\), then \(c_0\downarrow0\), proves the planar cdf.

For moments put \(t=b_R+xs_R\) with \(x\ge0\). The lower-radius grid union bound and (3), whose concentric estimate is bounded uniformly for all large \(t\), give
\[
 P(T_R>t)\le C[L(t)/L(b_R)]^2 e^{-\lambda(H_a(t)-H_a(b_R))}.
\]
The ratio is at most \(t/b_R\le1+x\) for \(R\) large. By (1) and the slope asymptotic, the exponent is at least \(c x\log b_R/\log(2+t)\ge c'x/(1+\log(1+x))\). This gives an all-moments-integrable bound \(C(1+x)^2e^{-c''\sqrt x}\) for \(x\ge1\). For the left tail \(t=b_R-xs_R\in[b_R/2,b_R]\), keep \(c_0\) fixed and \(a_t=a\). Uniformly in this interval the truncated representatives have mean \(\ge c R^2L(t)^2p_t\ge c'e^{c'' x}\) by the interior conditional limit, (1), and the superpolynomial error. The same local-pair count bounds their variance by a constant times their mean, since the local joint sum is at most polylogarithmic times \(\exp(-cL(t))\) times the mean plus negligible errors; nonneighbors are independent. Chebyshev and truncation give \(C e^{-c''x}+O(R^{-M})\). For \(0\le t<b_R/2\), use monotonicity and the endpoint bound; the remaining standardized interval has length \(O(b_R/s_R)=O(\log R)\). At negative times its left tail is zero. This proves convergence of all absolute moments.

## 3. The line via exposed interval starts

At deterministic time \(t\), accumulated detections are a stationary Boolean union of intervals \([z,z+J]\), where the left endpoints form a Poisson process of intensity \(\lambda\), with independent lengths
\[
 J=2a+\sqrt t\,V,\qquad V=\max_{s\le1}B_s-\min_{s\le1}B_s .
\]
Indeed shift each Poisson mark's starting position by its Brownian minimum minus \(a\); translation of Lebesgue measure for each mark proves the assertion even though the shift and length are dependent before displacement. The mean is \(H_a(t)=2a+\sqrt{8t/\pi}\) by the reflection principle. Put \(p_t=e^{-\lambda E J}\). A left endpoint is exposed if no other interval from its left covers it. Except for almost surely absent endpoint ties, an exposed start is exactly a right endpoint of a vacant gap. Local finiteness of intersecting intervals (since \(EJ<\infty\)) and unbounded Poisson left endpoints justify this correspondence. The mean density of exposed starts is \(\lambda p_t\) by Mecke. The two-point density at separation \(y>0\) is exactly
\[
 \rho_2(y)=\lambda^2 P(J<y)\,p_t\,e^{-\lambda E\min(y,J)}.                 \tag{6}
\]
Indeed the interval rooted at the first start must not reach the second, and every remaining mark must avoid both locations. For a mark of length \(J\), the union of forbidden start locations has length \(J+\min(y,J)\).

Uniformly when \(t\asymp(\log R)^2\), truncate lengths to the retained marks \(J\le D=(\log R)^2\), deleting longer intervals. The probability of any deletion affecting \([0,R]\) is bounded by \(\lambda E[(R+J)1_{\{J>D\}}]=O(R^{-M})\) for every \(M\), from the Gaussian tail of \(V\). Partition \([0,R]\) into intervals of length at most \(a\). Each such interval has at most one exposed start, even in the truncated model, because every retained length is at least \(2a\). Their indicators have a dependency graph of range \(D+2a\) since exposure only queries retained starts up to \(D\) to the left. When \(R\lambda p_t\to\Lambda\in(0,\infty)\), the sum of marginal products is \(O(R D p_t^2)+o(1)\). By (6), the summed pair probabilities are at most
\[
 C R p_t\int_0^{2D+2a}P(J<y)e^{-\lambda E\min(y,J)}\,dy+o(1).             \tag{7}
\]
The \(o(1)\) here and in the product sum absorb the superpolynomial deletion probability times the number of near pairs. The integral tends to zero: \(P(J<y)\to0\) at fixed \(y\) since \(V>0\) a.s., and \(E\min(y,J)\ge c\min(y,\sqrt t)\) using \(P(V>1)>0\). Apply dominated convergence up to \(\sqrt t\), and bound the rest by \(C D e^{-c'\sqrt t}\). The dependency-graph Poisson bound gives the cdf of the exposed-count zero event as \(e^{-\Lambda}+o(1)\). A failure of continuum coverage either gives an exposed start in \((0,R]\) or leaves \(R\) vacant, an extra event of probability \(p_t\to0\). Conversely an exposed start in \((0,R]\) has an uncovered left neighborhood within \([0,R]\). Thus coverage probability has the same limit. At \(t=b_R+x s_R\), direct substitution yields \(R\lambda p_t\to e^{-x}\).

For the right tail, no truncation is needed: the preceding coverage criterion and the mean give \(P(T_R>t)\le(1+\lambda R)p_t\). At \(t=b_R+x s_R\) with \(x\ge1\) the square-root increment in \(H_a(t)\) is bounded below by \(c\sqrt x\) for \(R\) large (rationalize the difference and use \(s_R/b_R=2/u_R\)). For the left tail \(t=b_R-xs_R\in[b_R/2,b_R]\), the mean of the truncated exposure count is at least \(c R p_t\ge c'e^{c''x}\). Formula (7), with the \(o(1)\) bound on its integral uniform for \(t\) in this interval and with the deletion error uniform, bounds the variance by a constant times the mean. Chebyshev gives \(C e^{-c''x}+O(R^{-M})\). The sub-\(b_R/2\) interval again uses monotonicity and has standardized length \(O(\log R)\), so the probability integrals for every fixed absolute moment converge. Closed-ball cover events at a deterministic time agree with the cover time by compactness, continuity, and local finiteness on bounded time intervals. In dimension two the same conclusion for open detection balls follows by the lower-radius grid sandwich, and on the line it follows since locally finite intervals have no coincident endpoints at a deterministic time.