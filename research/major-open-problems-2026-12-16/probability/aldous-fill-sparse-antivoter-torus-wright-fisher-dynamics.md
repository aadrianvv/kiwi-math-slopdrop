# Wright–Fisher dynamics for a torus with a fixed frustrated sign defect

**Scope and priority.** This is a dynamic companion to the transient and planar stationary laws for the sparse switch in [Aldous–Fill, Example 14.28](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S4.html). [Cox, 1989](https://www.stat.berkeley.edu/~aldous/260-FMIE/Papers/cox_1989.pdf), [Cox–Greven, 1990](https://doi.org/10.1007/BF01277982), and [Chen–Choi–Cox, 2016](https://doi.org/10.1214/14-AIHP639) establish Wright–Fisher limits for ordinary (unsigned) finite voter models. [Chen–Cox, 2018](https://arxiv.org/abs/1608.05736) includes independent mutation in the voter model and Fleming–Viot limits. Those mechanisms do not identify the effective mutation from a localized, possibly repeated and canceling sign change of a copied opinion. Standard signed graphical duality is due, e.g., to [Gantert–Löwe–Steif, 2005](https://www.numdam.org/article/AIHPB_2005__41_4_767_0.pdf); their infinite-graph ergodic results do not give this dynamic finite-size limit. The novelty here is the fixed signed defect, its exact effective drift, and uniform nonstationary approximation for the changing configuration. No new claim is made for the unmodified model.

**Theorem.** Adopt the setting of the two stationary notes: \(d\ge2\), the rate-one symmetric ordinary nearest-neighbour walk on the side-\(m\) torus with \(N=m^d\), any fixed finite symmetric rate/sign modification with endpoints in \(D\), positive-rate graph connected, and a negative signed cycle. Write \(\eta_t^m\) for the signed voter spin process, \(M_m(\eta)=N^{-1}\sum_x\eta(x)\), and let \(M_m(\eta_0^m)\Rightarrow \nu\) for an arbitrary sequence of initial laws (including deterministic configurations). Put
\[
 b_m=\begin{cases}N,&d\ge3,\\N\log m,&d=2.\end{cases}
\]
Then \((M_m(\eta^m_{b_m t}))_{t\ge0}\) converges in the Skorokhod \(J_1\) topology to the continuous diffusion on \([-1,1]\) with initial law \(\nu\) and generator
\[
          \mathcal L f(x)=\beta(1-x^2)f''(x)-\alpha x f'(x),\qquad
 (\alpha,\beta)=\begin{cases}
    (\lambda,\gamma_d), &d\ge3,\\
    (\pi/2,\pi/2), &d=2.
 \end{cases}                                                            \tag{1}
\]
Here \(\lambda=2\sum_v q_v^-h(v)>0\) is the infinite signed-return flux, and \(\gamma_d=1/G_d(0)\), exactly as in the transient stationary note. For the original Example 14.28, this is the dynamics of the staggered magnetization of the antivoter, with the per-person rate-one convention in §14.4's definition. If clocks are instead normalized to one across all sites together, multiply these physical time scales by \(N\). The invariant law of (1) is the affine image of \({\rm Beta}(\alpha/(2\beta),\alpha/(2\beta))\).

The theorem imports only the random-walk estimates in §1 of the transient note [transient stationary note](aldous-fill-sparse-antivoter-torus-beta-and-covariance.md) and §§1–2 of the planar note [planar stationary note](aldous-fill-sparse-antivoter-planar-torus-arcsine.md). In particular it does not assume local equilibrium for a nonstationary voter model.

## 1. Pointwise tuple algebra for the spin generator

Let \(A_m\) be the microscopic spin generator, \(P_s=e^{sA_m}\), \(f_k(\eta)=M_m(\eta)^k\), and \(f_0=1\). If the \(k\) coordinates are distinct, the spin generator on their product is the sum of the \(k\) signed walk generators \(L^\sigma_i\). For all times, the expectation of the product is the signed annihilating dual: launch independent ghosts, remove two at an equality, and keep the sign of each alive traversal, including the jump causing equality. The factors at the terminal configuration are the spins of the surviving ghosts, multiplied by all retained signs. This follows by the same generator calculation: a duplicate coordinate removes two identical spin factors at a collision. At initial repeated coordinates cancel in pairs at time zero.

For a fixed \(v\in D\), put \(F_{k,v}(\eta)=\eta(v)M_m(\eta)^{k-1}\), and for \(k\ge2\) put \(B_k(\eta)=\mathbb E[\eta(x)\eta(x+e)\prod_{i=3}^k\eta(U_i)]\), with \(x,U_3,\ldots,U_k\) independent uniforms and \(e\) an independent ordinary unit neighbour direction. Write \(r_v=2q_v^-\) and \(c_m=b_m/N\). Uniformly over all configurations,
\[
 b_m A_m f_k
  = c_m\{-k\sum_{v\in D}r_v F_{k,v}
         +k(k-1)(f_{k-2}-B_k)\}+O_k(c_m/N).                              \tag{2}
\]
For \(k=1\) omit the second term and the error. To prove (2), first sum the coordinate generators over all tuples, whose signed column deficits are exactly \(-r_v\). Off coincidence diagonals they agree with the spin generator. On exactly one pair diagonal, the two coincident-coordinate terms must be deleted, while the other coordinate terms already represent the spin generator of the \(k-2\) remaining spins. The deleted quantity is twice the signed adjacent product minus twice the shorter product, averaged over that position. A pair diagonal has uniform tuple mass \(1/N\), and two distinct pair equalities have mass \(O_k(N^{-2})\); \(N\) multiplication thus leaves at most \(O_k(1/N)\) from overlaps. The finitely many modified directed edges cost \(O_k(1/N)\) in the single-diagonal position averages. This proves (2), without taking a stationary expectation.

## 2. Uniform semigroup smoothing on the microscopic mixing window

Write \(s_m=m^2(\log m)^2\) for \(d\ge3\), and \(s_m=N\sqrt{\log m}\) for \(d=2\). For every fixed \(k\),
\[
 \|P_{s_m} f_k-f_k\|_\infty=o(1).                                        \tag{3}
\]
Indeed all ghosts in this expression start independently uniform. Keep the unconditioned ghosts, with unchanged stationary marginals at time \(s_m\). The probability of any sign or collision tends to zero, by the independent-uniform and finite-set hit estimates in the corresponding stationary note. On its complement the spin expectation is the unmodified product. All such comparisons are in uniform norm because a signed product of spins has absolute value at most one.

The other two smoothing statements, with errors in uniform norm, are
\[
 P_{s_m}F_{k,v}=H_m(v) f_k +o(1/c_m),\qquad
 P_{s_m}B_k=(1-\Gamma_m)P_{s_m}f_{k-2}+\Gamma_m f_k+o(1/c_m),             \tag{4}
\]
where \((H_m,\Gamma_m)=(h,\gamma_d)\) in \(d\ge3\), and \((h_R,\gamma_R)\) in \(d=2\). In the latter case \(R=\lfloor m/(\log m)^3\rfloor\), \(h_R\) is the expected sign on exiting the box started near \(D\), and \(\gamma_R\) is the probability that the relative ordinary pair exits that box before meeting. In both cases the remaining terminal time is the original deterministic \(s_m\), not a new random horizon.

In \(d\ge3\), repeat the transient stationary note's §§1–2 dual estimates with the *arbitrary deterministic terminal spin configuration* in place of its expectation. For the defect start, keep only the distinguished sign up to fixed \(a\), and let the positions mix independently for \(s_m-a\), first \(m\to\infty\), then \(a\to\infty\). The probability of a later sign is uniformly negligible in this order; the other ghosts and collisions have negligible probabilities. This proves the first assertion. For the adjacent translated pair, test meeting up to fixed \(a\), when ordinary rates suffice away from the finite defect; a later meeting before \(s_m\) has probability \(O(a^{1-d/2}+s_m/N)\). On the early-meet branch the other ghosts continue to the same deterministic \(s_m\), unconditionally independent of the two distinguished ordinary ghosts and their decision, giving \(P_{s_m}f_{k-2}\) (up to events of interactions with the distinguished pair, which are discarded in absolute norm). On the no-early-meet branch all \(k\) positions mix. The ordinary pair's early coalescence probability tends to \(1-\gamma_d\) in the ordered limits. Any exceptional translation near the defect has vanishing uniform mass. This proves (4) in transient dimensions.

For \(d=2\), put \(u_m=N/(\log m)^2\). The two mesoscopic stopping times in the planar note, for distinguished exit or relative pair hit/exit, lie before \(u_m\) except with probability \(o(1/\log m)\); the short-window bounds exclude all unintended early interactions in this absolute precision. After such a stop the residual deterministic horizon \(s_m-\tau\) is in \([s_m-u_m,s_m]\), which has the very same uniform mixing and \(o(1)\) macroscopic rare-event bounds of that note. On the *pair* hit branch the short spin product is precisely the one at deterministic horizon \(s_m\): use the entire independent histories of the other ghost group, with their own within-group annihilations/signs, without restricting them by any event of good behavior. Their evolution is independent of the distinguished ordinary pair's stopping decision. The only penalty comes from the removed early interactions with that pair and from the negligible late-stop tail; removing the imposed absence of early within-group events also costs only \(o(1/\log m)\) by the short-window bounds. The contribution of the hit branch is therefore \((1-\gamma_R)P_{s_m} f_{k-2}+o(1/\log m)\), not \((1-\gamma_R)f_{k-2}\). On the exit branch, relative-path conditioning leaves its random uniform common translation independent; at the stop its two absolute marginals are uniform after averaging that translation, the other underlying ghost positions are iid uniform, and the distinguished separation is \(R+O(1)\). On the residual window the probability of any sign or equality is \(o(1)\) on that branch, by the macroscopic estimates with the averaged uniform marginals and the separated ordinary difference. Product mixing gives \(f_k+o(1)\), and this error is multiplied by \(\gamma_R=O(1/\log m)\). All uses of independence are under ghost histories without exclusion of other events: bad histories are charged by their unconditional (early) or exit-conditional (late) probabilities. This yields the second assertion of (4).

For the first assertion in \(d=2\) a stronger signed exit norm than the stationary proof is needed:
\[
 \big\|\mathbb E_v[S_\tau\,;\,(\tau,X_\tau)\in\cdot]\big\|_{\rm TV}
                     =O(1/\log R)\quad (v\in D).                          \tag{5}
\]
Here \(S_\tau\) is the sign at the first distinguished exit \(\tau\). At a fixed \(v_0\) on a simple negative cycle, split by first positive jump-chain return to \(v_0\) or exit. The signed return subprobability on *time* has norm at most \(1-\varepsilon\) for a fixed \(\varepsilon>0\): there are both a positive length-two backtrack and the negative simple cycle as first-return paths, fully contained in the box. On either fixed path the return time has a positive continuous density on \((0,\infty)\), a convolution of fixed positive-rate exponentials, weighted by a fixed path probability. These two components have a positive common mass on \([1,2]\), which cancels in the signed measure. The signed joint exit-time/site measure satisfies renewal by convolution in time, so its norm is at most \(\varepsilon^{-1}\) times the exit-before-return probability, \(O(1/\log R)\) by the killed Green bound. A fixed path from \(v_0\) to \(v\) without returning to \(v_0\) gives the same order bound for escape before hitting \(v_0\) from \(v\), proving (5) at all \(v\in D\). This argument uses continuous rather than discrete physical time for cancellation of durations.

Stop that distinguished ghost at \(\tau\). Its sign is \(S_\tau\); the other underlying ghost positions at this independent random time are iid uniform as in the stationary proof. Ignoring their early interactions and \(\{\tau>u_m\}\) has cost \(o(1/\log m)\). Conditional on \((\tau,z)\) for \(\tau\le u_m\) and exit site \(z\), the expected residual dual product with starts \(z,U_2,\ldots,U_k\) is \(f_k+o(1)\) in uniform norm, uniformly in \((\tau,z)\), since \(z\) is remote and all interactions are unlikely on the residual window. Integrate the uniform error against the signed measure (5); the late-exit tail costs \(o(1/\log m)\) also for that signed measure. The total signed mass is \(h_R(v)\), giving the first assertion of (4).

## 3. Corrected martingales and the diffusion limit

Use \(g_{k,m}=P_{s_m} f_k\) as test observables. The spin generator commutes with its semigroup (finite state space), so (2)–(4) give
\[
 \|g_{k,m}-M_m^k\|_\infty=o(1),\qquad
 \|b_m A_m g_{k,m}-(\mathcal L x^k)(M_m)\|_\infty=o(1).                  \tag{6}
\]
For the drift use \(c_m\sum_v r_vH_m(v)\to\alpha\); for the quadratic coefficient use \(c_m\Gamma_m\to\beta\). In \(d=2\) these are exactly \((\log m)\lambda_R,(\log m)\gamma_R\to\pi/2\) by the planar calculation. In (4) the early hit term cancels the exact \(P_{s_m}f_{k-2}\) in the generator. Specifically the remaining term uses \(c_m\Gamma_m(P_{s_m}f_{k-2}- f_k)\), so (3) needs only its displayed \(o(1)\), not \(o(1/\log m)\). Every error surviving multiplication by \(c_m\) is covered by the stronger precision in (4).

Put \(Y_m(t)=M_m(\eta^m_{b_m t})\). For stopping times \(S\le T\) and \(0\le \delta\le1\) deterministic, Dynkin's formula for \(g_{1,m}\) and \(g_{2,m}\) on \([S,S+\delta]\), their uniformly bounded accelerated generators in (6), and their uniform closeness to \(Y_m,Y_m^2\), give in each case
\[
 \big|\mathbb E[Y_m(S+\delta)^j-Y_m(S)^j\mid\mathcal F_S]\big|
          \le C\delta+o(1),\qquad j=1,2.
\]
Combining the two with the \(\mathcal F_S\)-measurable coefficient \(-2Y_m(S)\) yields a conditional squared-increment bound \(C'\delta+o(1)\), uniformly in \(S\) and initial law. This proves Aldous tightness; no bound on the instantaneous bracket of a single corrected observable was assumed. The actual spins' total magnetization jumps are at most \(2/N\), so every \(J_1\) limit is continuous.

For each \(k\), apply the martingale property to \(g_{k,m}\) and pass to a subsequential continuous limit by (6), testing bounded continuous cylinder functions of the past. This gives the \(\mathcal L\) martingale problem for all polynomials and the asserted initial law. On the polynomials of degree at most \(k\), \(\mathcal L\) acts into the same finite-dimensional vector space. Solving the backward linear system \(e^{(t-s)\mathcal L}\) and applying the time-dependent polynomial martingale identity therefore fixes every conditional moment of \(Y(t)\) given its past up to \(s\). The moments fix probabilities on the compact interval. This yields uniqueness of all finite-dimensional laws and then of the continuous path law, so no additional initial local equilibrium is needed. The drift and bracket of the coordinate are those of \(dY=-\alpha Y\,dt+\sqrt{2\beta(1-Y^2)}\,dW\). The invariant beta law follows either by the stationary moment recurrence for (1) or its zero-current stationary density. In particular starting the torus process at stationarity yields the stationary version of this same diffusion.
