# Aldous's uncapped box limit for every bounded cost law

In [Aldous, *Optimal flow through the disordered lattice*, Ann. Probab. 35 (2007), Conjecture 23, p. 436](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=40), write \(\gamma_\infty(\kappa)=\lim_{B\to\infty}\gamma(\kappa,B)\) and let \(g(\kappa)\) be the liminf of the normalized expected uncapped torus optimum. For every iid cost law \(\kappa\) supported on \([0,b]\), we prove
\[
 \boxed{\quad \lim_{M\to\infty} M^{-2}c_{M,\infty}(\kappa)=\gamma_\infty(\kappa).\quad}
 \tag{1}
\]
If \(\kappa_s^-=(1-s)\kappa+s\delta_0\), we also prove
\[
 \lim_{s\downarrow0}\gamma_\infty(\kappa_s^-)\ \le\ g(\kappa)
 \ \le\ \limsup_N N^{-2}\mathbb E_\kappa\operatorname{cost}_{(N)}(\mathbf c,\infty)
 \ \le\ \gamma_\infty(\kappa).
 \tag{2}
\]
In particular, for every fixed law \(\mu\) supported on \((0,b]\), the three limits in Conjecture 23 exist and agree at all but at most countably many \(p\in[0,1]\) along \(p\delta_0+(1-p)\mu\): any possible exceptions must be at the right discontinuities not controlled by (2). There is **no claim of global convergence at them**. The previously proved uniformly positive class and the entire \(\kappa(\{0\})\ge1/2\) zero phase are credited to the other two notes in this Aldous package; here the new box statement holds for all bounded laws, and the directional global statement allows both an atom below the critical zero density and arbitrarily small positive costs.

We use the exact box and port notation of the [positive-bounded companion](./aldous-disordered-lattice-flow-uncapped-uniformly-positive-costs.md). In particular, \(V_m(Q,c)\) is the local uncapped optimum for deterministic port pairs \(Q\); overbars indicate expectation in the specified law. The fixed-box local-to-global inequality there, from Aldous Proposition 17, gives
\[
 \gamma_\infty(\lambda)\le M^{-2}c_{M,\infty}(\lambda)
 \quad\text{for every }M,\lambda .
 \tag{3}
\]
This needs only bounded costs, as for each fixed \(Q\) every simple-path routing has load at most \(|Q|\). Aldous's capped theorem gives the last bound in (2). Coupling iid laws and using the old optimal flow as a competitor both ways shows that each \(\gamma(\lambda,B)\) is \(2B^2\)-Lipschitz in the \(L^1\) coupling distance of costs. Taking the infimum over \(B>1/4\) makes \(\gamma_\infty\) upper semicontinuous. It is also increasing in cost stochastic order.

## 1. Uniform small change from resampling one local edge

Fix \(D\) and consider matrices of mass at most \(m\) with all port entry-plus-exit marginals at most \(D\). Uniform internal-vertex routing ([Aldous Lemma 9](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=17)) gives load at most \(4D\), path length \(O(m)\), and \(V_m\le C_{b,D}m^2\). We claim
\[
 \sup_{Q,\ c,c'\text{ differing on one iid edge}} |V_m(Q,c')-V_m(Q,c)|
 \le \varepsilon_m m^2,\qquad \varepsilon_m\longrightarrow0.
 \tag{4}
\]
All costs here may be zero. For a paid half-edge the existing load is at most \(D\), giving the bound \(bD^2\).

For an internal edge, center concentric square layers at one endpoint, and take \(R=\lfloor\sqrt m\rfloor\). Choose simple optimal paths in the old environment. Temporarily remove all paths using the edge with at least one port anchored within sup distance \(R\). Their matrix has mass \(O(DR)\) since at most \(O(R)\) ports are anchored there, and every marginal remains bounded by \(D\). Route this matrix anew through uniform internal vertices. Its energy is \(O_b(D^2mR)\), using maximum load \(4D\) times total traversals \(O(mDR)\).

For each remaining used path through the edge both ends are outside all layers \(2\le r\le R\). Split this path's mass in proportions \(w_r=(1/r)/\sum_{j=2}^R(1/j)\). For portion \(r\), replace its middle segment between visits to layer \(r\) on either side of the changed edge by a path along the layer. The layer intersected with the square is a connected chain or circuit with \(O(r)\) edges: for \(r\le m/4\) at most one vertical side and one horizontal side of the ring are clipped, and any clipped sides are adjacent. The chosen detours avoid the changed edge. The layers are edge disjoint and their added loads are bounded by \(mw_r\); the added energy is at most \(Cb m^2\sum_r r w_r^2=O_b(m^2/\log R)\). Cycle deletion can only help. The inherited portions use no changed edge. The triangle inequality in the weighted \(\ell^2\) norm therefore gives
\[
 \sqrt{V_m(Q,c')}\le\sqrt{V_m(Q,c)}+
 C_{b,D}\left(\frac{m}{\sqrt{\log R}}+\sqrt{mR}\right).
\]
Using \(V_m\le C_{b,D}m^2\) and symmetry proves (4).

## 2. Simultaneous local concentration at a deterministic intermediate parameter

Fix an arbitrary law \(\lambda_0\) on \([0,b]\), an extreme \(d\in\{0,b\}\), and a nondegenerate interval \(I\subset(0,1)\). Sample \(\lambda_t=(1-t)\lambda_0+t\delta_d\) by iid Bernoulli resets of base costs \(Z_e\sim\lambda_0\). For any deterministic \(Q\) as in §1, \(H_m(t)=\bar V_{m,\lambda_t}(Q)\) is a polynomial by the finite product expansion. Its derivative has fixed sign and
\[
 |H'_m(t)|=\sum_e\mathbb E
     |V_m(Q;C_{-e},d)-V_m(Q;C_{-e},Z_e)|,
 \tag{5}
\]
with other edges iid \(\lambda_t\), independent of \(Z_e\). If a single cost is resampled from \(\lambda_t\), the absolute change is bounded by the sum of the two differences to its extreme \(d\). In expectation it is bounded by twice the corresponding summand in (5). By (4) and Efron–Stein,
\[
 \int_I m^{-4}\operatorname{Var}_{\lambda_t}(V_m(Q,C))\,dt
 \le C_{b,D}\varepsilon_m ,
 \tag{6}
\]
since the total variation of \(H_m(t)\) on \(I\) is at most \(C_{b,D}m^2\).

Consider a fixed bounded number of port blocks with each active size \(\ge c_*m\), and matrices constant on each block product. Round their block masses down to multiples of \(\eta m\) for total mass \(m\). There are uniformly finitely many net elements. For each, the summed integrated normalized variances tend to zero by (6), and thus there is **one deterministic** \(t_m\in I\) where the sum of all the normalized variances tends to zero. This selection uses no observed environment. Every normalized smoothed \(Q\) dominates a net element, and the residual has marginals \(O_{c_*}(\eta)\); its uniform-vertex routing has square-root cost \(O_{b,c_*}(\eta m)\). Hence by order and the triangle inequality the net gives a uniform \(O_{b,c_*}(\eta m^2)\) error for both the random and mean optima. Taking fixed \(\eta\) sufficiently small for any desired \(\varepsilon>0\), Chebyshev and a finite union bound give events of probability \(1-o(1)\), at the selected \(t_m\), on which
\[
 V_m(Q,C)\ge \bar V_{m,\lambda_{t_m}}(Q)-\varepsilon |Q|^2
 \tag{7}
\]
for every smoothed \(Q\). Homogeneity gives the statement from mass \(m\) for unbounded mass, including zero separately. No concentration at a preassigned reset parameter is asserted.

## 3. Subcritical cheap clusters and local mark limits

Fix a **source** law \(\sigma\) with \(\sigma(\{0\})<1/2\); choose a fixed \(a>0\) with \(\sigma([0,a))<1/2\). Call edges of cost \(<a\) cheap. On the torus use any simple-path optimum, then recenter uniformly as in the positive companion. The competitor of Aldous Lemma 6 gives total optimal cost \(O_b(N^2)\), so for every translated edge \(e\),
\[
 \mathbb E[f_e^2\mathbf1_{\{c_e\ge a\}}]\le C_{a,b}.
\]
An edge in a cheap cluster \(S\) has load at most the sum of loads on the noncheap edges touching \(S\), plus \(|S|/N\). Indeed, each used simple path meeting it either starts inside \(S\), or first enters by a boundary edge. The total originating mass at a vertex is \(1/N\).

The probability a vertex or edge at distance \(r\) from a fixed cheap edge touches its cheap cluster is at most \(C e^{-c r}\) by [subcritical percolation sharpness](https://doi.org/10.1007/BF01212322) and the square-bond threshold \(1/2\). This estimate is uniform on the torus: explore only to distance at most \(\lfloor N/4\rfloor\) in the unbiased lifted neighborhood, which is injectively embedded, and for larger torus distances reduce to that radius (the diameter is \(O(N)\)). Fix \(3/2<q<2\). Minkowski over the possible incident noncheap edges \(j\), with Hölder in the form
\[
 \|f_j\mathbf1_{\{c_j\ge a\}}\mathbf1_A\|_q
 \le \|f_j\mathbf1_{\{c_j\ge a\}}\|_2\,\Pr(A)^{1/q-1/2},
\]
gives a uniform bound \(\sup_{N,e}\mathbb E f_e^q<\infty\). The cluster-size term is bounded also by Minkowski over its possible vertices. No independence of strategic loads and rare clusters is used.

Recut and mark the locally observed path segments exactly as in the positive companion §3. At each fixed \(m\) the random local mass has a uniformly bounded \(q\)-moment, by the sum of incoming loads and \(m^2/N\) of origins. Local laws are tight for vague convergence, and this moment gives uniform integrability on compactly supported mark tests. The annealed sum of all torus loads is \(O(N^2)\), so the probability law of the winding mark has bounded first moment and tight subsequences, and its limiting torus projection is uniform. Thus Aldous identities (39), (43)–(45) pass exactly as before: the limit is supported on boundary-to-boundary paths, with expected cost at most \(m^2g(\sigma)\), uniform \(q\)-moments on every port, and mean compatible port-matrix measures of drift \(u\) conditional on the mark \(u\). In the cost bound use lower semicontinuity of the nonnegative full-mark edge loads squared times cost, by increasing continuous compactly supported mark cutoffs. The same removal of a common mark-null singular support makes the mean matrix absolutely continuous with respect to the mark probability \(\Upsilon\), without changing either marked identity. In particular its mean mass is \(O_\sigma(m)\).

## 4. Comparison across an ordered reset interval

Take a **target** law \(\tau\) and a reset interval \(I\) with
\[
 \tau\preceq_{\rm st}\lambda_t\preceq_{\rm st}\sigma\qquad (t\in I),
 \tag{8}
\]
where \(\sigma\) is the fixed subcritical-zero source of §3. We prove
\[
 \limsup_M M^{-2}c_{M,\infty}(\tau)\le g(\sigma).
 \tag{9}
\]
Let \(K=\lfloor\delta M\rfloor,\ m=M-2K\), and use the square collar of the positive companion §4. From the marked \(m\)-box at source law \(\sigma\), first trim each segment with ports \(i,j\) by a factor
\(\min(1,T/f_i)\min(1,T/f_j)\), where \(f_i\) is the total port load (factor 1 at zero). Every resulting port load is \(\le T\), its expected square is \(O_\sigma(T^{2-q})\), and the lost mass has expectation \(O_\sigma(mT^{1-q})\) by the sum of the port excesses. The trimmed inner cost is no larger. Extend into the collar by the parallel block smoothing, with matching opposite partitions, each block of length \(\asymp K\). The \(L^2\) strip estimate from that companion gives expected added cost \(O_{\sigma,b}((Km+m)T^{2-q})\), including the newly paid inner halves. Sample missing costs with law \(\sigma\). Independently given the larger cost array, apply a per-edge monotone coupling to produce the smaller iid law \(\lambda_{t_M}\) from (7). Such a coupling is the conditional disintegration of the common-uniform quantile coupling; the environment need not be independent of the smoothed routing. Inequalities (8) ensure the same random routing costs no more in \(\lambda_{t_M}\).

Apply (7) to the trimmed smoothed matrix and use Jensen on its good-event mean. Its mass is deterministically \(O(mT)\), but its **expected squared mass** is also \(O_\sigma(m^2T^{2-q})\), by Cauchy–Schwarz over the ports. Thus the normalized concentration error in the trial cost is \(O_\sigma(\varepsilon T^{2-q})\). Restore the bad-event mean at \(o(M)\) square-root cost for fixed \(\delta,T,\varepsilon\), by the deterministic mass bound and block spreading. Now restore the missing trimmed mass to the **full original smoothed mean**: its expected mass is \(O_\sigma(mT^{1-q})\), so after block spreading its port marginals are \(O_\sigma(T^{1-q}/\delta)\). Uniform-vertex routing and the square-root triangle inequality bound the normalized square-root cost of this restoration by \(O_{\sigma,b}(T^{1-q}/\delta)\).

The full mean, rather than the trimmed one, retains compatibility and the original marked drift up to the collar movement. Just as in the positive companion, movement and the change of normalization introduce drift error at most \(CK/m^2\) per unit mass. Its integral is \(O_\sigma(\delta)\); the four straight-across corrections with marked coefficients restore exact isotropy at normalized square-root cost \(O_{\sigma,b}(\delta)\). Hence after sending \(M\to\infty\) and then \(\varepsilon\downarrow0\) at fixed \(\delta,T\),
\[
 \limsup_M M^{-1}\sqrt{c_{M,\infty}(\tau)}
 \le \sqrt{g(\sigma)+O_{\sigma,b}(\delta T^{2-q})}
       + O_{\sigma,b}(T^{1-q}/\delta+\delta).
\]
Here the deterministic isotropic matrix was constructed and estimated under \(\lambda_{t_M}\), so \(\tau\preceq_{\rm st}\lambda_{t_M}\) bounds its cost under the target \(\tau\) even though \(t_M\) may vary. Take \(\delta=T^{-1/2}\) and \(T\to\infty\). Both cutoff errors vanish since \(q>3/2\). This proves (9).

If \(\kappa(\{0\})<1/2\), use the **upper** tilt \(\kappa_s^+=(1-s)\kappa+s\delta_b\), \(b>0\), with source \(\sigma=\kappa_s^+\), target \(\tau=\kappa\), and a closed nondegenerate \(I\subset(0,s)\). The source has zero atom \((1-s)\kappa(\{0\})<1/2\). This gives boxed limsup \(\le g(\kappa_s^+)\le\gamma_\infty(\kappa_s^+)\), tending to \(\gamma_\infty(\kappa)\) by monotonicity and upper semicontinuity. Together with (3), this proves (1); for \(\kappa(\{0\})\ge1/2\) use the [zero-phase companion](./aldous-disordered-lattice-flow-zero-cost-phase.md). For (2) use the **lower** tilt, source \(\sigma=\kappa\), target \(\tau=\kappa_s^-\), and \(I\subset(0,s)\), for every sufficiently small positive \(s\) (the source is subcritical). Equations (3) and (9) now give \(g(\kappa)\ge\gamma_\infty(\kappa_s^-)\). In the zero phase this bound is automatic. This proves (2). Along \(p\delta_0+(1-p)\mu\) the lower tilt increases \(p\) from the right, and the function is decreasing, hence at most countably many strict right jumps. This reasoning does not assume right continuity at \(p=0\) or any other parameter. The original source includes the fixed-capacity theorem and the local mark/transport method, not (1) or (2) in this generality; a targeted search did not locate an intervening solution of the boxed part.
