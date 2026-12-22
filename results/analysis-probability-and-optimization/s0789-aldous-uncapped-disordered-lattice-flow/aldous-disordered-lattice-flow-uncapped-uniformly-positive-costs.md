# Uncapped optimal flow on the disordered lattice with positive bounded costs

**Theorem.** In [Aldous, *Optimal flow through the disordered lattice*, Ann. Probab. 35 (2007), Conjecture 23, p. 436](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=40), suppose the iid edge-cost law \(\kappa\) is supported on \([a,b]\), where \(0<a\le b<\infty\). Then all three quantities in the conjecture agree:
\[
 \lim_{N\to\infty}N^{-2}\mathbb E\operatorname{cost}_{(N)}(\mathbf c,\infty)
 =\lim_{B\to\infty}\gamma(\kappa,B)
 =\lim_{M\to\infty}M^{-2}c_{M,\infty}.
\]
This covers arbitrary uniformly positive bounded laws, not the whole range of the printed conjecture, which also allows zero and arbitrarily small positive costs. The exponential-tail speculation (59) is not used or asserted. The new input is a Wardrop shell bound and concentration for uncapped local transports, combined with an \(L^2\) rather than a capacity-bounded collar. The original paper gives the fixed-capacity theorem, local marked identities and the local-to-global direction.

## 1. Notation and fixed-box upper bound

We keep the paper's normalization: path mass \(N^{-3}\) for each ordered pair of vertices of the \(N\times N\) torus, with total mass \(N\). Edge load \(f_e\) counts all traversals of an unoriented edge and cost is \(\sum_e c_e f_e^2\). Cycle deletion lets us use simple paths and finite linear constraints in every optimization. For the extended \(m\times m\) square, the \(4m\) ports are dangling half-edge endpoints. Write \(V_m(Q,\mathbf c)\) for its uncapped optimum with exact port-pair matrix \(Q\), \(\bar V_m(Q)=\mathbb E V_m(Q,\mathbf c)\), and \(|Q|\) for total mass. Internal costs and entrance half-edge costs on bottom and left have law \(\kappa\); top and right half-edges carry zero cost, as in Aldous §2.4. The cost function is convex in \(Q\); its square root is subadditive under adding nonnegative transport matrices, by adding feasible path flows and applying the weighted Euclidean triangle inequality. The latter also holds for \(\sqrt{\bar V_m}\) by the \(L^2\) triangle inequality. Both \(V_m\) and its mean are order-preserving and homogeneous of degree two.

A compatible matrix has exit marginal reflected onto the opposite ports equal to its entry marginal. Its drift is \(m^{-2}\sum_{p,q}(q-p)Q(p,q)\). We use the isotropic class \(\mathcal Q_m^{\rm iso}\) of Aldous (6)–(8): it consists of mixtures of compatible matrices with drift uniform modulo \(\mathbb Z^2\). In particular \(c_{m,\infty}=\inf_{Q\in\mathcal Q_m^{\rm iso}}\bar V_m(Q)\). For fixed \(m\) and fixed finite \(Q\), every simple-path routing has load at most \(|Q|\). Therefore Aldous [Proposition 17, p. 418](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=22) applied with any \(B>\max(1/4,|Q|)\) gives \(\gamma(\kappa,B)\le m^{-2}\bar V_m(Q)\). Thus, writing \(\gamma_\infty=\lim_{B\to\infty}\gamma(\kappa,B)\), we have
\[
 \gamma_\infty\le m^{-2}c_{m,\infty}\quad\text{for every }m .
 \tag{1}
\]
Conversely the capped theorem gives \(\limsup_N N^{-2}\mathbb E\operatorname{cost}_{(N)}(\mathbf c,\infty)\le\gamma_\infty\).

## 2. Uncapped concentration for smoothed boundary data

We first show a bounded-marginal estimate. Fix \(D\ge1\), and consider matrices with \(|Q|\le m\) and all port entry-plus-exit marginals at most \(D\). By [Aldous Lemma 9, p. 413](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=17) there is a routing with maximum load at most \(4D\) (send each pair through a uniformly chosen internal vertex). Thus every optimum has cost at most \(C_{b,D}m^2\) and \(\sum_{e:\,c_e>0}f_e^2\le C_{a,b,D}m^2\).

An optimal route of positive path mass is a shortest path for the nonnegative marginal lengths \(l_e=c_e f_e\). Indeed, moving an infinitesimal amount to a competitor of the same pair gives this by differentiating the quadratic objective. This also applies to subpaths: concatenate a cheaper replacement and delete cycles; the alternative has no larger marginal length than the concatenated walk.

Let an internal edge have load \(F\), and center lattice sup-norm layers at one of its endpoints. At radii \(2\le r\le\lfloor cF/D\rfloor\) with absolute sufficiently small \(c\), the port mass with at least one endpoint anchored within distance \(r\) is less than \(F\): at most \(C(r+1)\) ports lie there. There is therefore a used path through the edge with both endpoints outside. Its segment between visits to layer \(r\) can be replaced by a route lying on that layer inside the square. For \(r\le m/4\) this layer is a connected chain or circuit: clipping the square ring can delete at most one side in each coordinate, and two deleted sides are adjacent. The surviving side pieces still meet. It has at most \(C r\) edges. Here \(F\le |Q|\le m\), so our chosen range has \(r\le m/4\). The layer's total marginal length is at least \(aF\), and by Cauchy–Schwarz its energy is at least \(a^2F^2/(Cbr)\). The layers use disjoint edges. For \(F\) larger than a fixed constant depending on \(D\), their sum proves
\[
 F^2\log(2+F)\le C_{a,b,D}m^2 .
 \tag{2}
\]
Paid half-edges have loads bounded by \(D\) directly. Hence the maximum of \(f_e/m\) over all iid-cost edges of every such optimum is \(o(1)\), uniformly in \(Q,\mathbf c\).

For independent resampling of cost coordinate \(e\), the positive increase of \(V_m\) is at most \(b f_e^2\), using the old optimal flow as a competitor in the new environment. The two resampled environments are exchangeable. Efron–Stein and (2) give
\[
 \sup_Q\operatorname{Var}V_m(Q,\mathbf c)
 \le b^2 \sup_Q\mathbb E\sum_{e:\,c_e\ {\rm sampled}} f_e^4=o(m^4).
 \tag{3}
\]
The sup here has the above mass and boundary-marginal restrictions.

Fix any partition into a bounded number of port blocks with each active block of size at least \(c_*m\), for a fixed \(c_*>0\); unused ports can be ignored. Call a matrix smoothed if constant on each product of active blocks, zero otherwise. For any \(\eta>0\), round the total mass in each block product down in increments of \(\eta m\). For \(|Q|\le m\) this gives a net of bounded cardinality, uniform in \(m\), and \(Q^{-}\le Q\). The difference has port marginals \(O_{c_*}(\eta)\); its square-root cost is \(O_{b,c_*}(\eta m)\) by the same uniform-vertex routing. Since the normalized matrices have marginals bounded in terms of \(c_*\), the order and square-root bounds imply a uniform cost error \(O_{b,c_*}(\eta m^2)\), both pointwise and in mean. Applying (3) and a union bound to the finite net, for each fixed \(\varepsilon>0\) we obtain events \(G_m\) of probability \(1-o(1)\) on which all smoothed matrices \(Q\), without any mass bound, satisfy
\[
 V_m(Q,\mathbf c)\ge\bar V_m(Q)-\varepsilon |Q|^2 .
 \tag{4}
\]
For unbounded mass this follows by scaling to mass \(m\), not by asserting any additional tail. The constants can depend on the block proportions.

## 3. Marked local flows from uncapped global optima

Write \(g=\liminf_N N^{-2}\mathbb E\operatorname{cost}_{(N)}(\mathbf c,\infty)\). The uniform shortest-path routing of Aldous Lemma 6 gives global cost \(O_b(N^2)\) deterministically. In the uniformly positive environment, each optimum therefore has \(\sum_e f_e^2=O_{a,b}(N^2)\) and \(\sum_e f_e=O_{a,b}(N^2)\). Select optimal path flows measurably, for example by a secondary strictly convex minimization over the compact finite path-flow polytope. Translate the observation box uniformly on the torus. By uniform translation, each individual translated edge observation, including any boundary half-edge, has load second moment at most a constant independent of \(N\) and the position in the box. This assertion needs only the deterministic bound on the sum, not a translation-equivariant choice of optimum.

Fix \(m\), and follow [Aldous §4.4, pp. 426–431](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=30): cut each path into segments in the translated box, marking each segment by \(u\in\mathbb R^2\), the displacement of the full lifted path divided by \(N\). The segment paths range over a finite set. Along a subsequence realizing \(g\), the joint probability laws of (\(\mathbf c_{\rm box}\), random finite marked segment measure \(\nu\)) admit a weak subsequential limit with the vague topology for the second coordinate. In detail the total segment mass is bounded by the sum of incoming boundary loads plus the mass of paths starting inside, the latter \(m^2/N\); the bound above gives a uniform second moment for this total at fixed \(m\). The environment cube is compact, and bounded-total-mass sets are vaguely relatively compact. Let \((\mathbf c,\nu)\) denote a limit. The environment marginal is unchanged. Segment cost and individual squared segment loads, using the full mark space, are lower semicontinuous (approximate 1 on the mark space from below by continuous compactly supported functions). The spatial cost identity (39) and individual load estimates give
\[
  \mathbb E\sum_e c_e f_e(\nu)^2\le m^2g,\qquad
  \mathbb E f_e(\nu)^2\le C_{a,b}\quad\text{also on the half-edges}.
 \tag{5}
\]
Here local paid half-edges assign each original full edge its cost exactly once in the spatial identity. We may disregard the open square's terminal segments: formula (45) bounds their mean mass by \(2m^2/N\), hence the limit is supported on boundary-to-boundary paths.

For completeness the drift and compatibility bookkeeping does not require bounded capacity. The distribution \(\Upsilon_N(du)=N^{-1}\mathbb E\mu\{\omega_N\in du\}\) of a global path's mark is tight: \(N|u|_1\) is at most its length, whose mass integral is \(\sum_e f_e=O(N^2)\). On a further subsequence it converges to \(\Upsilon\), with uniform push-forward to the continuous torus since the finite push-forward is uniform on the \(N^{-1}\)-grid. For each compactly supported continuous test of \(u\), apply the paper's (43) and (44), which are exact counting identities: every lifted edge is counted by \(m^2\) box positions when half-edges are weighted as halves, and every exiting half-edge at a port is entering at the opposite port in the adjacent box. These tests pass to the limit by the first-moment uniform integrability just proved for the local total mass. Thus the mean port matrix measure \(\overline Q(du)=\mathbb E\operatorname{tra}(\nu)(du)\) has compatible entry and exit measures and drift vector measure \(u\,\Upsilon(du)\). If \(\overline Q\) has any part singular relative to \(\Upsilon\), take a common \(\Upsilon\)-null support for the finitely many singular entries and delete all segments with such marks. Compatibility and drift on its complement are preserved, and all load and cost bounds improve. We may therefore write \(\overline Q(du)=Q[u]\Upsilon(du)\), with \(Q[u]\) compatible and drift \(u\) almost everywhere. In particular \(\overline Q\) has mean total mass \(O(m)\).

## 4. An \(L^2\) collar and the limit

Let the *target* side \(M\) tend to infinity. Fix \(0<\delta<1/8\), set \(K=\lfloor\delta M\rfloor,\ m=M-2K\), and put the preceding \(m\)-box in the center. Partition the ports of each inner side into adjacent intervals of lengths between \(K/2-O(1)\) and \(K\), using the same breakpoints on opposite sides. For example take \(\lceil m/K\rceil\) intervals of near-equal lengths. Each block gets a separate outward strip of depth \(K\) and the same width, with unused corners at the four exterior junctions. Attach each port in the block to uniform mass over its parallel outer block, independently of the partner endpoint once the original segment is chosen. The resulting outer matrix \(Q_s\) is piecewise constant on block products, and smoothing is linear, also on the mark measures.

We record the collar energy. In a width \(k\) square use the paths of [Aldous Lemma 10, pp. 413–414](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=17), moving the column shift \(i\to j\) at level \(|i-j|-1\), taking the straight path for \(i=j\). If the input weights are \(\theta_i\) and output is uniform, vertical load in column \(i\) is at most \(\theta_i+\bar\theta\). On a horizontal edge at a fixed level there are at most two target indices per source, so its load is at most \(2\bar\theta\), where \(\bar\theta=k^{-1}\sum_i\theta_i\). Extra height if \(k<K\) uses straight extensions. Hence the sum of squared new loads is at most \(C K\sum_i\theta_i^2\), also for reversed paths and their sum. Apply this bound in every strip to the entry and exit loads of \(\nu\). The new cost is \(O_{a,b}(Km)\) in expectation by (5); the now-paid formerly free inner top and right half-edges contribute only \(O_{a,b}(m)\). Embed the costs consistently by sampling missing iid costs independently, so that the larger box has exactly its specified product law. In particular,
\[
 \mathbb E V_M(Q_s,\mathbf c)\le m^2g+C_{a,b}(Km+m),\qquad
 \mathbb E |Q_s|^2\le C_{a,b}m^2 .
 \tag{6}
\]
The second inequality uses Cauchy–Schwarz on the \(4m\) inner port loads in (5).

Use (4) with these fixed block proportions. Let \(Q_g=\mathbb E[Q_s1_{G_M}]\) and \(Q_b=\mathbb E[Q_s1_{G_M^c}]\). Jensen for \(\bar V_M\), applying it to the matrix equal to zero outside \(G_M\), and (4) imply
\[
 \bar V_M(Q_g)\le m^2g+C_{a,b}(Km+m)+C_{a,b}\varepsilon m^2 .
\]
The missing matrix \(Q_b\) has \(|Q_b|=o(M)\) by (6) and Cauchy–Schwarz, so every port marginal is \(o(1)\) for fixed \(\delta\). Uniform-vertex routing has square-root cost \(o(M)\). Square-root subadditivity now gives the same upper bound for \(\bar V_M(\mathbb E Q_s)\) up to \(o(M^2)\). This step keeps the complete deterministic mean matrix: the rare environments are dropped for the concentration step only, not for the drift.

The smoothed mean is still compatible by matching the port-block partitions on opposite sides. For each mark the change in drift from smoothing, including the change from \(m^{-2}\) to \(M^{-2}\), is at most \(CK/m^2\) per unit pair mass: either endpoint moved by at most \(CK\), and the old pair displacement is \(O(m)\). Hence the integral of the \(\ell^1\) drift error over \(\Upsilon\) is \(O_{a,b}(K/m)\). Correct each of its components for each mark by adding nonnegative multiples of the four normalized straight-across matrices (one unit through each corresponding row or column). These have drifts \(\pm e_i\), and each has a routing with maximum load 1. The integrated correction adds \(O_{a,b}(\delta)\) edge load and has square-root mean cost at most \(C_{a,b}\delta M\). The corrected mean matrix belongs to \(\mathcal Q_M^{\rm iso}\) by the exact restored marked drift \(u\).

It follows that \(\limsup_M M^{-2}c_{M,\infty}\le g\) by first taking \(M\to\infty\), then \(\varepsilon\downarrow0\), then \(\delta\downarrow0\). No interpolation of special side lengths is needed. Together with (1) and the capped upper bound this proves the theorem.

**Priority and scope.** The 2005 author preprint [arXiv:math/0511694, §5.5](https://arxiv.org/abs/math/0511694) already poses the same limit equality; the published p. 436 labels it Conjecture 23. The Wardrop observation itself is in the very same paper, item 8, and is used here through the quantitative layered shell estimate (2). Targeted searches for the uncapped limit, the numbered conjecture, and later Wardrop approaches to this model did not find an earlier proof of the uniformly positive result. No claim is made here for the original zero-cost clauses or heavy tails.