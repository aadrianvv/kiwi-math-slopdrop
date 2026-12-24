# Aldous's uncapped lattice-flow conjecture for every bounded cost law

**Theorem.** For every nonnegative iid edge-cost law \(\kappa\) of bounded support in Aldous's two-dimensional torus model, all limits in [Aldous, *Optimal flow through the disordered lattice*, Ann. Probab. 35 (2007), Conjecture 23, p. 436](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=40) exist and agree:
\[
 \lim_{N\to\infty}N^{-2}\mathbb E_\kappa\operatorname{cost}_{(N)}(\mathbf c,\infty)
 =
 \lim_{B\to\infty}\gamma(\kappa,B)
 =
 \lim_{M\to\infty}M^{-2}c_{M,\infty}(\kappa).
 \tag{1}
\]
The fixed-capacity theorem and the local mark and transport framework are Aldous's. The cases with a uniform positive lower bound and with zero atom at least \(1/2\) were treated separately in the [positive-bounded](./aldous-disordered-lattice-flow-uncapped-uniformly-positive-costs.md) and [zero-phase](./aldous-disordered-lattice-flow-zero-cost-phase.md) companions. The new block concentration below extends the full equality to subcritical zero atoms and arbitrarily small positive costs, including the possible right-discontinuity parameters not covered by the [integrated-reset proof](./aldous-disordered-lattice-flow-box-limit-all-bounded-laws.md). No unbounded-law limit or exponential load-tail claim is made.

Use Aldous's local extended \(m\times m\) square, dangling ports, product costs on internal and bottom/left half-edges, and zero costs on the other half-edges. Write \(V_m(Q,c)\) for its uncapped optimum with exact port-pair matrix \(Q\); path mass in the global model is \(N^{-3}\) per ordered vertex pair. All routes can be taken simple. Fix \(b>0\) bounding the costs, and assume \(\kappa(\{0\})<1/2\); the complementary case follows from the zero-phase theorem. Choose a fixed \(a>0\) with \(\kappa([0,a))<1/2\); an edge of cost \(<a\) is cheap.

## 1. Subcritical edge blocks and their positive-cost separating cuts

For every fixed \(D<\infty\), we prove
\[
 \sup_{\substack{|Q|\le m\\
        \text{all entry-plus-exit margins}\le D}}
     \operatorname{Var}_\kappa V_m(Q,C)=o(m^4).
 \tag{2}
\]
Uniform internal-vertex routing ([Aldous Lemma 9](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=17)) gives \(V_m\le C_{b,D}m^2\), max load at most \(4D\), and paths of length \(O(m)\).

Partition the iid-cost coordinates by the \(r\times r\) mesh on their internal anchors, where \(r=\lceil A\log m\rceil\) and \(A\) is a sufficiently large fixed constant. An internal edge can use its lower coordinate endpoint as anchor and a paid half-edge its incident internal vertex. For each block \(H\), choose the lower left lattice point \(z_H\) of its anchor rectangle, including for a last partial block. All its internal endpoints lie in the clipped sup ball \(B_0=B(z_H,r+1)\). Write \(E_H\) for the old optimum's weighted energy on the clipped internal rectangle \(B(z_H,6r)\cap[1,m]^2\), including the half-edges anchored there. These rectangles and their edges have bounded overlap over \(H\).

Apply [Kesten's exponential path bound](https://doi.org/10.2307/1426744), Theorem 1, to the edge distances \(0\) on cheap edges and \(1\) on other edges. Its threshold for the zero atom equals the square-bond threshold \(1/2\) by [percolation sharpness](https://doi.org/10.1007/BF01212322). The law of the square's internal edges is the restriction of the infinite iid law. Thus on one event \(\mathcal G_m\) of probability at least \(1-Cm^2e^{-cr}\), from every internal vertex every simple internal path of length \(\ge r\) has at least \(c_0r\) noncheap edges, with \(c,c_0>0\) fixed. This event depends on the old environment only.

On \(\mathcal G_m\), the internal \(0/1\)-distance from \(B_0\) to any internal vertex outside \(B(z_H,3r)\) is at least \(c_0r\): even after cycle deletion the distance traveled in lattice steps is at least \(r\). For \(0\le j<\lfloor c_0r\rfloor\), the edge boundary of the set of vertices at \(0/1\)-distance at most \(j\) consists of noncheap edges, and these cuts are pairwise edge disjoint because distance changes by at most one across any edge. All these cuts are within \(B(z_H,3r+1)\). Put \(F_H\) for the total mass of old paths that use any block edge and have **both** port anchors outside \(B(z_H,4r)\). Every such path hits \(B_0\) and crosses every cut, between its internal anchor and \(B_0\). Thus the sum of unoriented loads across each cut is at least \(F_H\). If \(F_H>0\) the cuts are nonempty. The sum of their cardinalities is \(O(r^2)\); two applications of Cauchy–Schwarz yield
\[
 E_H\ge aF_H^2\sum_j |\operatorname{Cut}_j|^{-1}
       \ge c_1F_H^2 .
 \tag{3}
\]
When \(F_H=0\) the conclusion is immediate.

## 2. A local repair after arbitrary replacement of a whole block

Fix an old cost array in \(\mathcal G_m\), any admissible \(Q\), a simple-path optimum for it, and any replacement of costs in one block \(H\), still in \([0,b]\). Only paths that use a block edge need be changed. All clipped concentric sup-norm rings used below are connected chains or circuits: since \(6r<m/4\) for large \(m\), no two opposite sides of a ring can both be clipped by the \(m\)-square, and the surviving side pieces still meet. Each ring of radius \(j\) has \(O(j)\) edges. A path from an anchor outside a ring to an internal vertex inside it visits a vertex of the ring.

**Far paths.** Split each path counted by \(F_H\) equally over the \(r\) radii \(3r,\ldots,4r-1\). For its portion at radius \(j\), replace the portion between a ring visit before its first block edge and a ring visit after its last block edge by a path on the ring. In particular no block edge remains inherited, even for paths entering the block several times. Ring edges receive added load at most \(F_H/r\); summing their squared loads over the disjoint rings gives added cost \(O_b(F_H^2)\).

**Near paths.** All other affected paths have at least one port anchor within \(4r\) of \(z_H\), and so total near-path mass \(L_H\) is at most \(CD r\). Never change an ordered pair of original ports. If both port anchors are within \(6r\), remove the whole path and route that same pair locally. Otherwise orient its description from its near port to its far port, reversing the splicing at the end if this is its opposite orientation. Split its mass equally over radii \(5r,\ldots,6r-1\), and for each radius choose the last visit \(v_j\) to that ring after its last block edge. The far port anchor is outside the ring, so the visit exists. Retain the suffix from \(v_j\) to the far port, and only rebuild the local segment from the near port to \(v_j\). The retained suffix uses no block edge. These steps specify every new local endpoint pair and its mass.

Here is a route for all these new local segments with edge loads \(O(D)\) in the clipped rectangle \(B(z_H,6r)\cap[1,m]^2\); both dimensions of the rectangle are \(\asymp r\) even at a corner. An original port is assigned its perpendicular coordinate lane through its anchor. A ring endpoint on a top or bottom side is assigned its **horizontal** lane, and on a left or right side its **vertical** lane (break corner ties arbitrarily). Each horizontal lane of top/bottom endpoints has only one possible radius, and likewise each vertical lane of left/right endpoints. Thus the total endpoint mass assigned to such a lane is at most \(L_H/r=O(D)\). The original port endpoints contribute at most \(2D\) to any one lane, from at most two actual ports with that perpendicular lane. Now route each local pair through a uniformly chosen internal vertex of the clipped rectangle. From either terminal to that vertex, travel first on the assigned lane, then on the orthogonal lane determined by the uniform vertex; traverse a real dangling half-edge first when it is a port. Use the reverse route from the intermediate vertex to the other terminal. The fixed-lane load is bounded by the terminal lane mass. For a lane in the second leg the uniform coordinate contributes at most \(O(1/r)\) times total mass \(2L_H\). Hence added loads are \(O(D)\), including on paid half-edges and even if many paths select the same ring vertex for a given radius. There are \(O(r^2)\) local edges, so the added cost is \(O_b(D^2r^2)\). It is zero for this part if there are no nearby port anchors.

Deactivate old portions as described, superimpose the added far and near portions (and erase any cycles). The inherited loads are bounded by old loads and vanish on all block edges, so their cost is no larger in the new environment. The additions are supported in the buffer, and (3), the preceding costs, and Cauchy–Schwarz for the cross term against the inherited buffer loads prove
\[
 (V_m(Q,C')-V_m(Q,C))_+
 \le C_{a,b,D}\big(E_H+r^2
       \mathbf1_{\{\text{some port anchor within }4r\text{ of }z_H\}}\big).
 \tag{4}
\]
Every statement is deterministic on the same event \(\mathcal G_m\) and holds uniformly in \(Q\), the choice of its optimum, and all replacements. Summing (4) over blocks, bounded buffer overlap and the \(O(m/r)\) blocks near the outer boundary give a bound \(C_{a,b,D}m^2\) for the sum of the positive changes. Replacement costs may be different in every comparison; no independence of these comparisons is used.

## 3. Vanishing maximum block influence and concentration

We also have a deterministic bound \(o(m^2)\) for the maximum absolute change under a block replacement, **without** \(\mathcal G_m\). Take \(R=\lfloor\sqrt m\rfloor\) and split all affected paths with anchors outside \(B(z_H,R)\) over the rings \(j=3r,\ldots,R\) with weights proportional to \(1/j\), always replacing between visits before the first and after the last block edge. Total mass is at most \(m\), so the added cost is
\[
 O_b\!\left(m^2/\sum_{j=3r}^R j^{-1}\right)=o(m^2)
\]
by the disjoint rings and their lengths \(O(j)\). Among remaining affected paths at least one port anchor is within \(R\); their mass is \(O(DR)\) and their old ports still have margins bounded by \(D\). Route just that submatrix anew through uniform vertices of the full square. Its cost is \(O_b(D^2mR)=o(m^2)\) by the product of max load \(4D\) and total traversals \(O(mDR)\). The inherited portions use no block edge. The weighted square-root triangle inequality and \(V_m\le C_{b,D}m^2\) give the \(o(m^2)\) bound on the positive change, uniformly in \(Q\) and both arrays. Exchange them to get the absolute bound.

For independent block replacements Efron–Stein and exchangeability give \(\operatorname{Var} V_m\le\sum_H\mathbb E(\Delta_H^+)^2\), where \(\Delta_H\) is the comparison with the old array. On \(\mathcal G_m\) the sum is at most the just-proved \(o(m^2)\) maximum times the \(O(m^2)\) sum from (4). On its complement, the bound \(C_{b,D}m^2\) per cost and \(O(m^2)\) blocks suffice: choose \(A\) so large that \(m^2\Pr(\mathcal G_m^c)\to0\). This proves (2). The finite block-product net of the positive companion §2 now gives, **in the original fixed law** \(\kappa\), for each fixed partition proportion and \(\varepsilon>0\), events of probability \(1-o(1)\) on which every smoothed \(Q\) satisfies \(V_m(Q,C)\ge\mathbb E V_m(Q,C)-\varepsilon |Q|^2\). The net has uniformly bounded size after normalizing mass to \(m\); rounding down a block-product mass by \(O(\eta m)\) changes the cost and its mean by at most \(O(\eta m^2)\) by uniform-vertex routing and the square-root triangle inequality. Homogeneity removes the normalization.

## 4. Fixed-law global-to-local comparison

Apply the local marking and port trimming arguments of [the all-bounded box companion, §§3–4](./aldous-disordered-lattice-flow-box-limit-all-bounded-laws.md) with **source and target both \(\kappa\)**, replacing the reset selection there by the fixed-law concentration just proved. For clarity, the inputs and limits are as follows.

* In a uniformly translated uncapped global optimum, the \(L^2\) bound on each translated noncheap load follows from the deterministic \(O(N^2)\) total energy. A cheap-edge load is bounded by the total incoming noncheap boundary loads of its cheap cluster plus its origin mass \(|S|/N\). The cluster radius has exponential tails uniformly on the recentered tori. Minkowski over the possible boundary edges, with Hölder exponent \(1/q-1/2>0\) on the cluster incidence, gives uniform \(L^q\) bounds for all loads for any \(3/2<q<2\). The local weak observation with all marks, terminal mass \(2m^2/N\), and compatible mean conditional drift therefore passes exactly as in that proof; its expected energy is at most \(m^2g\), where \(g\) is the global normalized mean liminf.
* Trim segment endpoint weights by \(\min(1,T/f_i)\min(1,T/f_j)\), where \(f_i,f_j\) are the original port loads. The retained port second moment is \(O(T^{2-q})\) and lost expected mass \(O(mT^{1-q})\). Attach the \(L^2\) collar of thickness \(K=\lfloor\delta M\rfloor\), \(m=M-2K\), using matched opposite blocks of length \(\asymp K\). It adds expected normalized energy \(O(\delta T^{2-q})+o(1)\). Jensen on the good concentration event gives the deterministic good-event mean; the rare bad-event mean is restored at \(o(1)\) normalized square-root cost for fixed \(\delta,T\). Indeed retained mass is deterministically \(O(mT)\). The concentration error is \(O(\varepsilon T^{2-q})\) using the retained ports' second moments.
* Restore the lost trimmed mass **in its full deterministic smoothed mean** before enforcing isotropy; the added port margins are \(O(T^{1-q}/\delta)\) after block averaging. The full mean retains compatibility. The four signed straight matrices, with nonnegative mark-dependent coefficients, repair the \(O(\delta)\) integrated drift error at \(O(\delta)\) normalized square-root cost. Thus after \(M\to\infty\) and \(\varepsilon\downarrow0\) with \(\delta,T\) fixed,
\[
 \limsup_M M^{-1}\sqrt{c_{M,\infty}(\kappa)}
 \le \sqrt{g+O(\delta T^{2-q})}
          +O(T^{1-q}/\delta+\delta).
\]
Choose \(\delta=T^{-1/2}\) and let \(T\to\infty\).

This gives \(\limsup M^{-2}c_{M,\infty}\le g\). The fixed-box local-to-global inequality \(\gamma_\infty\le M^{-2}c_{M,\infty}\) for each \(M\) follows from Aldous Proposition 17, since every fixed simple-path routing of \(Q\) is feasible at any capacity \(B>|Q|\). Finally the capped theorem gives global normalized mean limsup \(\le\gamma_\infty\). All inequalities are therefore equalities, proving (1).

**Priority.** The 2005 author preprint [arXiv:math/0511694, §5.5](https://arxiv.org/abs/math/0511694) already asks the same equality. The original paper's fixed-capacity theorem, local marked identities and port routing are all used above. The new ingredients here are the positive-cost distance cut charging for whole iid blocks, the ring-lane routing of the near-terminal repairs, and the diminishing harmonic-ring maximum block influence. Targeted searches under the original title and uncapped Conjecture 23 did not find an earlier solution. The separate §5.4 unbounded-law question and the speculative estimate (59) are not answered here.
