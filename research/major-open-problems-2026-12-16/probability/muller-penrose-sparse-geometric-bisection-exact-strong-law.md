# Sharp bisection asymptotics below the connectivity scale in random geometric graphs

Research manuscript, 19 December 2026. Independent review requested.

[Müller–Penrose, *Optimal Cheeger cuts and bisections of random geometric graphs*, arXiv:1805.08669, Theorem 2.4](https://arxiv.org/pdf/1805.08669#page=8) prove the exact strong law for minimum bisection when \(nr_n^d\gg\log n\). [Penrose, Bath symposium slides, “Open problems,” PDF p. 13](https://bathsymposium.ac.uk/wp-content/uploads/2021/07/MathewPenrose-1.pdf#page=13) asks whether the sharp bisection result extends to \(r_n\gg n^{-1/d}\). We prove this extension on the cube, including continuous positive densities. The earlier order bounds for the unit cube in a broader regime and the older unequal constants for the planar \(\ell^\infty\) graph are credited by Müller–Penrose immediately before Theorem 2.4; they are not the exact Euclidean strong law. A targeted search did not find the following sharp sparse law. The proof does not assume connectivity and makes no Cheeger or arbitrary-domain claim.

## 1. Statement

Let \(Q=(0,1)^d\), \(d\ge2\), and let \(X_1,X_2,\dots\) be independent with probability measure \(\mu(dx)=\rho(x)\,dx\), where \(\rho\) is continuous and strictly positive on \(\overline Q\). In the graph on the first \(n\) points, join each pair at Euclidean distance at most \(r=r_n\). Let \(\operatorname{MBIS}_n\) be the minimum number of crossing **undirected** edges over sets of exactly \(\lfloor n/2\rfloor\) vertices. If \(r_n\to0\) and \(nr_n^d\to\infty\), then almost surely
\[
 \frac{\operatorname{MBIS}_n}{n^2r_n^{d+1}}
    \longrightarrow \frac{\sigma_d}{2}\,
        {\cal B}_\rho,\qquad
 \sigma_d=\int_{|z|\le1}|z_1|\,dz,\qquad
 {\cal B}_\rho=\inf_{\mu(A)=1/2}\operatorname{Per}_{\rho^2}(A;Q).
 \tag{1}
\]
Here \(\operatorname{Per}_{\rho^2}(A;Q)=\int_Q\rho^2\,d|D\mathbf1_A|\), the weighted relative perimeter. In particular this is a limit constant, not just the surface-order bound.

The new uniform lower mechanism is to remove components of a cut that are disproportionately close to underpopulated cells. Components are defined using a neighborhood large enough that any short stencil edge can see at most one component. Deleting components by a parity filling then never creates a new stencil disagreement, while the possible deleted regions occupy vanishing volume, uniformly over all cuts.

We may restrict throughout to indices with \(r_n\le n^{-1/(2d)}\). On the other indices, apply Müller–Penrose to the sequence \(\max(r_n,n^{-1/(2d)})\), which is in their regime. This reduces our estimates below to \(r_n^{-d}\ge\sqrt n\).

## 2. A random deletion and discrete filling lemma

Use the cubic grid \(\Lambda=\{1,\dots,M\}^d\). Fix a finite symmetric difference stencil \({\cal H}\subset\mathbb Z^d\setminus\{0\}\) containing the coordinate nearest-neighbor offsets. Let \(K\) be larger than all the stencil \(\ell^1\) lengths. Between endpoints of any stencil edge choose the canonical shortest nearest-neighbor path by traversing the coordinate differences in order; it stays inside the box. Mark grid sites independently bad, each with probability at most \(p=p_n\to0\). For any binary labeling \(u\) of the grid, a **face** means a nearest-neighbor disagreement edge (equivalently its dual face). Join faces when their endpoint sets meet within lattice \(\ell^\infty\)-distance \(2K\), and take the connected components of the disagreement edge set in this auxiliary graph. In particular all disagreement edges lying on one elementary plaquette, or on one stencil path, belong to the same component. Call a face affected if it is within \(K\) of a bad site (distance to an endpoint), and a face component heavy if more than a fraction \(\eta>0\) of its faces are affected.

Consider any connected nearest-edge set \(C\) of \(s\) edges in the auxiliary graph. If it is heavy, its fixed \(O_K(s)\)-site neighborhood contains at least \(\eta s/C_K\) bad sites, because each bad site affects at most \(C_K\) edges. Independence and a subset union bound imply a probability at most \((C_K p^{\eta/C_K})^s\), after enlarging \(C_K\). The number of connected sets of size \(s\) containing any given edge is at most \(C_K^s\), by encoding the depth-first walk along a spanning tree of the set. Their axis-parallel bounding boxes are of side at most \(C_Ks\), so their volumes are \(O_K(s^d)\). Thus if \(M^d\le Cn\), eventually the probability there exists **any** heavy connected set of size at least \(J=\lceil\log n\rceil\) is \(O(n^{-3})\). The expected relative volume of the union \({\cal U}\) of the bounding boxes of all possible heavy connected sets of size \(<J\) is at most
\[
 C_K\sum_{s\ge1}s^d(C_K p^{\eta/C_K})^s=o(1).
\]
Changing one bad-site indicator can affect membership of a candidate box only if the underlying connected set has an affected face within \(K\) of that site. Every point of every such box lies within \(C_KJ\) of the site. Hence the relative union volume has bounded differences \(O_K(J^d/M^d)\) in the \(M^d\) independent variables. If \(M^d\ge c\sqrt n\), concentration gives deviations of any fixed positive size with summable probabilities \(\exp[-c_K M^d/J^{2d}]\) (constants can depend on the deviation). In particular \(|{\cal U}|/M^d\to0\) almost surely; the fraction of bad sites tends to zero as well. These events work simultaneously for **every** labeling; independence between different \(n\) is unnecessary.

On the good event all heavy actual components are small; each lies in its bounding box of side \(C_KJ=o(M)\). For a component \(C\), its indicator edge cochain is even on every elementary plaquette: the full disagreement cochain is even, and if a plaquette touches \(C\), all other disagreement edges on that plaquette lie in \(C\). Hence there is a binary potential \(v_C\) with exactly \(C\) as its nearest-neighbor disagreement set. Indeed on a rectangular grid every circuit is generated modulo two by elementary plaquettes, so integrate the cochain along any path from a fixed vertex. The complement of its bounding box inside the full grid is connected for \(d\ge2\), since the box has proper projection on each coordinate axis: the outside slabs in one coordinate can be joined through a slab in another coordinate. Choose \(v_C=0\) there. Now XOR the given labeling with the potentials \(v_C\) of all its heavy components, obtaining \(\tilde u\). Only sites in \({\cal U}\) can change, and the nearest-neighbor disagreement edges left are exactly the retained components.

A stencil disagreement in \(\tilde u\) already existed in \(u\): the fixed short path joining its endpoints sees disagreement edges from at most one original component, so deletion either leaves its edge parity unchanged or removes it. If that surviving stencil disagreement is not a good–good edge, at least one of its endpoints is bad, hence its path contains a retained affected nearest-neighbor disagreement edge. Charge this loss to one such edge; any nearest-neighbor edge can receive at most \(C_K\) stencil-path charges, since all its charging starts are within \(K\). In particular for positive weights \(w_{ij}=\rho_i\rho_j\), where \(\rho_i\) range in a fixed positive bounded interval, writing \(E_{\cal H}(u)\) for the weighted unordered total stencil disagreement, and \(E_{\cal H}^{gg}(u)\) for the good–good contribution, one has
\[
             E_{\cal H}^{gg}(u)\ \ge\ (1-C_K'\eta) E_{\cal H}(\tilde u).
 \tag{2}
\]
In fact the total number of retained affected nearest-neighbor edges is at most \(\eta\) times the total number retained, and the latter is bounded by the full weighted stencil energy of \(\tilde u\) divided by the lower weight bound. This proves (2) also for interfaces running along or terminating at the cube boundary.

## 3. Sharp lower bound for bisection

Fix a small \(\delta>0\) and put \(M=\lceil1/(\delta r)\rceil,\ l=1/M\). Let \(Q_i\) be the subcubes of side \(l\), \(\mu_i=\mu(Q_i)\), \(\rho_i=\mu_i/l^d\). Use a Poisson sample of mean \((1-n^{-1/4})n\) as a subset of the original iid sequence on an enlarged probability space: take its independent Poisson number of initial sequence points. Chernoff bounds make its size at most \(n\) eventually almost surely, and each individual Poissonized cloud has independent Poisson cell counts. For a fixed \(\alpha>0\), declare a cell good if its count is at least \(m_i=\lfloor(1-\alpha)n\mu_i\rfloor\), and retain exactly \(m_i\) of its points. Because \(\min\mu_i\asymp l^d\) and \(nl^d\to\infty\), the independent bad indicators have uniformly vanishing probabilities by a Poisson lower-tail bound. The grid-size hypotheses of §2 hold on our sparse indices since \(M^d\ge c_\delta\sqrt n\) and \(M^d=o(n)\). Off the summable events, the total retained fraction is at least \(1-\alpha-o(1)\), since the bad cells have negligible total \(\mu\)-mass and the sum of rounding errors is \(O(M^d)=o(n)\).

Choose the fixed stencil \({\cal H}\) to contain all nonzero integer offsets with \(|h|\le \delta^{-1}-2\sqrt d\); take \(\delta\) small so this contains the nearest neighbors. Any two points in corresponding neighboring cells are joined (their distance is at most \(l(|h|+\sqrt d)\le r\)); each single cell is also a clique for large \(n\). Let \(W_n\) be a bisection achieving the minimum, of graph cut cost \(C_n\). When proving a finite liminf it suffices to work on a subsequence with \(C_n=O(n^2r^{d+1})\); otherwise the lower bound is automatic. In each good cell let \(a_i\) be the fraction of its retained points in \(W_n\), and take \(a_i=0\) in bad cells. Edges **within** the retained cell cliques alone imply
\[
     \sum_i\mu_i a_i(1-a_i)\le C_\delta r .
 \tag{3}
\]
Indeed \(C_n\ge \sum_{\rm good}m_i^2 a_i(1-a_i)\), and \(m_i^2\ge c_\alpha n^2 l^d\mu_i\) uniformly eventually. Also \(|\sum_i\mu_i a_i-1/2|\le C\alpha+o(1)\), since the retained total is at least \(n(1-\alpha-o(1))\) and \(m_i/n\) differs from \(\mu_i\) by at most \(\alpha\mu_i+1/n\) on good cells.

Between two good stencil cells the number of crossing edges is at least \(m_i m_j|a_i-a_j|\). Fix \(0<\vartheta<1/2\). Coarea on the weighted cell graph picks a threshold \(t\in[\vartheta,1-\vartheta]\) such that the good–good weighted energy for \(u_i=\mathbf1_{\{a_i>t\}}\) is bounded by
\[
 E_{\cal H}^{gg}(u)
    \le \frac{C_n}{(1-2\vartheta)(1-\alpha-o(1))^2 n^2l^{2d}} .
\]
By (3), thresholding on this interval changes the mass by \(O_\vartheta(r)\). Apply the uniform filling lemma to \(u\), using \(\eta\) small enough for \(1-C_K'\eta>0\). Then
\[
 l^{d-1} E_{\cal H}(\tilde u)
 \le
 \frac{C_n}{n^2r^{d+1}}\left(\frac r l\right)^{d+1}
 \frac1{(1-2\vartheta)(1-\alpha-o(1))^2(1-C_K'\eta)} .
 \tag{4}
\]
The changed mass is \(o(1)\) since \(|{\cal U}|/M^d\to0\). The piecewise-constant binary versions of \(\tilde u\) have uniformly bounded ordinary relative BV norm at fixed \(\delta,\alpha,\eta,\vartheta\), by the nearest-neighbor terms in (4). BV compactness gives an indicator limit \(1_A\) along a further subsequence, with \(|\mu(A)-1/2|\le C\alpha\).

For each fixed stencil offset \(h\) the directional lower bound is
\[
 \liminf_n l^{d-1}
      \sum_{i:i+h\in\Lambda}\rho_i\rho_{i+h}|\tilde u_i-\tilde u_{i+h}|
 \ge \int_Q \rho^2\,d|h\cdot D\mathbf1_A|.
\]
For example test the difference quotient against compactly supported smooth functions with modulus at most \(\rho^2\), apply discrete summation by parts and the strong \(L^1\) convergence. Uniform continuity and \(\inf\rho>0\) permit the edge weights in this comparison. Taking the supremum of tests gives the displayed measure, and only finitely many offsets are involved; the unordered sum is half their ordered sum. As \(\delta\downarrow0\), the Riemann sum \(\delta^{d+1}\sum_{h\in{\cal H}}|h\cdot v|\) tends to \(\sigma_d\) uniformly for unit normals \(v\). This follows by the Riemann sum on the ball with a vanishing boundary strip and equicontinuity in \(v\). Thus (4) implies a lower bound for the liminf by
\[
   \frac12(1-2\vartheta)(1-\alpha)^2(1-C_K'\eta)\,
   \left(\inf_{|v|=1}\delta^{d+1}\sum_{h\in{\cal H}}|h\cdot v|\right)
   \inf_{|\mu(A)-1/2|\le C\alpha}\operatorname{Per}_{\rho^2}(A;Q).
\]
Everything holds simultaneously on a countable choice of parameters. Send \(\eta\downarrow0\) at fixed stencil, then \(\vartheta,\alpha,\delta\downarrow0\). The relaxed perimeter infima tend to the constrained infimum by BV compactness, since \(\rho\) is bounded below. This proves the sharp lower bound.

## 4. Sharp upper bound with an exact number of vertices

Use a regular continuum bisection \(A\) with \(\mu(A)=1/2\) and relative weighted perimeter as close to \({\cal B}_\rho\) as desired, with an interior ball on either side. Such recovery sets can be taken with boundary contained in finitely many compact smooth hypersurfaces in a neighborhood of \(\overline Q\). Here are details concerning exact volume. Starting from a near-minimizing BV set, choose interior density points of its two phases and fill and clear radius-\(h\) balls there. The mass changes by \(o(h^d)\), the perimeter by \(O(h^{d-1})\). Evenly reflect across the faces of the cube before smoothing; the reflected traces match, hence there is no variation charge on the faces. Mollification and coarea then give a smooth regular-level approximant in the surrounding reflected domain with desired relative weighted perimeter, mass error still \(o(h^d)\) by sufficient approximation, and radius-\(h/2\) balls in both phases. Correct the mass exactly by adding or subtracting a smaller interior ball in the appropriate phase: its radius exists by positive continuous density and its perimeter cost is \(O(h^{d-1})\). Keep a reserve subball in each phase. Now let \(h\) be as small as needed. This is the usual smooth BV recovery argument with the correction written explicitly.

Inside these two reserves choose fixed centers and let \(A_t\), for \(-t_0\le t\le t_0\), be obtained from \(A\) by adding a ball of radius \(t^{1/d}\) for \(t\ge0\), and removing a ball of radius \((-t)^{1/d}\) for \(t<0\). This is a nested family; \(\mu(A_t)\) is strictly increasing and the mass difference from \(A\) is bounded above and below by positive constants times \(|t|\). The perimeter satisfies
\[
 \operatorname{Per}_{\rho^2}(A_t;Q)\le
     \operatorname{Per}_{\rho^2}(A;Q)+C|t|^{(d-1)/d}.
 \tag{5}
\]
For the iid sample, the mass on either side of the parameter zero straddles \(\lfloor n/2\rfloor\) eventually at all rational brackets by the law of large numbers. The crossing parameters of sample points in the two reserves are distinct almost surely (radial level sets have zero \(\mu\)-mass). Thus there exists \(t_n\to0\) with exactly \(\lfloor n/2\rfloor\) sample points in \(A_{t_n}\).

It suffices to control the cut uniformly over this family. For upper comparisons take a Poisson cloud of mean \(\lambda_n=(1+n^{-1/4})n\) containing the iid sample by the independent-number coupling as before. Its size is at least \(n\) eventually almost surely. For any deterministic \(t\), slicing the relative BV indicator in the convex cube along line segments gives
\[
 \mathbb E\,\operatorname{Cut}_{\rm Pois}(A_t)
  \le (1+o(1))\,\frac{\sigma_d}{2}\lambda_n^2 r^{d+1}
                  \operatorname{Per}_{\rho^2}(A_t;Q).
 \tag{6}
\]
Indeed Campbell writes the expectation as \(\tfrac12\lambda_n^2\int_{|z|\le r}\int_{Q\cap(Q-z)}
\rho(x)\rho(x+z)|1_{A_t}(x+z)-1_{A_t}(x)|\,dx\,dz\). Bound the difference by the variation on its line segment and integrate over starting points, using convexity to stay in \(Q\); the one-dimensional interval integral contributes \(|z|\) times directional variation. Uniform continuity and the positive lower bound of \(\rho\) let one replace the endpoint density product by the square of the density at any point of the segment, with uniform relative \(o(1)\). Integrating directions gives (6), uniformly in \(t\).

For concentration partition into cubes of side comparable to \(r\). Off an event of summable probability every cube has at most \(J_n=C(nr^d+\log n)\) points, by Poisson Chernoff and a union bound (choose \(C\) large). For the estimate first truncate each cube to that number in a deterministic internal order; the resulting independent input blocks have bounded size and the expectation of the cut only decreases. For any \(A_t\), only \(O(r^{1-d})\) cubes can be incident to crossing edges, since they must lie within \(O(r)\) of the interface. This bound is uniform: the fixed regular hypersurfaces have tube volume \(O(r)\), as do the spheres of uniformly bounded radius in the reserve balls, including radii below \(r\). Altering one block changes the cut by \(O(J_n^2)\), since only a bounded number of neighboring cubes can be joined. For any fixed error size \(\xi>0\), McDiarmid gives an upper-tail bound at deviation \(\xi n^2r^{d+1}\) of
\[
       \exp\left[-c_\xi r^{1-d}
                     \left(\frac{nr^d}{nr^d+\log n}\right)^4\right],
\]
which is superpolynomial on our sparse indices \(r\le n^{-1/(2d)}\) with \(nr^d\to\infty\). Take a deterministic parameter mesh of spacing \(s_n=r/(\log n)^3\), of polynomial cardinality. A union bound and Borel–Cantelli give (6) as an almost-sure upper estimate on all mesh cuts, with additive \(o(n^2r^{d+1})\). Between successive mesh values the changed region has volume \(O(s_n)\), even for the first ball around \(t=0\). Every such region has at most \(O(ns_n)\) Poisson points almost surely eventually, by Poisson tails and the same polynomial union bound (\(ns_n\) grows at least as a positive power up to logarithms). The maximum degree controlled by the occupancy event is \(O(J_n)\). Thus the extra cut cost from changing these labels is \(O(ns_nJ_n)=o(n^2r^{d+1})\). This extends the estimate to the exact-balance random \(t_n\), with perimeter bounded by (5) at its nearby mesh value. The original \(n\)-point cut is at most the Poisson one for this fixed geometric labeling on each realization. Let \(A\) approach the continuum infimum. This proves the upper bound in (1), and hence the strong law.
