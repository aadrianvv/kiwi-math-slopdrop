# Extremal diameters and straight clusters in barely subcritical planar percolation

Proposed proof, not externally refereed.

Consider independent site percolation on the triangular lattice in the Euclidean square of side \(N\) with free boundary (the actual connected components of the induced configuration). For \(p<p_c=1/2\) let
\[
  \tau_p=\lim_{k\to\infty}-k^{-1}\log\mathbb P_p(0\leftrightarrow k),\qquad
  W=N\tau_p,\qquad d_*= \tau_p^{-1}\log W .
\]
The horizontal direction is a lattice direction. Let \(D_N\) be the largest Euclidean diameter of the box clusters, and take \(D_N=0\) if none are open.

**Theorem.** Along every \(p=p_N\uparrow p_c\) with \(W\to\infty\),
\[
 D_N/d_*\ \longrightarrow\ 2\quad\text{in probability}.
\]
More precisely, for each fixed \(u>2\) and \(0<v<2\), respectively,
\[
 \frac{\log\mathbb P(D_N>u d_*)}{\log W}\longrightarrow 2-u,\qquad
 \frac{\log[-\log\mathbb P(D_N\le v d_*)]}{\log W}\longrightarrow 2-v.             \tag{1}
\]
Every maximum-diameter cluster is asymptotically a straight segment: for every \(\eta>0\), there is \(\delta>0\) such that, with probability tending to one, simultaneously for every cluster \(C\) with \(\operatorname{diam}C\ge(2-\delta)d_*\), and for every pair of its diameter endpoints \(x,y\),
\[
             d_{\rm Haus}(C,[x,y])\le\eta\,\operatorname{diam}C .                \tag{2}
\]
The same conclusion holds conditionally on \(D_N>u d_*\) for fixed \(u>2\), for all clusters of diameter at least \(u d_*\). The Hausdorff comparison is for the vertex set itself, not only its convex hull. There is no angular distribution assertion or Brownian-scale shape assertion.

**Primary positioning.** [Duminil-Copin (2013), Proposition 2.2 and equations (2.2)–(2.3)](https://www.ihes.fr/~duminil/publi/2013Wulff.pdf#page=5) gives isotropization of the ordinary inverse correlation length by a macroscopic disk-connection comparison. We use exactly that comparison, crediting its finite-scale skeleton, but keep the endpoint prefactors uniformly on the correlation-length scale. [Kobayashi (2026), Theorems 2.1–2.2](https://doi.org/10.1007/s10955-026-03622-1) gives the fixed-\(p\) maximal diameter and right large deviations for bond percolation and the supremum distance. His fixed-\(p\) statements do not compare a box size with its varying correlation length, or determine the Euclidean shape of a nearly maximizing cluster. [D’Alimonte–Manolescu (2026)](https://arxiv.org/abs/2510.13648) proves near-critical Ornstein–Zernike asymptotics and shape fluctuations at a prescribed connection in planar bond random-cluster models, not the joint free-box extreme theorem above. This is a geometric extreme, distinct from the largest mass, and uses no asymptotic of the mass distribution. It does not answer Benjamini's supercritical chemical-ball question stated by Duminil-Copin.

## 1. Uniform upper links at the correlation-length scale

Fix \(\varepsilon>0\) small. Use Proposition 2.2 with a fixed near-critical parameter \(\lambda\) and the associated scale \(\ell=\ell_p=L_p^\lambda\) in lattice units, a fixed large integer \(K\), and \(q=f(\lambda,K)\in(0,1)\). The proposition and its proof allow \(K\) an arbitrarily large integer, shrinking the neighborhood of \(p_c\) as needed. Its properties are: for every unit vector \(e\),
\(\mathbb P_p(B_\ell(0)\leftrightarrow B_\ell(K\ell e))\) lies between \(q^{1+\varepsilon}\) and \(q^{1-\varepsilon}\); an open surrounding circuit in the annulus \([\ell,2\ell]\) has probability at least \(q^\varepsilon\); and \(4Kq^\varepsilon\le1\). Here balls are Euclidean. Equations (2.2)–(2.3), applied in the horizontal direction, give
\[
        (1-2\varepsilon)\frac{|\log q|}{K\ell}
               \le\tau_p\le(1+2\varepsilon)\frac{|\log q|}{K\ell}.                 \tag{3}
\]
In particular \(\ell\asymp_\varepsilon \tau_p^{-1}\) and \(\ell\to\infty\).

We spell out the uniform finite-distance skeleton, including a site-percolation endpoint convention. From any lattice center \(z\), put \(4K\) evenly spaced directions on the circle of radius \(K\ell\). The actual new center is the nearest lattice point to the selected ideal center \(z+K\ell e\), while the link test itself uses that ideal target disk of radius \(\ell\). Take a simple path that starts in \(B_{\ell/2}(z)\) and reaches distance \(D\) from \(z\). Stop the current piece immediately **before** its first vertex outside \(B_{K\ell}(z)\), and let that outside vertex be the start of the next piece. Choose the ideal new center by the direction of that outside vertex. Its distance from the ideal center, as well as that of its preceding vertex, is at most \((\pi/4)\ell+O(1)\), strictly less than \(\ell-O(1)\) for large \(\ell\); both therefore meet the target disk, even after rounding the next center. The outside vertex starts well inside the rounded new source disk. Iterate using the same fixed list of directions about each lattice center; a link test translated by its lattice source has the probability stated above. The consecutive path pieces have disjoint vertex witnesses because the shared cut is **between** adjacent vertices. Until the path reaches distance \(D\) it cannot have made fewer than \(D/(K\ell+O(1))-O(1)\) complete links, by the triangle inequality. Union over the initial link skeleton and apply BK to its consecutive tests. The result is bounded by \((4Kq^{1-\varepsilon})^k\le q^{(1-2\varepsilon)k}\), where \(k\) is the corresponding rounded lower bound on the number of links. By (3), for any fixed sufficiently small \(\gamma>0\), taking \(\varepsilon\) small enough and \(p\) sufficiently close to \(p_c\) proves
\[
 \mathbb P_p\big(B_{\ell/2}(z)\leftrightarrow
                              \mathbb R^2\setminus B_D(z)\big)
        \le C_\gamma e^{-(1-\gamma)\tau_p D}\qquad(D\ge0).                      \tag{4}
\]
Constants absorb a bounded number of links and \(\tau_p\ell=O_\gamma(1)\). Starting in \(B_\ell(z)\) instead also works by a bounded cover by disks of radius \(\ell/2\) about lattice centers, shifting \(D\) by \(O(\ell)\). Likewise the chance of a connection between disks of radius \(\ell/2\) about lattice centers \(z,z'\) is at most \(C_\gamma e^{-(1-\gamma)\tau_p|z-z'|}\). No count of individual lattice points has entered these bounds.

## 2. Confined lower links and the two tails

For a fixed horizontal link from \(z\) to \(z+K\ell\), restrict its path to \(B_{A K\ell}(z)\) for a large fixed \(A\). Connections lost because they use sites outside this ball are covered by the enlarged-source form of (4). Since \(q\) and \(\tau_p K\ell\) are bounded away from zero at this fixed \(\varepsilon,K\), choose \(A\) so that the loss is at most \(\tfrac12 q^{1+\varepsilon}\), for all \(p\) sufficiently close to \(p_c\). The confined link probability is at least \(q^{1+2\varepsilon}\) by \(q^\varepsilon\le1/2\).

Now use \(m\) confined consecutive horizontal links and at each of the \(m-1\) common disks demand a surrounding open circuit between radii \(\ell\) and \(2\ell\). Both incident link paths must intersect each common circuit, since their other targets lie outside it and their near targets lie inside it. The events are all increasing on a shared product configuration, so FKG gives a probability at least \(q^{(1+3\varepsilon)m}\). This is an unconditional FKG bound on the intersection, not an independence assertion for overlapping links. The result is a single connected open set of diameter at least \(mK\ell-2\ell\), entirely in a strip of width \(O_\varepsilon(\ell)\) and length \(mK\ell+O_\varepsilon(\ell)\). Choose \(m\) to give diameter strictly above a specified \(D\) at additive cost \(O_\varepsilon(\ell)\). Using (3), for any fixed tolerance \(\gamma>0\) this gives an event of probability at least
\[
              c_\gamma e^{-(1+\gamma)\tau_p D}                                 \tag{5}
\]
supported in a square of side \(D+O_\gamma(\ell)\), for every sufficiently large \(D/\ell\). Translate by lattice vectors to embed such disjoint squares inside the free box; rounding enlarges the necessary side length only by a bounded absolute constant. Independently inside each square the event guarantees a connected set of diameter greater than \(D\); its full free-box component can only be larger.

Conversely, cover the free box by \(O_\gamma(W^2)\) coarse cells of diameter at most \(\ell/2\) with lattice centers. If \(D_N>D\), one cell contains one endpoint and a connection reaches distance at least \(D-\ell/2\) from its center. By (4) and a union bound the tail is at most \(C_\gamma W^2e^{-(1-\gamma)\tau_p D}\). The absence of all these enlarged-source (whole-plane) long-arm events guarantees \(D_N\le D\). Each absence is decreasing, so FKG also gives, for \(D=t d_*\) with fixed \(t>0\), a lower probability of no exceedance at least \(\exp(-C_\gamma W^{2-(1-\gamma)t})\) for large \(W\); use \(\log(1-x)\ge-2x\) when the individual long-arm upper bound is small.

The number of disjoint trial squares for \(D=t d_*\) is \(\gtrsim_\gamma W^2/(\log W)^2\). Each has the lower bound (5). For \(t>2\), taking \(\gamma\downarrow0\) in the upper union and in \(1-(1-c_\gamma W^{-(1+\gamma)t})^{c'_\gamma W^2/\log^2 W}\) gives the right-tail log limit in (1). For \(t<2\), emptiness in those independent trials has probability at most \(\exp(-c_\gamma W^{2-(1+\gamma)t}/\log^2 W)\). Combine it with the lower probability from the preceding decreasing-event argument and let \(\gamma\downarrow0\), proving the other limit. They immediately give \(D_N/d_*\to2\).

## 3. Excluding macroscopic deviations from a diameter segment

Fix \(\eta>0\). Suppose a connected cluster \(C\) has diameter \(D\), diameter endpoints \(x,y\), and a vertex \(w\) at distance at least \(\eta D/2\) from \([x,y]\). There is \(c_\eta>0\) such that for every point \(z\)
\[
                     |x-z|+|y-z|+|w-z|\ge (1+c_\eta)D.                         \tag{6}
\]
Indeed normalize \(D=1\) and \(x=0,y=(1,0)\). The allowed \(w\)'s lie in a compact intersection of two unit disks separated from the segment. Restrict \(z\) to a compact ball since outside the sum is large. Equality at one in the triangle lower bound would force \(w=z\in[x,y]\), which is excluded.

In any spanning tree of the cluster, take the three-way junction of \(x,y,w\); it is a cluster vertex \(z\). The paths from the junction to the three sites have disjoint vertices after deleting \(z\). If a branch is empty simply omit it. In the coarse covering of the free box, take the corresponding lattice cell centers \(\hat z,\hat x,\hat y,\hat w\), with cell radii smaller than \(\ell/4\) by refining the fixed net if necessary. After deleting \(z\), the first site of each nonempty branch is still in \(B_{\ell/2}(\hat z)\), and its last is in its endpoint disk of radius \(\ell/2\). Thus the associated connections occur disjointly in BK's sense. The omitted branch uses the same center since its endpoint equals \(z\); very short branches cause no difficulty since (4) can be bounded by one there. Applying (4) three times and using (6) bounds the probability for a given coarse quadruple by
\[
                   C_\gamma e^{-(1-\gamma)\tau_p(1+c_\eta)D};
\]
the \(O(\ell)\) length change is absorbed in the constant. Restrict first to \(D_N\le M d_*\) for a fixed \(M>2\). There are \(O_\gamma(W^2)\) junction cells and \(O_\gamma((\log W)^6)\) triples of endpoint cells within that distance. For a lower threshold \(D\ge t d_*\) the bad-geometry probability on this restriction is therefore at most \(W^{2-(1-\gamma)(1+c_\eta)t+o(1)}\). For \(t=2-\delta\) choose \(\delta,\gamma\) small enough to make this vanish; the restriction fails with vanishing probability by (1). For \(t=u>2\), divide by the first probability of (1). Choose \(M>u\), so the probability of failing the restriction tends to zero also under the conditioning. The same choice of small \(\gamma\) makes the conditional bad-geometry probability vanish.

Finally, if all cluster vertices lie within \(\eta D/2\) of the segment, the other Hausdorff direction follows from connectedness. Along a nearest-neighbor path from \(x\) to \(y\) the axial coordinate (orthogonal projection onto the line) advances in jumps of magnitude at most one, so every axial coordinate between the endpoints is within one of some path vertex's coordinate. That vertex is at transverse distance at most \(\eta D/2\). Hence the entire segment lies within \(\eta D/2+1\le\eta D\) of the cluster for large \(D\). This proves (2) for the actual cluster and all diameter endpoint pairs, including ties.