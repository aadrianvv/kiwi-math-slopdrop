# The sharp deterministic worst-case Steiner stretch exponent

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

## Statement and exact relation to Aldous–Lando

For each fixed \(d\ge 2\), there is \(C_d<\infty\) as follows. For every \(N\)-point set \(S\) in a Euclidean \(d\)-cube of volume \(N\), and every \(0<\epsilon\le1\), a finite straight-segment network inside the cube, with auxiliary vertices allowed, joins each pair at route length at most \((1+\epsilon)\) times its Euclidean separation and has total length at most
\[
C_dN\,\epsilon^{-(d^2-1)/(2d)}.
\]
Equivalently, in a unit cube the bound is \(C_d N^{(d-1)/d}\epsilon^{-(d^2-1)/(2d)}\). The exponent is sharp uniformly as \(N\to\infty\): for each sufficiently small fixed \(\epsilon\), for all sufficiently large \(N\) there is a configuration for which the minimum required length is at least \(c_dN\epsilon^{-(d^2-1)/(2d)}\). The lower bound follows immediately from the independent uniform-sample construction in the [companion average-case lower bound](aldous-lando-poisson-sharp-exponent.md): its uniform binomial estimate applies to every such \(N\) and to all networks even before restricting them to the cube. A maximum is not required for this implication, only a supremum at least the mean. The same worst-case lower scale also follows from the earlier construction in [Bhore–Tóth, proof of Theorem 1, equation (4)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol187-stacs2021/LIPIcs.STACS.2021.13/LIPIcs.STACS.2021.13.pdf#page=8): one can pack their separated grid instances and rescale to density one, with their near-geodesic regions disjoint across instances. The new worst-case result is the matching upper bound.

In particular the planar worst-case length density of [Aldous and Lando, *The stretch-length tradeoff in geometric networks* (2015), Eq. (2.1) and §5](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf) satisfies \(\Psi^{\rm worst}(1+\epsilon)\asymp\epsilon^{-3/4}\). Their §5 directional line-network bound has exponent \(5/4\); their Corollary 6.5 gives the \(3/4\) upper exponent for the **average**, not worst-case, model. This result is on absolute weight at fixed box size and cardinality, not weight relative to the Euclidean minimum spanning tree. In particular, the large worst-case Steiner lightness in [Bhore and Tóth, *Light Euclidean Steiner Spanners in the Plane*, SoCG 2021](https://doi.org/10.4230/LIPIcs.SoCG.2021.15) is perfectly consistent with the theorem. No equality of asymptotic constants, graph-only worst-case bound of this same exponent, or assertion of a higher-dimensional thermodynamic limit is made here.

## 1. Thin directional coordinates give an exact stretch budget

Set \(\theta=\sqrt{\epsilon}\). Choose \(O_d(\theta^{-(d-1)})\) unit vectors \(e\) whose spherical caps of angular radius \(\arctan(\theta/[2(d-1)])\) cover the sphere. Indeed, a maximal separated family at that angular distance is a cover, while its caps of half that radius are disjoint and have areas bounded below by a dimensional constant times \(\theta^{d-1}\).

For each such \(e\), let \(v_1,\ldots,v_d\) be the \(d\) unit vertices of a regular simplex centered at zero in \(e^\perp\), so \(\langle v_i,v_j\rangle=-1/(d-1)\) for \(i\ne j\). Define the invertible matrix \(B\) by its columns \(b_i=e+\theta v_i\). Subtracting one column from the others and expanding by the component on \(e\) shows that \(|\det B|=a_d\theta^{d-1}\) with \(a_d>0\); also \(\|B\|_{\rm op}\le\sqrt{2d}\). Call a pair \(p,q\) forward-qualified for this direction if \(q-p\ne0\) and its direction belongs to the chosen cap. Write \(\tau=\langle q-p,e\rangle>0\) and \(y=(q-p-\tau e)/(\theta\tau)\). Then \(\|y\|\le1/[2(d-1)]\), so its simplex barycentric weights
\[
\mu_i=\frac{1+(d-1)\langle y,v_i\rangle}{d}
\]
sum to one, satisfy \(\sum_i\mu_iv_i=y\), and lie in \([1/(2d),3/(2d)]\). Consequently for the transformed pair \(P=B^{-1}p,Q=B^{-1}q\), its coordinate increments \(\lambda_i=Q_i-P_i=\tau\mu_i\) are positive and \(\max_i\lambda_i\le3\min_i\lambda_i\).

Any coordinatewise nondecreasing axis-segment route from \(P\) to \(Q\), when mapped back by \(B\), has length exactly
\[
\sum_i |b_i|\lambda_i=\sqrt{1+\theta^2}\,\tau\le (1+\epsilon)|q-p|.
\]
Thus it suffices to realize such monotone routes, with no extra stretch from detours, for all forward-qualified pairs. (All nontrivial ordered pairs qualify in at least one chosen direction.)

## 2. A coarse grid and occupied-cell refinements

Write \(D=B^{-1}Q_N\), where \(Q_N\) is the original cube, and \(h_0=\theta^{-(d-1)/d}\). If \(N<h_0^d\), use the complete graph directly: its length is at most \(\sqrt d\,N^{2+1/d}\), and \(N^{1+1/d}\le h_0^{d+1}=\theta^{-(d^2-1)/d}\). Hence assume \(N^{1/d}\ge h_0\).

All grids below are in the transformed coordinates with axis-aligned cubes and origin zero. The up and down corners of a point \(P\) at mesh \(h\) have coordinates \(h\lceil P_i/h\rceil\) and \(h\lfloor P_i/h\rfloor\), respectively. They are both in its closed occupied cube, indexed by the coordinatewise floors; some coordinates coincide at grid boundaries. At each used mesh add two axis-segment access routes per city, one from the city monotonically upward to the up corner and one from the down corner monotonically upward to the city. Each route stays in the cube and has coordinate total length at most \(dh\). Grid cube skeleton means its one-dimensional edges, not its higher-dimensional faces.

At mesh \(h_0\), include the skeleton of every grid cube meeting the \(3\sqrt d\,h_0\)-neighborhood of \(D\). If \(\min_i\lambda_i\ge2h_0\), let \(A\) be the up corner of \(P\) and \(C\) the down corner of \(Q\); then \(A\le C\) coordinatewise. The straight segment \(AC\) remains within \(\sqrt d\,h_0\) of the segment \(PQ\subset D\), using linear interpolation between the two pairs of endpoints. An axis-grid monotone staircase between \(A\) and \(C\) stays within \(\sqrt d\,h_0\) of \(AC\): move each coordinate from its initial value to its final value at the times the corresponding linear coordinate crosses consecutive grid levels, breaking simultaneous moves in any order. Along each such move, all coordinates are within \(h_0\) of the corresponding point of \(AC\). Thus every staircase edge belongs to an included cube skeleton. Together with accesses this gives the required monotone route.

At each used finer mesh \(h=h_0 2^{-j}\), \(j\ge1\), include only the skeletons of those grid cubes whose indices have coordinatewise differences at most \(20\) from the index of some occupied cube. For a qualified pair with \(\min_i\lambda_i<2h_0\), choose \(j\ge1\) for which \(2h\le\min_i\lambda_i<4h\); comparability gives \(\max_i\lambda_i<12h\). The up and down corners are still ordered, and an axis-grid monotone path in the rectangle between them uses only cubes whose indices in each coordinate differ from the occupied cube index of \(P\) by at most \(14\). Again attach the accesses to route the pair. For each direction the set of qualified pairs is finite, with strictly positive minimum coordinate increment for every one; hence finitely many scales suffice. One can omit all finer scales if no qualified pair needs them.

## 3. Length, finiteness, and staying inside the original cube

The union of the coarse included grid cubes lies in the \(4\sqrt d\,h_0\)-neighborhood of \(D\). Since their interiors are disjoint, their number is at most
\[
h_0^{-d}\,\big|D+B_{\rm eucl}(0,4\sqrt d\,h_0)\big|
\le h_0^{-d}|\det B|^{-1}\big(N^{1/d}+8\sqrt d\,\|B\|_{\rm op}h_0\big)^d
=O_d\big(N\theta^{-(d-1)}h_0^{-d}\big).
\]
The inequality maps by \(B\) and encloses the image in a larger cube of the indicated side. Each cube skeleton has physical length \(O_d(h_0)\) because each basis segment of coordinate length \(h_0\) has physical length \(\sqrt{1+\theta^2}\,h_0\). Thus the coarse skeletons cost \(O_d(N\theta^{-(d-1)}h_0^{1-d})=O_d(Nh_0)\), as do all coarse accesses. At a finer mesh, at most \(41^dN\) cubes are included, so the fine skeleton and access cost is \(O_d(Nh)\). Summing the geometric mesh sizes gives \(O_d(Nh_0)\) per direction and therefore
\[
O_d(Nh_0\theta^{-(d-1)})=O_d(N\epsilon^{-(d^2-1)/(2d)})
\]
for the union of all directions. Coincident segments and additional connections can only improve routes.

If some physical edges leave \(Q_N\), apply nearest-point projection onto \(Q_N\) to the entire finite network. After aligning the physical coordinate axes to the original cube, this projection clips each coordinate to a closed interval, hence is 1-Lipschitz and maps a straight segment to a finite piecewise-straight path. It fixes the cities, lowers or preserves all exhibited route lengths and total network length, and gives a network inside the cube. Subdivide at all segment endpoints, genuine crossing points, and endpoints of collinear overlaps; then discard components containing no city. This produces a finite straight-edge Steiner network under either convention about crossings. No bound on the number of auxiliary vertices is needed.
