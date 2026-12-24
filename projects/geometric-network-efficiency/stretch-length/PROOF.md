# The stretch–length exponent for Steiner networks is 3/4

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r247.md)

Proposed proof. The review is internal, not peer review or formal verification.

David Aldous and Tamar Lando, [*The stretch-length tradeoff in geometric networks: average case and worst case study*](https://arxiv.org/abs/1404.2653) (2014 preprint, 2015 publication), ask for the order of the cost of stretch $s$ as $s\downarrow1$; see also [Aldous's problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/stretch.html). In their model routes may use additional junctions. We prove
$$
\boxed{\displaystyle
\Psi^{\rm ave}(1+\epsilon)\asymp
\Psi^{\rm worst}(1+\epsilon)\asymp\epsilon^{-3/4}.}
$$
In the random case the same order is attainable without any additional vertices. In the worst case the distinction matters: [Tóth's minimum-weight theorem](https://arxiv.org/abs/2206.14911) for ordinary geometric graphs gives planar exponent $3/2$, not $3/4$.

[Aldous and Lando, p. 3](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=3) already obtained the planar **Steiner average upper** exponent $3/4$, a common lower exponent $3/8$ and a worst-case upper exponent $5/4$. The [planar Steiner lightness bound of Bhore and Tóth](https://drops.dagstuhl.de/storage/00lipics/lipics-vol189-socg2021/LIPIcs.SoCG.2021.15/LIPIcs.SoCG.2021.15.pdf#page=1) implies a worst-case upper exponent $1$ by the planar MST bound. Our sharp bounds concern absolute length at unit terminal density, not length divided by the instance's MST weight. [Wang's related constructions](https://www.stat.berkeley.edu/~aldous/Papers/lando_wang.pdf) improve upper bounds for three fixed stretch values; the result here concerns the asymptotic regime as stretch tends to one.

## 1. A finite statement in any fixed dimension

Fix $d\ge2$ and let $P$ be $n\ge2$ terminals in the cube $Q=[0,n^{1/d}]^d$ of volume $n$. Let $W(P,\epsilon)$ be the infimum of total length of a connected network of straight segments with a route of length at most $(1+\epsilon)|p-q|$ for each pair of terminals $p,q$. Steiner vertices are allowed. Write $W_0$ when all vertices must be terminals, so a route uses edges of the graph on $P$ and no new switching points. Crossings need not be junctions for that graph; adding them as junctions in the Steiner setting only helps. Let $X$ consist of $n$ iid uniform points of $Q$.

For the finite optimum it suffices to use finite networks and polygonal routes. The costs are measurable: for each finite graph topology, project auxiliary vertices into $Q$, allow coincident vertices, and impose the route constraints by the finite list of simple paths. The sets of configurations permitting such a realization of edge-sum at most a fixed bound are compact by projection. There are countably many topologies. In the Steiner case subdivision at crossings and overlapping endpoints shows that using the edge-sum infimum gives the same value as counting each segment of the union only once.

**Theorem.** Uniformly for $0<\epsilon\le1$,
$$
\begin{aligned}
\sup_{P} W(P,\epsilon)
 &\asymp_d\mathbb E W(X,\epsilon)
 \asymp_d\mathbb E W_0(X,\epsilon)\\
 &\asymp_d n\min\left\{n^{1+1/d},
              \epsilon^{-(d^2-1)/(2d)}\right\}.
\end{aligned}
\tag{1}
$$
Here constants depend only on $d$. For $d=2$, divide by $n$ and take $n\to\infty$ at fixed $\epsilon$ to obtain the stated answer for the two limits defined by Aldous–Lando. There is no need to assume existence of higher-dimensional limits.

We prove the three needed estimates separately. Write $a\lesssim_d b$ for $a\le C_d b$. In both upper bounds take $\delta=c_d\sqrt\epsilon$ with a sufficiently small fixed $c_d>0$; all estimates below hold for $0<\delta\le1/16$, with constants independent of its final choice. The complete graph always costs $O_d(n^{2+1/d})$.

## 2. A multiscale Steiner construction for arbitrary points

Use a $\delta$-net on the unit sphere with $O_d(\delta^{1-d})$ directions. At each direction use orthonormal coordinates with that direction as the forward axis, called the $x$-axis. Use only dyadic lengths $L$ for which some terminal pair has distance in $[L,2L)$; there are finitely many. For a fixed direction and length, the construction is to serve all ordered pairs at those distances whose unit directions are within $\delta$ of the forward direction.

Let $J=\lfloor\log_2(1/\delta)\rfloor$. Use a nested rectangular grid with longitudinal length and each transverse side at level $j=0,\ldots,J$ given by
$$
\ell_j=(L/16)8^{-j},\qquad w_j=(\delta L/16)4^{-j}.
$$
Each box splits into eight longitudinally and four in each transverse direction. Use half-open boxes with consistent boundary conventions. Note
$$
w_j/\ell_j=\delta 2^j\le1,\qquad
\ell_J\le\delta^3 L/2 .
\tag{2}
$$

For every box containing a terminal, with longitudinal interval $[x,x+\ell_j)$ and transverse center $y$, put in two hubs
$$
h^+=(x+2\ell_j,y),\qquad h^-=(x-\ell_j,y).
$$
Join each occupied child's positive hub to its parent's positive hub, and likewise for the negative hubs. For each served ordered pair join the positive hub of its level-zero source box to the negative hub of its level-zero destination box. A given box requires $O_d(1)$ such links: the longitudinal displacement of the terminals is at most $2L$ and the transverse displacement at most $2\delta L$, constant multiples of the corresponding level-zero sides.

**Terminal access.** Install a common unit Cartesian grid in the original coordinates, in a box of side $O_d(n^{1/d})$ containing all terminals and hubs with room for rounding to nearest grid points. This is possible since every used $L\le\sqrt d\,n^{1/d}$. Include the nearest-grid-point links of all terminals. The grid and these links together cost $O_d(n)$ once, not once per scale. When $\ell_J\le1$, link each terminal directly to both hubs of its last box. When $\ell_J>1$, link each of the last hubs to a nearest grid point instead. In either case a terminal can reach either last hub of its box at cost $O_d(\ell_J)$: in the latter case the grid route has length $O_d(\ell_J+1)$. One may keep the network inside $Q$ if desired by projecting each vertex onto $Q$ and replacing each edge by the segment joining its projections, which cannot increase lengths. Subdivide crossings in the Steiner network and count overlapped segments only once.

**Stretch.** Travel from the source to its final positive hub and up the positive hierarchy, take the link between level-zero hubs, then descend the negative hierarchy and reach the destination. On an ascent between levels $j+1$ and $j$, the longitudinal advance is at least $\ell_j-\ell_{j+1}=7\ell_j/8$, and the transverse displacement has norm $O_d(w_j)$. The same bounds hold for a descent on negative hubs. For a segment with forward advance $u>0$ and transverse displacement of norm $v$,
$$
\sqrt{u^2+v^2}-u\le v^2/(2u).
$$
Thus the excess over longitudinal advance on both hierarchies is at most
$$
O_d\left(\sum_{j=0}^{J-1} w_j^2/\ell_j\right)
 =O_d\left(\delta^2 L\sum_{j\ge0}2^{-j}\right)
 =O_d(\delta^2 L).
$$
The level-zero link advances by at least $(1-\delta^2/2)L-4\ell_0\ge L/2$ and its transverse displacement is $O_d(\delta L)$, so its excess has this same order. For the two access routes, excess over **signed** advance is at most twice their combined length, $O_d(\delta^3 L)$ by (2). The signed advances telescope to the longitudinal displacement of the pair, at most its distance. Thus stretch is at most $1+O_d(\delta^2)$ as required.

**Length.** The number of occupied boxes at level $j$ is
$$
O_d\left(n\min\{1,1/(\ell_j w_j^{d-1})\}\right).
$$
Indeed, the bound $n$ is trivial, and the boxes have disjoint interiors inside a box of volume $O_d(n)$ as all side lengths are $O_d(n^{1/d})$. Parent-to-child links charged to one parent cost $O_d(\ell_j)$ as there are boundedly many children, and the level-zero links cost $O_d(\ell_0)$ per source box. For $\ell_J>1$ the final grid connections also cost at most $O_d(\ell_J)$ per final box. For $\ell_J\le1$ direct terminal links cost at most $O_d(n\ell_J)$, which agrees with the full bound below since $w_J\le1$.

It follows that, apart from the one common grid, divided by $n$ the cost per direction is at most a constant times
$$
\sum_{j=0}^J\sum_{L\ {\rm dyadic}}
       \min\{\ell_j,w_j^{1-d}\}.
\tag{3}
$$
The order of summation is useful. For fixed $j$, write $z=\delta 2^j$, so $w_j=z\ell_j$. The two terms cross at $\ell_j=z^{-(d-1)/d}$. As $L$ ranges over dyadic lengths, both tails of the sum away from this crossing are geometric. Hence (3) is
$$
O_d\left(\sum_{j=0}^J(\delta 2^j)^{-(d-1)/d}\right)
 =O_d(\delta^{-(d-1)/d}).
$$
Multiplying by the number of directions gives total length $O_d(n\delta^{-(d^2-1)/d})$. This proves the claimed worst-case Steiner upper bound.

## 3. Random points need no Steiner vertices for the upper bound

Put $L_*=\delta^{-(d-1)/d}$ and $w=\delta L_*$. Include every edge of length less than $L_*$. For each pair $p,q$ at distance $D\ge L_*$, include the edge if and only if no third terminal lies within distance $w$ of the middle third of the segment $pq$.

If the edge is absent, use one such terminal as an intermediate point $z$ and apply the same rule recursively to $p,z$ and $z,q$. The two new distances are at most $(2/3+\delta)D\le3D/4$, so recursion terminates. The projection of $z$ on the line has distance at least $D/4$ from either endpoint along the segment, and its perpendicular displacement is at most $w$. Thus the sum of child distances is at most $D(1+C w^2/D^2)$ for an absolute constant $C$. The final route length divided by $D$ is at most the maximum, over branches, of the product of those factors at the split nodes: at each split use the larger of the two child stretch ratios. Along a branch the split distances decrease by a factor at most $3/4$ and are at least $L_*$. Thus
$$
\sum_{\rm splits\ on\ branch} w^2/D_{\rm split}^2
  \le \frac{(w/L_*)^2}{1-(3/4)^2}=O(\delta^2).
$$
The product is $1+O(\delta^2)$.

Condition on a pair of sample points. Its testing tube intersected with $Q$ has volume at least $c'_d D w^{d-1}$, since $\gtrsim D/w$ disjoint balls of radius $w/2$ centered on the middle third fit in the tube and each retains at least a fixed fraction in $Q$. For the latter use an orthant towards the more distant side in each coordinate and $w=\delta^{1/d}\le1$. For $n\ge4$, the conditional probability of including this long edge is therefore at most
$$
\exp(-c''_d D w^{d-1})=\exp(-c''_d D/L_*).
$$
Enlarging the multiplicative constant makes the bound valid for short edges as well. Integration in polar coordinates about the first endpoint, with the second endpoint having density $1/n$ in $Q$, gives
$$
\mathbb E W_0(X,\epsilon)
 \lesssim_d n\int_0^\infty u^d e^{-c''_d u/L_*}\,du
 \lesssim_d n L_*^{d+1}=n\delta^{-(d^2-1)/d}.
$$
Small $n$ is covered by the complete graph.

## 4. Random lower bound even with arbitrary Steiner points

Set
$$
\eta=\max\{\sqrt\epsilon,n^{-1/(d-1)}\},\qquad
L=b_d\eta^{-(d-1)/d},\qquad w=\eta L,
$$
where $b_d=1/(8\sqrt d)$. Thus $Lw^{d-1}=b_d^d$, $L\le b_d n^{1/d}$ and $\epsilon\le\eta^2$. Take a maximal $\eta$-separated family of unit directions on the sphere, of size $\asymp_d\eta^{1-d}$. By sphere packing, every cap of chord radius $C_d\eta$ contains only $O_d(1)$ family members for any fixed $C_d$.

For each selected direction $v$ tile space by boxes with longitudinal length $L$ along $v$ and transverse sides $w$. Keep all boxes meeting the ball of radius $n^{1/d}/4$ at the center of $Q$. All are contained in $Q$, since each diameter is at most $\sqrt d L\le n^{1/d}/8$. There are $\gtrsim_d n$ such boxes per direction by volume. Call a box successful if it contains a terminal in its first longitudinal quarter and one in its last quarter. Both quarter boxes have constant positive volume, so the success probability is bounded below uniformly in $n\ge2$ and $\epsilon$: for example test the first $\lfloor n/2\rfloor$ points for the first quarter and the remaining points for the last.

Consider any stretch-$(1+\epsilon)$ Steiner network and for each successful box take a simple route from a first-quarter terminal to a last-quarter terminal. In a finite network one may subdivide all intersections and overlaps and take a shortest simple path. Write $D$ for the distance between its endpoints and $u$ for the unit direction of the chord. Then $L/2\le D\lesssim_d L$ and $|u-v|\lesssim_d\eta$.

Two deterministic facts bound the reuse of length. The near-parallel path principle is classical here; compare [Bhore and Tóth, *On Euclidean Steiner (1+ε)-Spanners*, Lemma 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol187-stacs2021/LIPIcs.STACS.2021.13/LIPIcs.STACS.2021.13.pdf#page=4). We give a direct oriented-tangent calculation.

* Every point of the route lies in the ellipsoid with the two terminals as foci and major axis length $(1+\epsilon)D$. Its semiminor length is $\frac D2\sqrt{2\epsilon+\epsilon^2}=O_d(w)$. Its longitudinal axis is within $O_d(\eta)$ of $v$ in unit-vector distance. Thus the entire route lies inside a box with the same center and axes as its test box, of sides $O_d(L)$ longitudinally and $O_d(w)$ transversely.
* If $e$ denotes the oriented unit tangent along the route, then
$$
\int |e-u|^2\,d\ell=2(\text{route length}-D)\le 2\eta^2 D.
$$
Hence at least $D/2$ of the length has $|e-u|\le2\eta$. In particular $\gtrsim_d L$ of the route has tangent within $O_d(\eta)$ of $v$.

Charge only the length in the second fact. For a fixed direction, any given point belongs to boundedly many enlarged test boxes by the rectangular tiling. For a fixed unoriented network segment, the tangent condition allows boundedly many directions, by the cap bound applied at both signs. A simple route uses a given elementary edge at most once. Thus almost every point of the network receives only $O_d(1)$ charges, counting all directions, and its length is at least a constant times $L$ times the number of successful boxes. Taking the infimum and then expectation yields
$$
\mathbb E W(X,\epsilon)\gtrsim_d n L\eta^{1-d}
 \asymp_d n\eta^{-(d^2-1)/d}.
$$
Substitution of $\eta$ gives exactly the last expression of (1). Together with $W\le W_0$, the worst-case upper bound and the random graph upper bound, this finishes the proof.

## 5. Direct Poisson formulation

The same estimates apply directly to the rate-one Poisson interpretation of $\Psi^{\rm ave}$ in Aldous–Lando §2.1, without a separate infinite-volume compactness assertion. Use §3 on the whole space with a homogeneous rate-one Poisson process. It is an equivariant measurable rule, hence gives a stationary ergodic network; recursion still terminates for each pair. The two-point Mecke formula and the Poisson void probability give mean length per unit volume at most
$$
C_d\int_0^\infty u^d e^{-c_d' u/L_*}\,du=O_d(L_*^{d+1}).
$$
Indeed, for each fixed displacement, integrating the length contributed inside a unit-volume window over all translations of the segment gives exactly its length. Also only finitely many segments hit a given bounded ball almost surely: the same calculation for hits instead of length uses that the set of translations for which a length-$u$ segment hits that ball has volume $O(1+u)$, with the constant depending on the ball and dimension.

For the converse apply §4 in a cube of side $R$ with $\eta=\sqrt\epsilon$, keeping boxes meeting its central ball of radius $R/4$. For fixed $\epsilon$ and sufficiently large $R$, all the enlarged boxes also lie in the cube. Each success has probability bounded below by the independent Poisson counts on the two end quarters. The charging argument forces expected length in the cube at least $c_d R^d \eta^{-(d^2-1)/d}$. Even if distances are defined by infima over finite routes, one may take routes of stretch at most $1+2\epsilon$ and enlarge the constants in the two deterministic facts. Divide by $R^d$ and use stationarity.

## Reviewed companion from the December campaign

Planar exponent and finite mean cutoff already in R247/P22a stronger d-dimensional theorem. New manuscript additionally proves uniform failure probability exp(-c n) for lower bound, via Poissonized occupied tiles and disjoint angular cones, conditioning at exact n with only sqrt(n) loss. Tile geometry, constants, cutoff and complete-network upper check. Prior Aldous–Lando 2015 upper 3/4 and lower 3/8, Bhore–Toth near-parallel worst-case cited. No duplicate ranking. See [aldous-lando-average-stretch-length-sharp-three-quarter-exponent](supporting/aldous-lando-average-stretch-length-sharp-three-quarter-exponent.md).
