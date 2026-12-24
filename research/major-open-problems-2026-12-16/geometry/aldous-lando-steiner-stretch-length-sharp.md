# Sharp absolute length of Euclidean Steiner spanners

Research draft, 18 December 2026.

Fix \(d\ge2\) and let \(W_\varepsilon(S)\) be the infimum of total Euclidean length of a finite straight-segment network that contains a route of length at most \((1+\varepsilon)|x-y|\) for every \(x,y\in S\). Junctions may be placed anywhere, and intersecting segments may be split at their intersection. Total length is length of the union, without counting overlaps twice. Let
\[
\alpha_d=\frac{d^2-1}{2d},\qquad \beta_d=\frac{d-1}{2d}.
\]
For \(n\ge2\), \(L>0\), and \(0<\varepsilon\le1\), if \(U_n\) consists of \(n\) independent uniform points in the cube of side \(L\), then
\[
\boxed{\quad
\mathbb E W_\varepsilon(U_n)
\ \asymp_d\
\sup_{\substack{S\subset[0,L]^d\\ |S|=n}} W_\varepsilon(S)
\ \asymp_d\
L\min\{n^2,\ n^{\,1-1/d}\varepsilon^{-\alpha_d}\}.
\quad}
\tag{1}
\]
The estimates are uniform jointly in \(n,L,\varepsilon\). For the \(M\times\cdots\times M\) section of the integer lattice, \(M\ge2\), one likewise has
\[
\boxed{\quad
W_\varepsilon(\{0,\ldots,M-1\}^{d})
\ \asymp_d\
M^{d}\min\{M^{d+1},\varepsilon^{-\alpha_d}\}.
\quad}
\tag{2}
\]

In particular the two planar limits in [Aldous–Lando (2015), pp. 125–151](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf), defined by dividing length by \(n\) in a square of area \(n\) and first letting \(n\to\infty\) at fixed stretch, satisfy
\[
\Psi^{\rm ave}(1+\varepsilon)\asymp\Psi^{\rm worst}(1+\varepsilon)
\asymp\varepsilon^{-3/4}.
\]
This answers their [stretch–length exponent question](https://www.stat.berkeley.edu/~aldous/Research/OP/stretch.html) for Steiner networks. Their Corollary 6.5 gave the average upper exponent \(3/4\); Proposition 7.1 gave a lower exponent \(3/8\); (5.5) gave a worst upper exponent \(5/4\). [Haoyu Wang's note](https://www.stat.berkeley.edu/~aldous/Papers/lando_wang.pdf) improves upper constants at \(s=2,3/2,\sqrt2\), not the exponent as \(s\downarrow1\). Equations (1)–(2) also settle the two Steiner questions at the end of [Tóth, *Minimum Weight Euclidean \((1+\varepsilon)\)-Spanners*, arXiv:2206.14911v3, p. 25](https://arxiv.org/pdf/2206.14911v3#page=25), for arbitrary finite sets in cubes and for integer lattice sections in every fixed dimension. Tóth's own worst-set exponent \(2\alpha_d\) is for graphs on exactly the input vertices, so the corresponding worst-case exponents are not the same in the two models.

The nearby theorem of [Bhore–Tóth, *Euclidean Steiner Spanners: Light and Sparse*, Theorems 1–2](https://arxiv.org/abs/2206.09648) gives sharp worst-case lightness \(\Theta(\varepsilon^{-1})\) in the plane **relative to the instance's minimum spanning tree**. It is a different normalization. Their Lemmas 3–4 and §3 give angle estimates and aligned-path packing for a deterministic two-plane construction. We use the same relevant geometric principles, but the sparse-cylinder exclusion in the two input laws and the volume-normalized lattice/terminal construction below are different. Aldous–Lando §5 already uses a grid and access roads; the new grid uses small directed slopes on both portal and interior edges, together with density-dependent dyadic repairs. Tóth §2 proves the planar non-Steiner lattice lower bound using a primitive-direction empty slab; the lattice proof here gives the higher-dimensional density of clean directions and makes it into an obstruction even when Steiner junctions are allowed. Targeted searches for these exact stretch–length and Steiner minimum-weight questions did not locate earlier matching-order results.

## 1. The directional grid and its length

Set \(\theta=\sqrt{\varepsilon}/(16\sqrt d)\). A maximal angular \(\theta\)-separated set of directions in the unit sphere is a \(\theta\)-net of cardinality \(O_d(\theta^{-(d-1)})\), by disjoint caps of radius \(\theta/2\). Use every direction in this net. For one direction \(u\), write orthonormal coordinates as \((t,w)\in\mathbb R\times\mathbb R^{d-1}\), with \(t\) along \(u\). For a length scale \(r>0\), put \(h=r/16\) and \(b=\theta h\). Use grid vertices \((jh,bm)\) for \(j\in\mathbb Z\) and \(m\in\mathbb Z^{d-1}\), with edges from \((jh,bm)\) to \(((j+1)h,b(m+k))\) for \(\|k\|_\infty\le4\).

For each terminal \(x=(t_x,w_x)\), connect it to two grid portals, using the nearest integer transverse coordinates to \(w_x/b\) and the longitudinal indices \(\lfloor t_x/h\rfloor+2\) and \(\lceil t_x/h\rceil-2\). They lie forward and backward by distances in \([h,2h]\) along \(u\), their transverse displacements are at most \(b/2\) in each coordinate, and either attachment has total length \(O_d(r)\).

Suppose \(|y-x|\ge r\) and the directed vector \(y-x\) is within angle \(\theta\) of \(u\). Then \(D=(t_y-t_x)/h\ge16\cos\theta>15\), so the forward portal of \(x\) and the backward portal of \(y\) are separated in the correct order by an integer number \(J\ge D-4>11\) of grid steps. Their transverse indices \(m_x,m_y\) satisfy
\[
\|m_y-m_x\|_\infty\le \frac{\tan\theta}{\theta} D+1\le 2D+1\le 2J+9<3J.
\]
Round each coordinate of \(m_x+j(m_y-m_x)/J\) to the nearest integer for \(j=0,\ldots,J\), with a fixed rounding convention. Consecutive values differ by at most 4 in each coordinate, and lie in the coordinate box between \(m_x,m_y\). This is a grid path joining the portals. After the attachments, every segment of the resulting \(xy\)-route increases \(t\) and its transverse Euclidean slope is at most \(4\theta\sqrt{d-1}\). The total route length is thus at most
\[
\sqrt{1+16(d-1)\theta^2}\,(t_y-t_x)\le(1+\varepsilon)|y-x|.
\tag{3}
\]
This argument does not incur an additive error proportional to \(r\).

For terminals in an ordinary cube of side \(H\), the portals and all grid paths used in this proof stay in the smallest axis-aligned box in \((t,w)\)-coordinates containing that cube, enlarged on every side by \(2h+b\). The coordinate ranges of the grid interpolation stay between the corresponding endpoint portal coordinates. Use only grid edges between vertices of this enlarged box. The number of grid vertices is at most \(C_d(1+H/r)(1+H/(\theta r))^{d-1}\); each has only \(O_d(1)\) incident edges of length \(O_d(r)\). This proves two bounds after taking the union over directions:
* For \(H\ge r\), the grid length is at most \(C_d H^d\theta^{-2(d-1)}r^{1-d}\).
* For \(H=O_d(r)\), the grid length is at most \(C_d r\theta^{-2(d-1)}\).

In either case \(m\) terminals cost at most \(C_d m\theta^{-(d-1)}r\) in attachments. All costs are upper bounds on length of the union. Unused components may be discarded; if it is required that the network lie inside the original cube, coordinatewise orthogonal projection onto that cube is \(1\)-Lipschitz, maps segments to polygonal curves, fixes terminals, and cannot increase network or route length. Finite junction refinement produces a finite segment network under either convention.

## 2. Deterministic upper bound for all scales

By rescaling, first take the cube to have side \(\ell=n^{1/d}\) and volume \(n\). Put \(R=\theta^{-(d-1)/d}\). If \(\ell\ge R\), handle all pairs of distance at least \(R\) by the scale-\(R\) grid in §1. Its grid and attachments cost at most
\[
C_d n\big(\theta^{-2(d-1)}R^{1-d}+\theta^{-(d-1)}R\big)
= C'_d n\theta^{-2\alpha_d}.
\tag{4}
\]
For shorter pairs use dyadic scales \(r=R/2,R/4,\ldots\) and handle distances \([r,2r)\) at scale \(r\). Partition space into half-open cubes of side \(r\) and enlarge each by \(2r\) in all coordinates. Any pair at that scale belongs to the enlarged cube of its first point. Each terminal belongs to at most \(C_d\) enlarged cubes. If an enlarged cube contains \(m\le \theta^{-(d-1)}\) terminals, insert direct segments between them at total cost at most \(C_d m^2r\le C_d m\theta^{-(d-1)}r\). Ignore cubes with fewer than two terminals. For \(m>\theta^{-(d-1)}\), use the local grid bound in §1 with \(H=5r\); the length is again at most \(C_d m\theta^{-(d-1)}r\). Summing over cubes and over scales costs at most \(C_d n\theta^{-(d-1)}R\), of the same order as (4). For a finite set one stops once below its minimum pair distance, so only finitely many grids are needed. No density bound within any local cube is assumed.

The complete graph always has cost at most \(C_d\ell n^2\). If \(\ell<R\), this is at most \(C_d n R^{d+1}=C_d n\theta^{-2\alpha_d}\), so no global lattice is needed in that case. Thus the upper bound is the minimum of the two estimates for every \(n\) and \(\varepsilon\), and scaling back by \(L/n^{1/d}\) gives the upper half of (1).

## 3. Short paths consume length in a thin compatible direction

Fix a scale \(r>0\) and consider terminal pairs of length at most \(A_d r\), where \(A_d=2\sqrt d\). For \(x,y\), let \(l=|y-x|\), \(u=(y-x)/l\), and choose a shortest route \(P\) in a given spanner. One can refine the finite segment network into a graph with no overlapping edge interiors, so a shortest route can be taken simple. Call its directed segments good if their unit tangent \(v\) has \(|v-u|\le4\sqrt\varepsilon\). Since directed projections telescope,
\[
\sum_{e\in P}|e|\,(1-v_e\cdot u)=\operatorname{len}(P)-l\le\varepsilon l.
\tag{5}
\]
Every bad unit tangent contributes \(1-v_e\cdot u>8\varepsilon\), so total bad length is at most \(l/8\). The good length of the portion whose \(u\)-projection from \(x\) is in \([l/4,3l/4]\) is at least \(3l/8\): the projection of the full portion covers this middle interval, and the projection is \(1\)-Lipschitz. This argument remains valid when the route is not monotone.

Every point \(z\) of the route lies in the ellipsoid with foci \(x,y\) and major axis \((1+\varepsilon)l\), since \(|z-x|+|z-y|\le\operatorname{len}(P)\). Its distance to the line \(xy\) is at most \(l\sqrt\varepsilon\), its distance to the midpoint at most \(l\), and its distance to either endpoint at most \(2l\). Let \(C_{xy}\) be the cylinder about the line \(xy\) centered at the midpoint, with axial half-length \(40A_d r\) and transverse radius \(40 A_d r\sqrt\varepsilon\). If the good portions of routes for two pairs \(xy\) and \(x'y'\) meet in positive length, some positive-length collinear subsegment is good for both. At a point \(z\) in that segment the unit directions of \(xy\) and \(x'y'\) therefore differ by at most \(8\sqrt\varepsilon\) after possibly reversing one of them. Each of \(x',y'\) is at distance at most \(2A_d r\) from \(z\), with orthogonal displacement from \(z\) in the \(x'y'\)-axis coordinates at most \(A_d r\sqrt\varepsilon\). Projecting onto \(u^\perp\) gives at most \(17A_d r\sqrt\varepsilon\) for this displacement, then at most \(18A_d r\sqrt\varepsilon\) relative to the line \(xy\). The longitudinal bound follows from \(|z-(x+y)/2|\le A_d r\). Thus both other endpoints belong to \(C_{xy}\).

In particular, pairs whose respective cylinders contain no other terminal have good portions that are pairwise disjoint in length. More generally, suppose each cylinder contains only terminals collinear with its defining pair. Then overlap is possible only for pairs on the same line; if for those pairs the open intervals between the endpoints are disjoint, their middle portions are disjoint as well. The charge \(3l/8\) for each such pair can thus be added to a bound on the total length. Transverse crossings, and endpoint contacts on a line, have zero length, so they do not cause double counting.

## 4. Binomial and Poisson lower bounds

For uniform independent terminals in the cube of side \(L\), choose
\[
r=\kappa_d L\min\{1,n^{-1/d}\varepsilon^{-\beta_d}\},
\]
where \(\kappa_d>0\) is a sufficiently small dimensional constant. A labeled pair, with its first site in the central cube of side \(L/2\), has distance in \([r,2r]\) with probability at least \(c_d(r/L)^d\) including the central-cube requirement. Given the two positions, the cylinder in §3 has volume at most \(C_d r^d\varepsilon^{(d-1)/2}\). The expected number of other points in it is at most \(C_d\kappa_d^d\le1/2\), so the probability it is empty of other points is at least \(1/2\). Therefore the expected number of these unordered isolated pairs is at least \(c_d n^2(r/L)^d\); one may check the first-site requirement for the smaller label. Each pair forces at least \(3r/8\) of nonoverlapping network length, in every spanner on that configuration, even if the network is chosen after seeing all points. Taking expectations and then simplifying \(c_dn^2r^{d+1}/L^d\) gives the lower half of (1).

For clarity the optimum defining the random variable is measurable: one may take an infimum over countably many abstract finite graph types with labeled terminal vertices, minimizing over the remaining vertices in the compact cube. For one type, route feasibility is closed (the finite minimum of simple path lengths is continuous), and feasible objective sublevel sets project to compact sets in the terminal coordinates. Using sum of edge lengths loses nothing for the overall infimum after subdivision of overlapping segments into distinct pieces. The infimum of the resulting countable family of Borel functions is Borel.

For rate-one Poisson input in that cube, condition on the number of points and use (1). When \(L\to\infty\) with \(\varepsilon\) fixed, the Poisson count is between \(L^d/2\) and \(2L^d\) with probability tending to one, and its \((1-1/d)\)-moment is \(O_d(L^{d-1})\) by Jensen's inequality. Thus dividing expected length by \(L^d\) gives the same upper and lower orders \(\Theta_d(\varepsilon^{-\alpha_d})\). In the planar case the precise finite-volume limits are those of Aldous–Lando §2, and their (2.7) identifies the stationary Poisson interpretation of the average. The higher-dimensional order estimates do not need a separate assertion of existence of density-normalized limit constants.

## 5. Integer lattice lower bound in every dimension

Take \(K=\min\{M,\varepsilon^{-\beta_d}\}\) and \(r=\lfloor\kappa_d K\rfloor\). First assume \(K\) is larger than a sufficiently large dimensional constant so \(r\) is large. Among the vectors \(v\in\{1,\ldots,r\}^d\) with \(v_1\in[r/2,r]\), there are \(\Omega_d(r^d)\) primitive ones (their coordinates have greatest common divisor 1). Indeed, the number with all coordinates divisible by an integer \(k\ge2\) is at most \((r/(2k)+1)(r/k)^{d-1}\). The union bound gives at most
\[
\frac{r^d}{2}\sum_{k\ge2}k^{-d}+O_d(r^{d-1}\log(2r)),
\]
where the series is strictly below \(1\) (even in \(d=2\)).

Discard any \(v\) for which the cylinder \(C_{0v}\) of §3 contains a lattice point \(w\notin\mathbb R v\). The cylinder gives \(|w_1|\le C_d r\) and \(\operatorname{dist}(w,\mathbb R v)\le C_d r\sqrt\varepsilon\). Put \(a=v_1\), \(b=w_1\), and \(g=\gcd(a,b)\ge1\). For \(2\le j\le d\) put \(\delta_j=aw_j-bv_j\); all satisfy
\[
|\delta_j|\le D:=C'_d r^2\sqrt\varepsilon,\qquad \delta_j\in g\mathbb Z.
\]
The bound follows by subtracting the nearest real multiple of \(v\) from \(w\) and using \(|v_j|\le r\). Some \(\delta_j\ne0\), so \(g\le D\). For any fixed \(a,b\) at this stage there are at most \(3D/g\) possibilities for each \(\delta_j\). For each such value, the possible \(v_j\) in \([1,r]\) are in one residue class modulo \(a/g\), hence at most \(1+rg/a\le3g\); \(w_j\) is then determined. Summing the bounds over the \(O_d(r^2)\) choices of \(a,b\) yields at most
\[
C_d r^2 D^{d-1}=C''_d\varepsilon^{(d-1)/2}r^{2d}
\le C''_d\kappa_d^d r^d
\tag{6}
\]
ordered bad \((v,w)\), and hence at most that many bad \(v\). If \(D<1\), there are none. Choose \(\kappa_d\) small enough that (6) discards at most half the primitive lower count, and also small enough that \(r\le M/4\).

Each remaining \(v\) is usable from \(\Omega_d(M^d)\) grid starting sites \(x\) with \(x+v\) in the section. These pairs have length between \(r/2\) and \(\sqrt d r\); by construction each enlarged cylinder contains only lattice sites collinear with its defining pair. If another counted pair lies on that same line, a primitive lattice vector spans all integer steps along the line (by Bézout's identity). Since the orientations have positive first coordinate and both vectors are primitive, the other difference is the same \(v\). The two endpoint intervals of distinct pairs on the line are therefore disjoint except possibly at an endpoint. The middle good portions can all be charged separately by §3. Their total length is at least \(c_d M^d r^{d+1}\). When \(K\) is below the fixed dimensional bound, the needed lower estimate is just \(c_d M^d\): disjoint balls of radius \(1/3\) about lattice terminals each contain at least \(1/3\) of any network connecting the terminal to another one. This finishes the lower bound for all \(M\ge2\). The upper bound follows from the deterministic part of (1) with \(n=M^d\) and \(L=M-1\).