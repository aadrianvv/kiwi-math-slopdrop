# The high-intensity graph-speed endpoint for hyperbolic Poisson tessellations

[Benjamini–Paquette–Pfeffer, *Anchored expansion, speed and the Poisson–Voronoi tessellation in symmetric spaces*, open questions](https://arxiv.org/pdf/1409.4312#page=6) ask for the behavior of the **graph-distance speed** \(s(\lambda)\), in particular that it tends to zero as the intensity tends to infinity. The [published formulation is on p. 1922](https://projecteuclid.org/journals/annals-of-probability/volume-46/issue-4/Anchored-expansion-speed-and-the-PoissonVoronoi-tessellation-in-symmetric-spaces/10.1214/17-AOP1216.pdf#page=6). [Carrasco–Lessa–Paquette, Corollary 5](https://arxiv.org/pdf/1710.00733#page=31) already resolves the distinct low-intensity Delaunay graph endpoint. [Paquette, Proposition 4.1](https://arxiv.org/pdf/1707.00308#page=16) gives a finite-intensity ambient containment bound for Delaunay graph balls; the estimate below is uniform at the high-intensity length scale. We do not claim intensity-monotonicity, continuity, an optimal decay rate, or an ambient drift asymptotic.

**Theorem.** In real hyperbolic space \(\mathbb H^d\), \(d\ge2\), of curvature \(-1\), let \(\Pi_\lambda\) have intensity \(\lambda\) per unit hyperbolic volume. Write \(G_\lambda\) for the ordinary Poisson–Delaunay graph, or for the geodesic one-skeleton of the Poisson–Voronoi tessellation. For all sufficiently large \(\lambda\), almost surely in the tessellation and the simple random walk, from any graph vertex \(o\),
\[
 \limsup_{k\to\infty}\frac{d_{G_\lambda}(o,X_k)}k\le C_d\lambda^{-1/d}. \tag{1}
\]
The same bound holds in the Delaunay Palm setting (inserting a nucleus at a fixed origin). Thus the graph speed, where defined as a limit, tends to zero at high intensity. In particular it addresses the Delaunay endpoint in the original open question. The one-skeleton assertion uses its own edge and vertex estimates below.

## 1. A deterministic contraction estimate

Fix \(R>0\). Call a point vacant if its open hyperbolic radius-\(R\) ball contains no nuclei. Every point on a Delaunay edge of length \(>2R\) is at distance at most \(R\) from a vacant point. Indeed a Delaunay edge has an open empty witness ball through both endpoints, of radius \(>R\) by the triangle inequality. The edge lies in its closure by geodesic convexity. Move any point of the edge toward the witness center by the amount needed to reach its concentric subball with radius lowered by \(R\); the move is at most \(R\), and the new point has an open vacant ball of radius \(R\). Delaunay edges of length at most \(2R\) need no vacancy certificate.

For the Voronoi one-skeleton an edge is a portion of a geodesic (an intersection of bisectors), and a single incident nucleus is nearest throughout it. The portion within distance \(R\) of that nucleus has length at most \(2R\), by convexity and diameter of its \(R\)-ball. Every other point on the edge is itself vacant. Thus in either case along any \(k\)-edge path there are marked portions of total length at most \(2Rk\) outside which the path lies within distance \(R\) of vacant points.

Take a deterministic maximal \(R/10\)-separated net \(\mathcal N_R\). For a given finite path collect the net points within \(R/10\) of vacant witnesses used for the nonmarked portions; these lie in a bounded neighborhood of the path, hence there are finitely many. Every collected center \(z\) has an empty open ball \(B(z,9R/10)\). Choose a maximal \(2R\)-separated subset of the collected centers. Their \(9R/10\)-balls are pairwise disjoint, and the closed radius-\(4R\) balls around them cover the entire nonmarked part of the path, by the three successive distances \(R,R/10,2R\).

Join these closed balls and the two path endpoints (radius zero balls) in a complete finite auxiliary graph with edge weights equal to the distances between the corresponding sets. Its shortest-path distance from the initial to final point is at most the length outside the union of the radius-\(4R\) balls. To prove this without assumptions on how often the original path visits a ball, let \(D_i\) be the shortest-path value to ball \(i\) from the starting point. The function
\[
 f(x)=\min_i\{D_i+\operatorname{dist}(x,B_i)\},
\]
including the initial point among the \(B_i\)'s, is 1-Lipschitz and equals \(D_i\) throughout \(B_i\), by the triangle inequality for the auxiliary shortest values using the edge \(j,i\). At the final point it equals its auxiliary distance. Along an arclength parametrization of the path, \(f\) has derivative zero a.e. on each preimage of a ball (it is constant there), and derivative bounded by one elsewhere. This proves the claimed contraction bound. In particular we may choose a **simple** shortest chain by removing any nonnegative-weight cycles, including cycles of zero weight. If it visits \(M\) selected centers, the sum of the actual center-to-center distances, including initial and final endpoints, is at most
\[
                              2Rk+8RM. \tag{2}
\]
Indeed distance of two closed metric balls of radii \(r_i,r_j\) is \((d(z_i,z_j)-r_i-r_j)_+\); each visited radius-\(4R\) ball is charged at most twice. The centers in the chain retain their disjoint smaller void balls, regardless of which balls the original path visited repeatedly.

## 2. Uniform counting at the small geometric scale

For \(R\) sufficiently small depending only on \(d\), uniformly in \(x\in\mathbb H^d\),
\[
                          \sum_{z\in\mathcal N_R} e^{-d(x,z)/R}\le C_d. \tag{3}
\]
To see this use pairwise disjoint radius-\(R/20\) balls about net points, each of volume at least \(c_dR^d\). On each such ball the exponential weight changes by at most \(e^{1/20}\). The integral over the whole space is \(O_d(R^d)\): by polar coordinates, \(\sinh r\le r e^r\) and for \(R<1/(2(d-1))\) the radial weight is bounded by \(r^{d-1}e^{-r/(2R)}\) times a dimensional constant. This proves (3).

Fix a deterministic net point \(b\). Consider graph paths of at most \(k\) edges whose start is within \(R/10\) of \(b\). By (2), a chosen chain with \(M\) intermediate centers has sum of distances from \(b\) through those centers at most \(2Rk+8RM+R/10\) (we may drop the final segment). From (3) the number of ordered center sequences of length \(M\) satisfying this distance bound is at most
\[
                    \exp(2k+8M+1/10)C_d^M.
\]
We only consider sequences with pairwise disjoint small void balls; for each such deterministic sequence the Poisson probability all its balls are empty is exactly \(\exp[-\lambda M|B(9R/10)|]\), at most that under insertion of a Palm root. Set \(R=A_d\lambda^{-1/d}\) with a large fixed dimensional constant, and take \(\lambda\) sufficiently large that \(R\) is in the range of (3). Since \(\lambda |B(9R/10)|\ge c_d A_d^d\), choose \(A_d\) so this is at least \(13+\log C_d\). The union bound on all \(M\ge k\) is then \(O(e^{-3k})\). Borel–Cantelli, and intersection over the countable net points \(b\), shows that for every starting vertex, for all sufficiently large \(k\) every graph path with at most \(k\) steps from it has a chain as above with \(M<k\). Hence its endpoint is within ambient distance \(10Rk\) of its start, by (2). The proof applies to both graph choices, including a root that is random and not a Poisson nucleus.

## 3. From graph-ball growth to graph speed

Almost surely hyperbolic ambient balls centered at a fixed origin contain at most \(\exp((d-1+o(1))r)\) Poisson points at radius \(r\to\infty\), by Poisson tails and hyperbolic volume growth. The same holds for any finite shift of the center. For the Delaunay graph this bounds the number of ambient-ball vertices directly. For the one-skeleton, every Voronoi vertex has \(d+1\) equidistant nearest sites a.s.; each site tuple gives at most one vertex, since equal distances are the \(d\) homogeneous linear constraints in the hyperboloid model, with the unique future unit timelike solution in general position. If the vertex lies in the ambient radius-\(r\) ball, the distance to its nearest site is at most \(r+O(1)\), by comparison to one fixed site, so all its defining sites lie in the radius-\((2r+O(1))\) ball. Thus its ambient-ball vertex count has exponential growth exponent at most \(2(d+1)(d-1)\) as well. In either graph, (2)–(3) give \(\log|B_{G_\lambda}(o,k)|\le C_d R k+o(k)\) a.s. for fixed \(\lambda\).

For simple random walk the Carne–Varopoulos bound is
\[
 \mathbb P_o(X_k=y)\le 2\sqrt{\deg(y)/\deg(o)}\exp(-d_G(o,y)^2/(2k)).
\]
Sum by integer distance shells. For \(d_G(o,y)=r\), \(\deg(y)\le |B_G(o,r+1)|\) and \(|S_G(o,r)|\le |B_G(o,r)|\). Thus for all large \(r\), conditional on the environment, the contribution of the shell is at most
\[
 2\exp\!\left[\big((3/2)C_d+1\big)Rr-r^2/(2k)\right];
\]
here the \(o(r)\) terms and the shift by one in the ball radius are absorbed into \(Rr\), for each fixed \(\lambda\). Take \(v=4((3/2)C_d+1)R\). For \(r\ge vk\), the displayed exponent is at most \(-vr/4\). The sum over these shells is \(O_v(e^{-v^2k/4})\), hence summable in \(k\). Borel–Cantelli proves (1); its metric throughout is the discrete graph distance and the hyperbolic length scale enters only in the comparison.
