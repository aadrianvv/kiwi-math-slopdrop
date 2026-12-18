# A complete surface with infinite chromatic number at every distance

*December 18, 2026.*

**Theorem.** There is one complete connected smooth Riemannian surface \(M\) without boundary such that, for **every** \(t>0\), the graph joining points at geodesic distance exactly \(t\) has chromatic number \(\aleph_0\). In fact it has arbitrarily large finite cliques at each \(t\). The same assertion holds in every dimension \(d\ge2\). Even among compact connected smooth surfaces, for every integer \(m\) there is a surface on which the \(t\)-distance graphs contain \(K_m\) for every \(t\) in a nonempty *interval* of realized distances.

This refutes both [Karabash's conjectures in the 2009 Open Problems Session, printed p. 182](https://www.cs.umd.edu/~gasarch/COURSES/752/S25/BOOKS/RTYTT.pdf#page=197), published 2011. His Conjecture 1 asserts Euclidean chromatic number at all but countably many positive distances for every smooth manifold; our \(M\) has none. His displayed Conjecture 2 asks for a whole initial interval of stable distances in dimension \(n>2\); our higher-dimensional examples have no such distance even arbitrarily close to zero. These are actual distances and the counterexample is complete, rather than the vacuous diameter obstruction for compact manifolds. This does not address an initial-interval conjecture restricted to compact manifolds or manifolds of bounded geometry.

The construction starts from the sphere-and-tube idea in [Eppstein, *Non-Euclidean Erdős–Anning Theorems*, SoCG 2025, Example 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/html/LIPIcs.SoCG.2025.46/LIPIcs.SoCG.2025.46.html#S4). His complete surfaces have unbounded clique sizes at the one prescribed distance \(1\) (and his incomplete cone handles all distances by scaling). The novel step here is an exact *interval of clique distances in a single smooth compact patch*, with coordinates and a Lipschitz certificate showing equality and surviving attachment. It is not a claim about inventing the single-distance construction. Focused searches found no prior all-distance complete surface or matching Karabash counterexample.

## 1. Variable-length clique patch

Fix \(m\ge2\). Put \(a=1/20\), \(\rho=2a\), and \(L=1-2a=9/10\). For each ordered pair of distinct vertices \(i,j\in\{1,\ldots,m\}\), choose
\[
 \alpha_{ij}\in(-1/4,0),\qquad
 \alpha_{ij}+\alpha_{ji}=-1/4
\]
with every \(\alpha_{ij}\) at any one \(i\) distinct; this is possible by picking one parameter per unordered pair and avoiding finitely many equalities. On a copy of the unit square flat torus at each \(i\), use the Euclidean chart disk of radius \(\rho\) centered at the origin, and set
\[
  p_i(z)=z e_1,\qquad
  w_{ij}=(\alpha_{ij},\sqrt{1-\alpha_{ij}^2}).
\]
For each \(j\ne i\) make a tiny smooth convex hole around a point just beyond \(a w_{ij}\) on its ray, wholly in the halfspace \(w_{ij}\cdot x\ge a\), with a short flat portion of boundary centered at \(a w_{ij}\) on the line \(w_{ij}\cdot x=a\). Such a hole is obtained by rounding a small rectangle away from the middle of that face with smooth nonnegative curvature. Make the holes and small adjoining collars disjoint and inside the chart disk. Since the finitely many \(w_{ij}\) are distinct, they may be chosen so that each radial segment from \(0\) to \(a w_{ij}\) avoids all other collars. Optionally cut two additional tiny smooth convex spare holes in one torus, away from those segments and inside the chart disk, for later connections.

On each torus with holes, use a metric that dominates the flat metric and is product near each boundary, while retaining the flat metric along the radial segments and a small neighborhood thereof on the vertex side. Here is an explicit collar construction. In outer normal coordinates \((r,\sigma)\) of a convex hole, where \(r\ge0\) goes into the torus piece and \(\sigma\) is arclength at the hole boundary, the Euclidean metric is
\[
 dr^2+(1+\kappa(\sigma)r)^2 d\sigma^2 .
\]
Take a collar of width \(\eta\), and replace \(r\) in the tangential coefficient by a smooth \(\widetilde r\ge r\) that equals \(\eta/2\) near zero and \(r\) outside the inner third of the collar (use a cutoff supported before \(\eta/3\)). Nonnegative curvature \(\kappa\) gives domination, and the metric becomes product near the boundary. At the flat front portion \(\kappa=0\), it remains Euclidean. Outside the collars make no changes.

For some common \(\delta>0\), all \(|z|\le\delta\) give straight segments from \(p_i(z)\) in direction \(w_{ij}\) meeting the intended flat portion normally and avoiding the other collars. Their endpoints are
\[
 b_{ij}(z)=p_i(z)+(a-\alpha_{ij} z)w_{ij}.
\]
All their lengths in the metric remain \(a-\alpha_{ij}z\). Parameterize each port boundary by the circle \(\mathbb R/\mathbb Z\) with parameter \(\theta=z\) on the small oriented arc \(b_{ij}(z)\). This is possible by taking smaller \(\delta\): the arc is a smooth parametrized embedded straight segment with positive speed, and its local parameter extends to a circle diffeomorphism, choosing orientation appropriately. Attach a cylinder \([0,L]\times(\mathbb R/\mathbb Z)\) between the \(ij\) and \(ji\) boundaries, matching parameter \(\theta\), with metric
\[
 ds^2+c(s,\theta)^2 d\theta^2 .
\]
Here \(c\) is smooth and positive, equal to the first end's boundary coefficient independent of \(s\) on \(0\le s\le \rho\), and similarly at the second end on \(L-\rho\le s\le L\). Smooth positive interpolation suffices in between. The product collars at both sides make the attachment smooth. The \(\theta=z\) longitudinal path has length \(L\). The concatenated direct path between \(p_i(z)\) and \(p_j(z)\) therefore has length
\[
  (a-\alpha_{ij}z)+L+(a-\alpha_{ji}z)=1+z/4.
\tag{1}
\]

## 2. A global Lipschitz certificate for each direct path

For a fixed unordered pair \(i,j\), define the following function on the chart-disk portions of their torus pieces:
\[
 F_i(x)=\min(w_{ij}\cdot x,a),\qquad
 F_j(x)=1-\min(w_{ji}\cdot x,a).
\]
They are 1-Lipschitz for the intrinsic distance in their pieces: Euclidean distance between two chart-disk points equals flat torus distance, and removing holes and enlarging the metric cannot decrease that distance. The prescribed ranges are \([-\rho,a]\) and \([1-a,1+\rho]\). Extend each function to its whole torus piece by the Lipschitz extension formula, and clip to its range. Use \(F=1/2\) on every other torus piece. On the designated \(ij\) cylinder use \(F(s,\theta)=a+s\), which matches both ends because the front holes are entirely in their respective halfspaces and the vertex functions are clipped to the portal level there.

On any other cylinder the endpoint data extend to a 1-Lipschitz function by the same extension formula, for the following reasons. Different ends have function values at distance at most \(1/2+\rho<L\), since only the designated cylinder joins the two extreme vertex pieces. For two points on the same end, their difference in function value is at most its intrinsic boundary-circle distance, by the vertex-piece bound. Paths within the constant-coefficient product slab at that end have length at least that boundary distance. Paths leaving the slab and returning have length at least \(2\rho\), larger than the oscillation \(a+\rho\) of either nonconstant vertex function. These facts check the Lipschitz inequality on the union of both attaching ends in the **intrinsic cylinder metric**, even if the middle is thinner.

The functions match on all seams. They combine to a 1-Lipschitz function for ambient path length: away from seams this is the piecewise bound, and in a small product chart about a seam the arclength along the circle gives flat coordinates; straight local segments cross the seam at most once and retain the bound on both sides. Thus the local inequalities can be summed along any rectifiable path. The function difference on the two marked points is \(1-(\alpha_{ij}+\alpha_{ji})z=1+z/4\), matching (1). This proves exact distance, excluding all shortcuts through other cylinders. The same bound works on a patch with its spare holes left temporarily as boundary. If no spares are cut, the patch is already compact and closed. In either case its \(m\) marked points at a common parameter \(z\) give \(K_m\) at all distances in the nonempty interval \([1-\delta/4,1+\delta/4]\).

## 3. One complete surface and every scale

For each \(m\ge2\) take such a patch with its two spare boundary circles, and for each positive rational \(q\) take a copy with all its lengths multiplied by \(q\). Enumerate the countable copies on a doubly infinite chain, joining consecutive spare boundaries by long cylinders with the same product-collar construction, leaving no boundary. For adjacent scales \(q,q'\) choose cylinder length \(1+4(q+q')\), and fixed product slabs of lengths at least \(\rho q,\rho q'\) at the respective ends.

Every clique distance from inside a patch remains exact on the whole surface. For its marked pair, scale the certificate from §2 by the patch's scale \(q\) and extend by zero on all other patches. On cylinders adjoining the selected patch the difference between endpoint values is at most \((1+\rho)q\), less than their length. On either end, the same-side Lipschitz check works by the product slabs: a path escaping the end slab pays at least \(2\rho q\) before returning at the relevant selected end, greater than the oscillation there, which is at most \((a+\rho)q\). Thus the endpoint data extend, and all other joining cylinders can use zero. This preserves the global calibration and direct path. Any path between pieces with very far apart indices must cross correspondingly many whole joining tubes, each of length at least one. A bounded ball therefore lies in finitely many compact pieces, including possibly adjacent cylinders. The chain is a connected second-countable smooth surface and its metric is complete.

Fix \(t>0\) and \(m\). Choose positive rational \(q\) so that \(t/q\in[1-\delta_m/4,1+\delta_m/4]\); this is possible because \(\delta_m>0\). The corresponding patch gives an actual \(K_m\) at distance \(t\) on the complete surface. Hence no finite coloring works at \(t\). A countable cover by balls of radius \(t/3\) gives a countable coloring, by assigning each point to its first cover ball, so the chromatic number is exactly \(\aleph_0\). For higher dimension take the Riemannian product with a Euclidean factor, which preserves the surface distances in a fixed slice and remains complete and second countable. The Euclidean \(t\)-distance graphs in any fixed dimension have finite chromatic number, for example by periodically coloring a grid of sufficiently small half-open cubes, so these manifolds have no stable distances.