# Four colorful groups in three dimensions, including rainbow triangles

> **Verification campaign (2026-12):** VERIFIED (as part of the three-dimensional count chain, group P1b) — [report](../../review/reports/p1b.md)

The remaining group-size-three case of the four-group problem in R³ reduces to a new one-sided lemma: twelve points in four colors of size three always have a strictly separable rainbow triple. Unlike the failed first-bisection approach, this peels one group and leaves a three-group instance. Together with the earlier all-k≥4 result, this covers every feasible four-group profile in R³. No computer certificate is used.

## Rainbow cap lemma

Let X be in general position in R³, use at most four colors with at most three points in each, and suppose 8≤|X|≤12. Some open halfspace contains exactly three points of X, with three distinct colors.

Assume there is no such cap. Replace the points by uniformly filled balls of radius ε and unit mass, keeping their colors. For each unit direction u choose the top halfspace of mass 3, and let x_ε(u) be its vector of masses in the four colors. This is continuous on S². In fact the offset can be selected in a fixed bounded interval, and every limit of offsets for directions tending to u gives a mass-three cap at u. If the mass-three offset is not unique, the intervening slab has zero mass of every color, so the color vector is independent of the choice.

For any limit x of x_ε(u) as ε→0 and u converges, also take a converging subsequence of offsets and point fractions. The points strictly above the limiting plane are all selected, and only the at most three boundary points can be fractional. If x has three or more positive coordinates, either two strictly selected points have the same color, or we can add distinct new colors from the boundary until the top cap is rainbow. In the latter case the desired selection of boundary points can be made strict by interpolating signs on these affinely independent points and perturbing the plane. Thus every such limit lies in the closed set T consisting of the six edges of the simplex {x_i≥0, sum x_i=3}, together with its four corners C_i={x_i≥2}.

Define a continuous map from T to the abstract graph K4. Collapse C_i to vertex i. On the simplex edge with colors i,j, use parameter x_i−1 along the edge from j to i for 1≤x_i≤2; outside that interval the edge is already in one of the collapsed corners. Embed K4 in R² (draw a triangle with the fourth vertex inside). The resulting map T→R² extends continuously to the entire simplex by applying the Tietze extension theorem to each coordinate. Call the extension f.

Apply Borsuk–Ulam to u↦f(x_ε(u)) from S² to R². Let ε tend to zero along a subsequence of antipodal pairs having equal images, with both caps and all point fractions converging. Their limit color vectors x,y are in T and have the same graph image. They cannot both map to a vertex i, since then x_i,y_i≥2 but the color has at most three points, and the two caps of mass 3 are disjoint for every ε. They therefore map to the interior of a common graph edge. On that central interval the map is injective, so x=y and just two colors have positive mass. Each of these masses is 1.5: their sum is 3 and each is at most 1.5 by the paired caps' combined color stock. In particular these two colors both have total size 3 and neither leaves any middle mass.

If the two limiting cap planes are distinct, a point has positive limiting mass in at most one cap. The two exhausted colors then have integral mass in each cap, contrary to 1.5. If the limiting planes coincide, all |X|−6 points of other colors must lie in their common plane. Also, for each of the two exhausted colors at least one point must lie in the plane because its mass in a cap is nonintegral. There are at least |X|−4≥4 coplanar points, contrary to general position. This finishes the lemma.

## Apply it to four groups of size three

Feasibility here means that every color has at most four points. Merge whole colors whenever the merged class still has size at most four. The terminal count profiles for 12 points are (4,4,4), (4,3,3,2), and (3,3,3,3). Indeed, there cannot be five classes with every pair summing to more than four; checking the smallest class as 1, 2, or ≥3 gives the listed possibilities.

- (4,4,4) follows from the [published three-color equipartition theorem](https://arxiv.org/abs/1705.03953).
- For (4,3,3,2), name the classes A,B,C,D in that order. Bisect A, C, and the pool B∪D by the ham-sandwich theorem, using a common small-ball approximation and limiting plane. Round A to two per side. The pool can be rounded to three on either chosen side and two on the other. In at least one orientation, the three-point side can be mixed: if neither orientation allowed a mixed triple, both large sides' triples would be the three B points, forcing those three on the plane. At least one C is also on the plane because the C half-mass is 1.5, a contradiction. Choose a mixed large-pool side, put one C on that side and two on the other. These feasible roundings are independent on the three disjoint measures and realized by affine perturbation on the at most three boundary points. Each resulting half has six points, with every color count at most two, and can be refined by the two-group case of the prime proof.
- For (3,3,3,3), peel the rainbow triple using the lemma. The other nine points still have every class of size at most three, hence are feasible for three rainbow groups. Apply the three-group case of the prime proof to them. Hull separation from the peeled group is guaranteed by the strict first plane.

Undo all mergers. Note that for the terminal merged profiles with at most four colors, the existence conclusion itself is credited to [Kano–Kynčl (2015), Theorem 4](https://arxiv.org/abs/1503.06856); our distinct ingredient here is the one-sided rainbow-triple peeling lemma above.

## Prior work and what is new

Every case treated in this note is already covered by [Kano–Kynčl, Theorem 4](https://arxiv.org/abs/1503.06856) (at most d+1=4 colors, each of size at most n) together with merging: at n=4 every terminal rainbow palette has at most four classes. So four rainbow groups in R³ are **known**; the count chain may cite Kano–Kynčl directly. What this note adds is an alternative proof of the (3,3,3,3) case by the one-sided rainbow cap lemma, which was read for coherence only in the 2026-12 review.
