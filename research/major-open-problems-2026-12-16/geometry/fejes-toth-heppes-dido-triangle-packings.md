# The exact Dido floor for arbitrary translative triangle packings

**Theorem.** For \(n\) pairwise interior-disjoint translates of an arbitrary triangle \(K\), the total area of bounded components of the complement is at most
\[
 |K|\big(\lfloor n(n-3)/6\rfloor+1\big).
\tag{1}
\]
This is sharp within these triangle packings. Translations need not lie in a lattice.

This is a restricted case of Fejes Tóth–Heppes, [*Regions enclosed by convex domains* (1966), pp.413–417](https://real-j.mtak.hu/5451/1/StudScientMath_01.pdf#page=421), which allows arbitrary convex bodies and overlaps. Their original constructions for the lower bound use translates of a triangular tile on its grid, hence have disjoint interiors (small cases appear in figures 6–8). Extra unused copies can be placed far away. Their upper proof is for \(n=3,4\); we found no exact all-\(n\) upper for this packing subcase. The proof reuses the planar comparison graph from [the leading companion](fejes-toth-heppes-dido-sharp-asymptotic.md), and is a same-package scope advance, not a separate ranked result. No arbitrary overlapping triangle claim.

## 1. From packing chambers to a directed hexagonal optimization

Use \(K\) affinely equivalent to \(\operatorname{conv}(0,e_1,e_2)\) and translated so that its centroid is zero. Its difference body \(D=K-K\) has cyclic vertices \(v_0=e_1,v_1=e_2,v_2=e_2-e_1,v_3=-e_1,v_4=-e_2,v_5=e_1-e_2\). Areas in this proof can be divided throughout by \(|K|=1/2\).

As in the leading theorem, approximate the arrangement from outside by slightly inflated triangles with arbitrarily small generic site perturbations. For each fixed \(n\), take the limit so that the area of old chambers outside the enlarged closed union tends to the whole old chamber area. The exterior cycles of the cyclic blocks in the graph cover these parts. Pass to a subsequence with fixed block and exterior-cycle label data; this is possible because the number of pieces of the polygonal comparison diagram is bounded in terms of \(n\) when the gauge has three linear forms. Any edge of such a limiting cycle joins old copies that meet, so their difference lies on \(\partial D\), by interior disjointness. The limiting bend is a unique contact: on any edge of \(D\) one of the two parallel opposing support faces of a triangle is a single vertex and the other is a side, and at endpoints both contact sites are vertices. In the two-site block case the two bends converge to the same point, so that block bounds zero area. All enlarged pair overlaps tend to zero area because the original triangle interiors are disjoint.

We record an exact turn identity before taking the limit. Along a block's positively oriented exterior Jordan polygon, let \(q_i=t_i+a_i=t_{i+1}+b_i\) be the bend, \(d_i=t_{i+1}-t_i=a_i-b_i\). For nonzero rays \(a,b\), let \(S(a,b)\) be the sector area in the common triangle swept counterclockwise about the chosen interior origin from \(a\) to \(b\). Let \(\beta_i\) and \(\delta_i\) be those angular sweeps for \((a_i,b_{i-1})\) and \((a_i,b_i)\), respectively. The signed turns at the site and the bend are respectively \(\pi-\beta_i\), \(\delta_i-\pi\); the two incident rays cannot be equal because the polygon is embedded. Thus \(\sum_i(\delta_i-\beta_i)=2\pi\). Replacing the angular parameter by its sector-area cumulative parameter gives
\[
 \sum_i S(a_i,b_{i-1})=\sum_i S(a_i,b_i)-|K|.
\]
Explicitly, write either sweep as its difference of principal arguments plus an integer multiple of \(2\pi\); the differences cancel in the sum, and the net integer is one. The sector-area cumulative function gains \(|K|\) on a full turn, so the identical cancellation gives the asserted area identity.

By the comparison-cell sector argument of the linear-term companion, the part of a block interior occupied by the enlarged triangle at a site contains its earlier sector, except for a subset of total pair overlaps. The latter error tends to zero for the fixed packing. Shoelace changes the signed center area on inserting bends by \(-\frac12\sum_i\det(a_i,b_i)\). Combining these identities before passing to the limit, the normalized enclosed area assigned to a block with \(b\ge3\) exterior sites is at most
\[
 \operatorname{SA}(P)/|K|-\sum_i c(d_i)+1,\qquad
 c(d)=\big(S(a,b)+\tfrac12\det(a,b)\big)/|K|,\quad a-b=d.
\tag{2}
\]
Only \(S(a_i,b_i)\) must be continuous as bends converge: its limiting rays have opposite strict signs in a support direction of \(D\), so are not the same ray. The rescaled inflated triangle causes no change to the limit of the costs. The signed center polygon \(P\) need not be simple.

The function \(c\) is affine on every edge of \(D\). In the contact pair, one point is fixed and the other travels linearly along one side of the triangle; both the sweeping sector area (difference of consecutive triangles over that side) and determinant are affine. At cyclic successive vertices of \(D\), \(c\) alternates \(1/3,2/3\): a sweep between successive positively ordered triangle vertices gives sector \(|K|/3\) and signed half-determinant \(|K|/3\), and swapping the two gives complementary cost. Call the three alternating \(2/3\) vertices high.

Split a displacement on a side into \((1-t)v_j\) followed by \(t v_{j+1}\), \(0\le t\le1\). Its contribution to signed area increases by \(t(1-t)|K|\), because adjacent \(D\)-vertices have determinant \(1=2|K|\). This preserves the sum of directed costs when the cost at each vertex is multiplied by its segment coefficient. Angularly rearranging all these directed pieces as the boundary of their convexification can only further increase signed area. For the latter fact one can use [Böröczky–Bárány–Makai–Pach 1986, Proposition 1](https://www.renyi.hu/~pach/publications/chessboard.pdf#page=2), bounding the area of the convex hull of a closed polygon by the area of its edge-direction convexification. If the path crosses itself, first split edges at all crossing and collinear endpoints, decompose the directed path into simple cycles, and apply the proposition to each. Their convexifications add by Minkowski addition (same-direction edge lengths add, and splitting a directed edge does not change this sum). Mixed area for convex bodies is nonnegative, so their total area is at most the area of the overall convexification. Degenerate out-and-back pieces have area zero and only add segment summands. This proves the signed bound in the required generality.

## 2. Round the directed side variables without losing the floor

Let \(n_j\) denote the real total coefficient of direction \(v_j\) after splitting, with \(\sum_j n_j=b\) and \(\sum_j n_jv_j=0\). For each opposite pair let \(s_i\) be the sum of its two coefficients. The difference high minus low in each opposite pair is the same number \(k\), by the closing equations and the unique linear dependence with equal coefficients of the three high vectors. Thus \(\sum_i s_i=b\). The angularly ordered hexagon area divided by \(|K|\) is
\[
 \frac{s_1s_2+s_2s_3+s_3s_1-k^2}{2}.
\]
This is the elementary shoelace formula used in the original paper, p.416: in the cyclic order \(a,-c,b,-a,c,-b\) the formula is \(2(n_1n_2+n_3n_4+n_5n_6)+k^2\) with \(n_1-n_4=n_3-n_6=n_5-n_2=k\); substituting opposite sums gives the expression above, unchanged by switching the sign of \(k\). The weighted cost is \(b/2+k/2\). Therefore (2) is bounded above by
\[
 V= f(b)-\frac14\sum_{i=1}^3(s_i-b/3)^2-\frac12k(k+1)
                      -\sum_{\mathrm{split\ edges}} t(1-t),
 \qquad f(b)=b^2/6-b/2+1.
\tag{3}
\]
We show \(V\le\lfloor f(b)\rfloor\) for every feasible collection of side variables.

For fixed sum of the variables on a given side, the other terms in (3) are fixed. The minimum of the concave sum \(\sum t(1-t)\) on that cube slice occurs with at most one fractional \(t\), since two strictly fractional coordinates with their sum preserved can slide to a boundary point with no increase. Keep such a maximizing choice on each side. The closure columns are \(r_j=v_{j+1}-v_j\), themselves the six distinct hexagonal lattice unit vectors and related by \(r_{j+3}=-r_j\). If opposite sides both have a fractional variable, vary their two variables together preserving closure. In this direction \(k\) does not change; the change of the vector \(s\) per unit variation is \(2(e_u-e_v)\) with squared length \(8\). Thus the quadratic coefficient of (3) is \(2-8/4=0\), so one can move to an endpoint with no loss and fewer fractional sides. Repeat. At most three fractional variables remain, on nonopposite sides. If one or two remain they must be integral, since their closure columns have rank equal to their count and the relevant minors are unimodular (every pair of nonparallel columns has lattice determinant \(\pm1\), and each is primitive).

For three remaining nonparallel columns the closure has one primitive circuit with three coefficients \(\pm1\); its two feasible endpoints are integral because after fixing one endpoint variable at an integer cube bound the other two closure columns form a lattice basis. Parametrize the whole nontrivial segment on \([0,1]\), so changing the parameter from zero to one changes each of the three variables by \(+1\) or \(-1\). Absorb a negative circuit sign by replacing its column \(r_j\) with \(r_{j+3}\). The resulting three oriented directions form one of the two alternating triples of columns. Their corresponding transitions of opposite-pair classes give all three cyclic transitions once. The actual changes of \(s\) along the parameter have the same sign on all three transitions, in which case they sum to zero, or mixed signs, in which case their sum is \(\pm2(e_u-e_v)\). The actual changes in the high-minus-low count have the same sign in all three moves (opposite sides exchange high and low and reverse the sign of the variable move); hence \(k\) changes by \(+2\) or \(-2\). Formula (3) has quadratic coefficient \(3-2-0=1\) in the first case and \(3-2-2=-1\) in the second.

At any integral solution, \(k\) is integral and so \(V\le f(b)\). Moreover \(V\) is an integer: the lattice hexagon area normalized by the elementary triangle is integer by shoelace, and its cost \(b/2+k/2\) is integer since each \(s_i\equiv k\pmod 2\), so \(b\equiv k\pmod 2\). Thus integral solutions have \(V\le\lfloor f(b)\rfloor\). The convex circuit case is bounded by its endpoints. In the concave coefficient-\(-1\) case, the polynomial is the chord between its two integer endpoint values plus \(t(1-t)\). If those values differ, they differ by at least one and the maximum is an endpoint. If equal, since the two integer \(k\)'s differ by two, at least one has \(k(k+1)/2\ge1\). The common endpoint value is then at most \(f(b)-1\) by (3), and the interior gain is at most \(1/4\). As the fractional part of \(f(b)\) is either zero or \(2/3\), \(f(b)-3/4<\lfloor f(b)\rfloor\). This completes the rounding bound even though the extremizing arrangements need not be lattice configurations.

## 3. Combine all blocks

For the exterior counts \(b_B\ge3\) of nonzero-area blocks, \(\sum_B (b_B-1)\le n-1\) by the planar block budget. Also \(f(a+b-1)\ge f(a)+f(b)\) for \(a,b\ge3\), with difference \(((a-1)(b-1)-2)/3\). The floors retain this inequality, and \(f\) is increasing for \(b\ge3\). Thus the sum of the block upper bounds is at most \(\lfloor f(n)\rfloor\), exactly (1). The cases with no cyclic blocks and the cases \(n\le2\) have zero enclosed area. The old triangular-grid examples give equality, as described above.
