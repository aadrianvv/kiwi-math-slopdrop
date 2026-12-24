# A tetrahedron also defeats the homothetic rectangular-orthoplex bound

**Source and scope.** [Lassak–Szarek, *Banach–Mazur distance and related methods of comparing convex bodies*, §7.4, Problem 30, printed p. 52](https://arxiv.org/pdf/2611.21947#page=52) asks if every \(d\)-dimensional convex body fits between homothetic rectangular orthoplexes of positive ratio at most \(d\). Their rectangular orthoplexes are translates of polars of origin-centered rectangular boxes, equivalently the convex hulls of the endpoints of \(d\) positive-length mutually perpendicular centrally intersecting axis pairs. This is the stated follow-on to their Problem 29, attributed there to Makeev (1996); the argument below is for Problem 30 itself and does not formally polarize the rectangular-box counterexample. The centers of the two orthoplexes can be different.

**Theorem.** For all sufficiently small \(\varepsilon>0\), let \(S_\varepsilon=D_\varepsilon S\), where
\[
 D_\varepsilon=\operatorname{diag}(1,\varepsilon,\varepsilon^2),\qquad
 S=\operatorname{conv}\{v_0,v_A,v_B,v_C\},\qquad
 (v_0,v_A,v_B,v_C)=((1,0,0),(0,0,0),(0,2,1),(0,-1,0)).
\]
The least ratio of homothetic rectangular orthoplexes \(P_-\subset S_\varepsilon\subset P_+\) is strictly greater than \(3\).

## 1. The facet-centroid condition at equality

For any \(d\)-simplex and any centrally symmetric body \(Q=-Q\), suppose \(o+Q\subset S\subset c+\lambda Q\). Let \(\ell_m\) and \(b_m\) be the barycentric coordinates and their gradients, and set \(h_m=h_Q(b_m)\). The inner containment gives \(\ell_m(o)\ge h_m\), and the outer one gives \(\ell_m(c)+\lambda h_m\ge1\) by testing the corresponding vertex \(v_m\). Summing, \(\sum_m h_m\le1\) and \(\lambda\sum_m h_m\ge d\), so \(\lambda\ge d\). At equality all displayed inequalities are equalities, whence \(c+d o=\sum_m v_m\) by applying the barycentric affine functions. The vector \((v_m-c)/d\) belongs to \(Q\); reflecting gives
\[
 o-\frac{v_m-c}{d}=\frac{\sum_{i\ne m}v_i}{d}\ \in\ o+Q .
\]
Thus each facet centroid lies in the inner orthoplex. This is the necessary direction of [Lassak–Szarek, Proposition 5, printed p. 47](https://arxiv.org/pdf/2611.21947#page=47), with the translations made explicit.

## 2. Orthogonality under a two-scale squeeze

Suppose there is a sequence \(\varepsilon\downarrow0\) with equality sandwiches. Pull back the inner orthoplexes to \(S\), writing them as convex hulls of \(c_\varepsilon\pm a_{i,\varepsilon}\), \(1\le i\le3\). Their centers and half-axis vectors stay bounded since the vertices lie in \(S\). Each contains the tetrahedron of the four facet centroids of \(S\), so its volume, \(2^3|\det(a_{1,\varepsilon},a_{2,\varepsilon},a_{3,\varepsilon})|/3!\), is bounded below strictly. Pass to a convergent subsequence. The limiting vectors are linearly independent, and the limiting orthoplex \(P\) still contains the four facet centroids. Write \(a_{i,\varepsilon}=(x_{i,\varepsilon},y_{i,\varepsilon},z_{i,\varepsilon})\). For \(i\ne j\) the physical orthogonality is
\[
 x_{i,\varepsilon}x_{j,\varepsilon}
 +\varepsilon^2 y_{i,\varepsilon}y_{j,\varepsilon}
 +\varepsilon^4 z_{i,\varepsilon}z_{j,\varepsilon}=0.
\]
Exactly one limiting vector has nonzero \(x\)-coordinate, because all limiting cross-products of the \(x\)-coordinates vanish and the vectors span. Label it \(a_1\). Pairing against it shows \(x_{2,\varepsilon},x_{3,\varepsilon}=O(\varepsilon^2)\). Dividing the other pairing by \(\varepsilon^2\) then gives \(y_2 y_3=0\) in the limit. Relabel the last two vectors so \(y_2\ne0\) and \(a_3\) is vertical, i.e. parallel to the \(z\)-axis; both assertions use independence.

Denote by \(g_j\) the centroid of the facet opposite \(v_j\). The unique \(P\)-vertex of smallest \(x\)-coordinate is one tip of axis 1; since \(g_0\in P\) has \(x=0\), that tip is \(g_0\). Let \(a>0\) be the center's \(x\)-coordinate; the other tip has \(x=2a\). Between each tip and \(x=a\), the slices are precisely the affine interpolates of that tip with the central parallelogram \(P\cap\{x=a\}\). The other three centroids all have \(x=1/3\). If \(1/3<a\), their barycentric coordinates at the three base vertices would each be positive, due to the positive weight of \(g_0\) in the slice, which contradicts their incidence to the side facets. If \(a<1/3<2a\), the positive weight of the right tip forces that tip to lie on all three side facets, hence at \(v_0\). This would give \(2a=1\), a contradiction to \(a<1/3\). If \(1/3\ge2a\) with \(a<1/3\), there cannot even be three distinct points on that slice. Consequently \(a=1/3\).

## 3. Geometry of the limiting slice and strict obstruction

In the plane \(x=1/3\), identify the triangular slice of \(S\) with
\(\Delta=\{(Y,Z):Y,Z\ge0,\ Y+Z\le1\}\) by taking
\((y,z)=\frac23(2Y-Z,Y)\).
The three \(g_A,g_B,g_C\) become the side midpoints of \(\Delta\). The parallelogram cut out by \(P\) lies in \(\Delta\) and contains all three midpoints. One of its diagonals maps from the vertical axis, so its direction in \(\Delta\) has slope \(2\).

We classify the possible parallelograms for this direction. If one contains a vertex of \(\Delta\), that point is its vertex; its two incident edges must run to or beyond the midpoints of the incident triangle sides, because the parallelogram contains both midpoints. The opposite parallelogram vertex stays in \(\Delta\) only if both edges stop at those midpoints. Its diagonals are then a triangle median and a direction parallel to the opposite side, none of slope \(2\). Otherwise each of the four parallelogram vertices meets at most one triangle side. If each side meets just one vertex, three vertices are the three midpoints and the fourth, determined by the parallelogram relation, is a triangle vertex, already ruled out. Thus one side contains two adjacent vertices; the other two vertices are the midpoints of the other sides, forming the opposite parallel edge. If the double side is \(Z=0\), the vertices are
\[
 (s,0),\quad(s+1/2,0),\quad(0,1/2),\quad(1/2,1/2),
 \qquad 0\le s\le1/2.
\]
Their positive-slope diagonal has slope \((1/2)/(1/2-s)\), so \(s=1/4\). The \(Y=0\) double-side case swaps coordinates, giving no slope \(2\), since in the \(Z=0\) case the positive slope is at least \(1\). For a \(Y+Z=1\) double side the two vertices there are \((s,1-s),(s+1/2,1/2-s)\) and the other two are \((0,1/2),(1/2,0)\). The diagonals have nonpositive slopes or are vertical, again excluding slope \(2\). This proves the claimed unique configuration.

In this unique parallelogram, \(g_A,g_B\) are adjacent vertices, each the only parallelogram vertex on its side facet. They are also each the only \(P\)-vertex on the respective facet: \(g_0\) belongs to neither side facet, and the right tip \(2c-g_0\) has barycentric coordinates \((2/3,1/6,1/6,0)\) in order \(0,A,B,C\). Indeed the normalized parallelogram center is \((3/8,1/4)\), which gives barycentric coordinates \((1/3,1/4,1/4,1/6)\) for \(c\).

These are strict incidence gaps: for each of the three facets opposite \(0,A,B\), every limiting vertex except its one specified centroid lies strictly off the facet. Therefore for every sufficiently late element of our hypothetical sequence there is at most one pulled-back vertex on each of these three facets. The corresponding centroid belongs to the orthoplex, and a convex combination on a supporting facet can use only vertices on that facet. Hence each of \(g_0,g_A,g_B\) is an exact vertex of the pulled-back orthoplex. They lie on three different axes: \(g_0\) labels the first tip, and the distinct adjacent vertices \(g_A,g_B\) label the second and third axes of its limiting parallelogram.

But \(g_0=(0,1/3,1/3),\,g_A=(1/3,1/3,1/3),\,g_B=(1/3,-1/3,0)\). Their physical images under \(D_\varepsilon\) form a right triangle at \(D_\varepsilon g_A\) for every \(\varepsilon\). By contrast, for three vertices \(p_0,p_A,p_B\) on different axes of a rectangular orthoplex with center \(m\), orthogonality gives \((p_0-p_A)\cdot(p_B-p_A)=|p_A-m|^2>0\). This contradiction excludes equality sandwiches for every sufficiently small \(\varepsilon\).

Finally the least ratio for a fixed \(S_\varepsilon\) is attained: in a sequence with bounded ratios the inner centers and vertices stay bounded and the outer centers stay bounded by outer containment of any one fixed point. Pass to a subsequence of all centers, ratios and orthogonal half-axes. The containments pass to the limit, and the outer limit contains a full-dimensional simplex, so no half-axis can vanish. Consequently the failure of ratio \(3\) is a strict gap.