# Sharp three-dimensional complexity of equiprojective polyhedra

**Theorem.** Let \(P\) be a \(k\)-equiprojective three-dimensional polytope: every projection along a line not parallel to a facet has a \(k\)-gon as shadow. Let \(m\) be the number of unoriented edge directions of \(P\), and \(g\) the number with full aggregated cone. Then \(k=m+g\), and
\[
 f_0(P)\le 2+\binom m2+\binom g2,\qquad
 f_2(P)\le \binom m2+\binom g2,\qquad
 f_1(P)\le 2\!\left(\binom m2+\binom g2\right).
\tag{1}
\]
For all sufficiently large integer \(k\) there are rational \(k\)-equiprojective examples simultaneously attaining
\[
 f_0(P)=\tfrac12 k^2-O(k^{3/2}),\quad
 f_2(P)=\tfrac12 k^2-O(k^{3/2}),\quad
 f_1(P)=k^2-O(k^{3/2}).
\tag{2}
\]
In particular the leading constants \(1/2,1/2,1\) are exact for maximum vertices, facets and edges, respectively. We do not claim exact lower-order terms, a classification of maxima at fixed \(k\), or a classification of all equiprojective polytopes.

The input is Buffière–Pournin, [*Many equiprojective polytopes*, Theorems 1.3, 1.4 and 4.2](https://arxiv.org/html/2307.11366v2), who characterize aggregated cones and establish equiprojectivity for Minkowski sums of polygons with no shared edge direction. Their Theorem 1.1 concerns the **number of combinatorial types**, not the numbers of faces of an individual equiprojective polytope. Hasan–Lubiw [2008](https://doi.org/10.1016/j.comgeo.2007.05.002) give a recognition characterization, and Cousaert [arXiv:2601.13095](https://arxiv.org/abs/2601.13095) extends the setup to higher dimension. Focused searches found no matching sharp face-count statement. This is a companion to the two separate Buffière–Pournin decomposability answers, not a solution of Shephard’s full 1968 question.

## 1. Count on the normal sphere

For an edge direction \(e\), the two-dimensional normal cones of the actual edges parallel to \(e\) have union \(C_e\subset e^\perp\). On the sphere these are finitely many closed arcs on one great circle. By Buffière–Pournin's criterion, either \(C_e=e^\perp\), or its relative interior has the antipodal complement property: off the arc endpoints exactly one point of each antipodal pair is in \(C_e\), and at an endpoint both points belong and exactly one incident arc is selected at each. The latter statement follows also directly from closedness, the displayed complement condition in Theorem 1.3, and the fact that the arcs are nondegenerate. For a generic projection along \(v\), the line \(e^\perp\cap v^\perp\) therefore supplies two shadow edge normals in the full case and one in the other case. This proves \(k=m+g\).

Take the arrangement of the full great circles supporting all \(C_e\), whether the aggregated cone is full or not. In each arrangement intersection pair \(p,-p\), let \(r\ge2\) be the number of circles through this pair, \(g_p\) the number that are full, and \(s\) the number of the two poles occupied by the actual normal graph. The normal graph is the spherical 1-skeleton of the normal fan of \(P\); its 2-cells are the vertex cones. Add dummy degree-two vertices at arrangement intersections in wall interiors (which have zero contribution below). At the pair \(p,-p\), a full circle contributes four incidences and a nonfull circle two incidences to the total degrees. In the latter case the two are at one pole if its selected arc runs through there, or split \(1+1\) if the pair consists of endpoints. In particular \(s\ge1\), and \(s=2\) when \(g_p>0\).

By Euler and handshaking the contribution to \(f_0(P)-2\) at this pair is the sum of \(\deg/2-1\) over occupied poles. It equals \(r+g_p-s\), bounded by \(\binom r2+\binom{g_p}2\): for \(g_p=0\) use \(r-1\le\binom r2\), and otherwise add \(g_p-1\le\binom{g_p}2\) to the same bound. Summing allocates every pair of distinct great circles exactly once and likewise every pair of full circles. This proves the \(f_0\) bound.

A true vertex of the spherical graph is a facet normal of \(P\). If \(r\ge3\), each antipodal pair contributes at most \(2\le\binom r2\) such vertices. If \(r=2\), any facet at either pole can only have the two corresponding edge directions and thus must be a parallelogram: for a planar convex polygon with only two distinct unoriented edge directions, closure and distinct consecutive supporting lines force both orientations of both directions. Both arcs therefore run through that pole. At most one pole has this property unless \(g_p=2\), giving in every case at most \(\binom r2+\binom{g_p}2\) true vertices. This proves the \(f_2\) bound, and Euler gives the \(f_1\) bound. Since \(m+g=k\), the binomial sum in (1) never exceeds \(\binom k2\).

## 2. An asymptotically sharp construction

Write \(k=m_1+\cdots+m_b\), where \(b=\lfloor\sqrt k\rfloor\) and the integer \(m_i\) differ by at most one; for large \(k\) they are all at least three. Let \(x\) be one common coordinate axis. Choose rational distinct planes \(L_i\) containing that axis and represented by coordinates \((x,y_i)\) along the common \(x\)-axis and independent unit-free transverse vectors \(w_i\) in its orthogonal plane (each pair \(w_i,w_j\) is independent). Within \(L_i\), take a convex \(m_i\)-gon \(T_i\) whose left boundary is one straight edge between its unique extreme \(y_i\)-vertices and whose right boundary is a strictly concave piecewise-affine chain of all other edges. The \(y_i\) coordinates of its right-chain vertices are distinct, so no edge is parallel to the common axis. Each polygon edge has a direction \((\beta,w_i)\) with slope \(\beta=\Delta x/\Delta y_i\); generic strictly ordered right-chain slopes can be chosen distinct from the left slope as well.

Choose rational slopes generically so that no triple of edge directions not all from one polygon is coplanar. Two nonparallel edges of one polygon span its plane, which contains no edge direction from any other polygon. For three different polygons, the determinant is affine in the chosen slopes and changes nontrivially under a small simultaneous shift of slopes in just one polygon (the coefficient is the nonzero determinant of the other two transverse vectors). There are only finitely many such exclusions. Also, no edge from a different polygon is perpendicular to the normal of \(L_i\), again because no such edge lies in \(L_i\). These observations ensure that generic cross-group wall intersections do not coincide with polygon endpoint rays or with one another.

Set \(P=\sum_i T_i\). It has dimension three and is \(k\)-equiprojective: each polygon edge direction is unique to that polygon, is represented by a semicircle of exposed edge normals, and this semicircle remains exactly its aggregate after summing. Indeed in its open subarcs avoiding the finitely many other direction planes, every other summand contributes only a vertex; conversely a sum face of dimension one can have only summand edges parallel to it. This also follows from Buffière–Pournin §4. The normal graph of the sum consists of the endpoint pair of each polygon, with degree \(m_i\) at both ends, plus the transverse crossings of two semicircles from different polygons, with degree four. Thus the \(b\) endpoint pairs contribute \(\sum_i(m_i-2)\) to the Euler weight from §1.

For a fixed pair \(i,j\), their sum has *exactly* \(m_i m_j\) vertices. A functional with common-axis coefficient \(1\) exposes any prescribed vertex of \(T_i\) for some coefficient along its transverse coordinate, since every vertex belongs to the strictly concave right chain (including the two endpoints). The same holds for \(T_j\). Because \(x,w_i,w_j\) are independent, the two transverse coefficients are freely and independently assignable along with the common fixed coefficient. Thus every sum of a vertex of \(T_i\) with a vertex of \(T_j\) is exposed, and all the sums are distinct because the two transverse coordinates recover the respective vertices individually. There are no further vertices of a Minkowski sum. If \(c_{ij}\) is the number of degree-four crossings in the two-polygon fan, Euler gives
\[
 m_i m_j=2+(m_i-2)+(m_j-2)+c_{ij},
 \qquad c_{ij}=m_i m_j-m_i-m_j+2.
\]
The full sum keeps exactly these same pairwise crossings, by the genericity exclusions. Thus, with \(C=\sum_{i<j} c_{ij}\), one has \(f_0(P)=2+\sum_i(m_i-2)+C,\ f_2(P)=2b+C\), and \(f_1(P)=f_0(P)+f_2(P)-2\). Finally
\[
 C=\frac{k^2-\sum_i m_i^2}{2}-(b-1)k+b(b-1)
   =\tfrac12 k^2-O(k^{3/2}),
\]
and (2) follows. All choices can be made rational.
