# The Melzak shortest-edge inequality for prismatoids

**Theorem.** Let \(P=\operatorname{conv}((C,0)\cup(D,h))\subset\mathbb R^3\) with \(h>0\), where \(C,D\) are compact convex planar polygons with nonempty interiors. The same conclusion holds for pyramids (one base is a point and the other a polygon). With \(V\) the volume and \(L\) the sum of the lengths of the distinct geometric edges of \(P\),
\[
                   \frac{V}{L^3}\ \le\ \frac{1}{972\sqrt3}.
\]
Equality holds exactly for the right equilateral triangular prism with height equal to the base side. In particular the sharp \(L\) at \(V=1\) over this class is \(2^{2/3}3^{11/6}\).

This proves the sharp [Melzak problem (13), *Problems connected with convexity* (1965), p. 567](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/problems_connected_with_convexity.pdf#page=3) over polyhedra whose vertices all lie on two parallel polygonal base facets, not merely the congruent-base prism case. It does **not** resolve the conjecture for arbitrary convex polyhedra, general minimizer existence, or the separate 1968 fixed-combinatorial-type attainment problem. Berger's 2002 prism and pyramid results are credited from [Valfells (2023), §1.1](https://arxiv.org/pdf/2304.10017#page=1) (and the all-prism scope is explicit in [Scott's thesis, Theorem 1.16](https://repository.rice.edu/server/api/core/bitstreams/6097cd88-f47a-48c4-8265-9fd8cfcb5e9a/content#page=19)); the extension here is to arbitrarily unrelated polygonal bases. A section degenerating to a **segment** is not asserted: its planar Minkowski perimeter counts its length twice whereas its edge length is counted once. Targeted exact prismatoid/parallel-base searches found no match beyond the distinct prism case.

## 1. The common normal fan controls both the edges and the slices

Let \(U\subset S^1\) be the union of the edge-normal sets of \(C,D\), of cardinality \(N\). A point base contributes no edge normals. On each cyclic open gap of \(U\), the exposed base vertices \(c_j,d_j\) are fixed and unique. They determine a lateral edge of \(P\): add a vertical coefficient to this horizontal normal so both support values at height 0 and \(h\) coincide, yielding exactly the segment between the two vertices as exposed face. Conversely every lateral edge has an exposing functional; its horizontal normal is nonzero and exposes just those two separate base vertices, so belongs to one of the gaps. Each pair appears in only one gap: the intersection of open normal cones on the circle at a pair of polygon vertices is connected if nonempty, since each is an arc of length less than \(\pi\) and one can cut the circle outside their union; a point base places no restriction. Consecutive gaps change at least one vertex. Thus there are exactly \(N\) lateral edges, and their horizontal displacement vectors are \(c_j-d_j\).

Write \(p,q\) for the base perimeters (use 0 for a point). Each sequence of exposed vertices traverses the full base perimeter once, with repeated vertices contributing zero. Hence
\[
 |p-q|\le\sum_j |(c_{j+1}-d_{j+1})-(c_j-d_j)|
             \le 2\sum_j |c_j-d_j|.
\]
The triangle inequality on vectors \((h,|c_j-d_j|)\in\mathbb R^2\) now shows
\[
                  L\ge p+q+\sqrt{(Nh)^2+(p-q)^2/4}.                 \tag{1}
\]

At relative height \(t\), the section of \(P\) is the Minkowski polygon \((1-t)C+tD\). For \(0<t<1\), its edge-normal set is exactly \(U\), since support faces add and positive edge lengths cannot cancel; its perimeter is \((1-t)p+tq\), by the same exposed edge increments (or additivity of planar perimeter). For an \(N\)-gon of perimeter \(P_0\), use area bound \(\kappa_N P_0^2\), with
\[
        \kappa_3=1/(12\sqrt3),\qquad\kappa_4=1/16,\qquad
        \kappa_N=1/(4\pi)\quad (N\ge5).
\]
These are the equilateral-triangle inequality, the quadrilateral inequality, and the planar isoperimetric inequality respectively. For the middle inequality, for cyclic side lengths \(a,b,c,d\), splitting at either diagonal bounds area by \((ab+cd)/2\) and \((ad+bc)/2\); their average is \((a+c)(b+d)/4\le P_0^2/16\). Integration gives
\[
         V\le \frac{h\kappa_N}{3}(p^2+pq+q^2)
           = \frac{h\kappa_N(p+q)^2}{12}(3+\delta^2),\qquad
                   \delta=\frac{|p-q|}{p+q}.                        \tag{2}
\]

## 2. The imbalance cannot offset the lateral cost

We claim for \(0\le a\le1\) and \(x,y\ge0\) with \(x+\sqrt{y^2+ax^2/4}\le1\) that
\[
                  (3+a)x^2y\le 4/9,                                 \tag{3}
\]
with equality only if \(a=0,\ x=2/3,\ y=1/3\). Here is an exact maximization. When \(x,y>0\), put \(b=\sqrt{(y/x)^2+a/4}\). Then the left side is at most \((3+a)\sqrt{b^2-a/4}/(1+b)^3\). For fixed \(a\), its maximum occurs at
\[
                      b=\frac{1+\sqrt{1+6a}}4
\]
by differentiation; it vanishes at the lower endpoint \(b=\sqrt a/2\) and at infinity. For the maximized value, the derivative of its logarithm with respect to \(a\) has sign
\[
  8(b^2-a/4)-(3+a)=4b-3,
\]
using \(2b^2-b=3a/4\). Thus over \(a\in[0,1]\) the maximum is at an endpoint, and there is no interior maximizer. At \(a=0\) its value is \(4/9\). At \(a=1\), the comparison to \(4/9\) is equivalent to \((1+b)^6>81(b^2-1/4)\); reducing powers by \(b^2=b/2+3/8\) gives the positive difference \((2597-1876b)/512\), since \(b<1\). This proves (3) with the equality statement, including the zero-variable cases trivially.

In (1)–(2) take \(a=\delta^2,\ x=(p+q)/L,\ y=Nh/L\). By (3),
\[
                       V/L^3\le\kappa_N/(27N).
\]
For \(N=3\) this is \(1/(972\sqrt3)\). For \(N=4\) it is \(1/1728<1/(972\sqrt3)\), and for \(N\ge5\) it is at most \(1/(540\pi)<1/(972\sqrt3)\). At equality \(N=3\), the perimeters must be equal by (3). Equality in (1) then means every lateral horizontal displacement is zero, so the bases coincide by vertical translation and the prism is right; (2) forces its triangle equilateral. Finally \(x=2/3\) forces the height to equal the side, and the resulting prism attains the value. A point base has \(\delta=1\), so its inequality is strict by (3).
