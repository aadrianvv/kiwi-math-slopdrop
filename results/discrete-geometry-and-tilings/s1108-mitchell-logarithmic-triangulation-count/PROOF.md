# A polygon with exactly \(k\) triangulations needs only logarithmically many vertices

Let \(N(k)\) be the minimum number of vertices of a simple polygon having exactly \(k\) straight-line triangulations by its own vertices. For every integer \(k\geq1\),
\[
  2+\log_4 k\ \leq\ N(k)\ \leq\
  2\lfloor\log_2(k+1)\rfloor+\operatorname{popcount}(k+1).
\]
Here \(\operatorname{popcount}\) is the number of ones in binary notation. In particular \(N(k)=\Theta(\log(k+1))\), even if the upper-bound polygons must be star-shaped, have rational vertices, and have no three collinear vertices. The exact minimum rather than its order is not determined.

**Source and prior.** [Joseph S. B. Mitchell, Dagstuhl Seminar 17171 (2017), §4.5, p. 123](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume07/issue04/17171/DagRep.7.4.107/DagRep.7.4.107.pdf#page=17) defines \(N(k)\), asks for it, and already notes that existence is known; his separate unique-triangulation algorithm question is not addressed here. [Morteza Saghafian, Romanian Master of Mathematics 2019, Problem 4](https://rmms.lbi.ro/rmm2019/pr2/RMM2019-Day2-English.pdf#page=1) poses the existence result, and the [organizers' shortlist solution, G1, p. 2](https://imomath.com/srb/zadaci/2019_rmm_extralist.pdf#page=15) uses two vertices seeing a concave chain and needs \(k+2\) vertices. The additive branch of the construction below is the same sort of chain. The new ingredient is the optional extra vertex that realizes \(F\mapsto2F+1\) while retaining the uniquely triangulable comparison subpolygon, making the growth uniform over every binary word. Searches using the exact Dagstuhl and RMM wording located no matching logarithmic construction.

## 1. A fixed visibility geometry

We give auxiliary coordinates \((u,v)\) for all finite vertices except an apex \(A\). Place \(C=(0,10)\) and the main vertices \(B_i=(u_i,f(u_i))\), where \(f(u)=2-u^2\) and \(0<u_1<\cdots<u_m<1\). Between \(B_i\) and \(B_{i+1}\) in the \(u\)-order, we may include one optional point \(Y_i\). Put it sufficiently close to \(B_i\) in horizontal coordinate, at positive height strictly below the line \(CB_i\) and below the graph of \(f\). Such choices form an open set. The actual polygon has the vertex \(A=(0,0)\), followed by the images of \(C,B_1,[Y_1],B_2,\ldots,B_m\) in order under
\[
  (u,v)\longmapsto (u/v,\,1/v).
\]
All finite-coordinate vertices have \(v>0\). The consecutive rays from \(A\) have distinct ordered horizontal/vertical ratio \(u\), so the fan triangles from \(A\) between successive vertices have disjoint interiors and form a simple star-shaped polygon. Below, vertex names denote their images when speaking about this polygon.

For two vertices other than \(A\), their chord belongs to the polygon exactly when its auxiliary-coordinate segment lies on or above the intervening chain. Indeed, the inverse projective map takes the part of the fan with positive actual vertical coordinate to the vertical epigraph of the piecewise-linear chain. It maps segments joining these vertices to segments since all denominators have the same positive sign. It suffices to check the intervening vertices. Also, every ray chord from \(A\) to a vertex is in the polygon.

The slopes \(\sigma_i=(f(u_i)-10)/u_i=-8/u_i-u_i\) of the lines \(CB_i\) strictly increase on \(0<u_i<1\). Every earlier chain point before \(B_i\) therefore lies strictly below \(CB_i\), including each \(Y_j\) because its slope from \(C\) is less than \(\sigma_j\). Hence \(C B_i\) is visible for every \(i\). But \(C Y_i\) is blocked by \(B_i\), since \(Y_i\) is below the line through \(C,B_i\). If a chord between two chain vertices other than \(C\) has any intervening main vertex, that vertex blocks it: the endpoints are on or below the strictly concave graph of \(f\), and the intervening main vertex is on the graph. Finally, the chord \(B_i B_{i+1}\) is visible even with \(Y_i\) present: its line is strictly above \(CB_i\) at the intermediate horizontal coordinate, as the two lines agree at \(B_i\) and \(B_{i+1}\) is strictly above \(CB_i\).

There is no degeneracy issue. \(C\) and the main points already have no collinear triple by strict concavity and the strictly increasing slopes. The optional heights may be chosen rationally off all remaining triple-collinearity loci, within their strict open constraints. Including \(A\) creates no collinear triple because of the distinct ray parameters. For an explicit polynomial-size rational grid, let \(L=m+1\), take \(u_i=i/L\), give \(Y_i\) horizontal coordinate \((i+1/100)/L\), and choose its height in \([f(u_i)-1/2,f(u_i)-1/4]\) on the grid of step \(1/(100L^2)\). The line from \(C\) through \(B_i\) loses less than \(9/100\) in height over this short offset, so every grid candidate is positive and satisfies the strict bounds. There are at least \(25L^2\) candidates, more than the number of pairs of other points, and each pair of already chosen or fixed points forbids at most one candidate. Choosing in order, while including all main points in the fixed set, avoids all collinear triples. The actual rational coordinates then have \(O(\log(m+1))\) bits per numerator and denominator.

## 2. Two extensions

At any prefix ending at a main vertex \(B\), besides the full polygon with apex \(A\), consider the finite-side subpolygon bounded by the chain from \(C\) to \(B\) and the chord \(BC\). Regard it as having one empty triangulation at the initial prefix, when that chord is a boundary edge. Inductively this finite-side subpolygon has exactly one triangulation. Let \(F\) count the triangulations of the full polygon at that prefix.

Write \(X\) for the next main vertex, and extend either directly from \(B\) to \(X\) or through an optional \(Y\) in between. In the new finite-side subpolygon, \(BC\) is forced if it is an interior diagonal: a crossing diagonal would have to join a new vertex to an older chain vertex strictly between \(C,B\), and every such chord is blocked by \(B\). The new piece cut off by \(BC\) is triangle \(CBX\) or quadrilateral \(CBYX\). In the quadrilateral \(BX\) is a valid diagonal (its chart segment is above \(Y\) and below \(CX\) except at \(X\)), and \(CY\) is blocked by \(B\). Thus the new piece has exactly one triangulation, preserving the induction.

Now split the triangulations of the full extended polygon according to whether they use its old base \(AB\). If used, the extension across \(AB\) gives one choice for the triangle \(ABX\), or two choices for \(ABYX\): in the latter both \(AY\) and \(BX\) are valid diagonals. Thus the number in this branch is \(F\) or \(2F\), respectively. If \(AB\) is not used, at least one triangulation diagonal crosses it, since an otherwise noncrossing interior diagonal could be added to the maximal noncrossing set. The only possible crossing diagonal is \(CX\). All others are excluded either by the blockage at \(B\) for chords reaching earlier finite vertices other than \(C\), or by invisibility of \(CY\). The visible diagonal \(CX\) really crosses \(AB\), because \(B\) is strictly below \(CX\) in the chart. It divides the polygon into the triangle \(ACX\) and the uniquely triangulable new finite-side subpolygon. The missing-base branch thus contributes exactly one in either extension. These are precisely the two operations
\[
    F\longmapsto F+1\quad\text{(one new vertex)},\qquad
    F\longmapsto 2F+1\quad\text{(two new vertices)}.
\]

## 3. Binary encoding and the lower bound

Start with triangle \(ACB_1\) and write \(H=F+1\), initially \(2\). The operations become increment and doubling. Read the binary digits of \(k+1\) from left to right. The first two digits are \(10\) or \(11\), obtained from \(2\) with zero or one increment. For each later digit double, then increment if that digit is \(1\). Thus there are \(\lfloor\log_2(k+1)\rfloor-1\) doublings and \(\operatorname{popcount}(k+1)-1\) increments, which proves the stated upper bound.

For the other direction, a noncrossing set of diagonals in any simple \(n\)-gon is still noncrossing in a convex \(n\)-gon with the same cyclically labelled vertices: alternating endpoints on a Jordan curve cannot be joined by disjoint interior diagonals. Hence the triangulations inject into the \(C_{n-2}\leq4^{n-2}\) convex-polygon triangulations, which gives the lower bound.

A separate integer replay implements the exact chart grid and an ordinary visible-diagonal interval dynamic program, not the two recurrences being tested. It gives the target counts for \(k=1,\ldots,500\), as well as \(123456789012345678901234567890\), \(2^{100}\) and \(2^{257}-1\). For \(k=1,2,3,4,5,6,7,8,13,37,100,500\) the constructed vertex counts are \(3,4,5,6,6,7,7,8,9,13,16,23\), respectively.
