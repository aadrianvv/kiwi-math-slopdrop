# The exact eventual minimum number of edge directions of a three-dimensional polytope

Let \(f_3(n)\) be the least possible number of unoriented edge directions (parallel classes of edges) of a full-dimensional convex 3-polytope with exactly \(n\) vertices. Write \(V(D)=D(D-1)+2\) and let \(D\) be the least integer with \(n\leq V(D)\). For every \(n\geq275\), we have
\[
 f_3(n)=
 \begin{cases}
     D+1,& n=V(D)-1\text{ or }V(D)-3,\\
     D,&\text{otherwise}.
 \end{cases}
\]
In fact the largest odd vertex count of a 3-polytope with exactly \(D\) edge directions is \(V(D)-5=D^2-D-3\) for every \(D\geq5\). The two forbidden near-maximal odd counts and the constructive integer intervals below concern actual vertices, not only the number of chambers in a zonotopal refinement.

[Onn–Pinchasi, *A note on the minimum number of edge-directions of a convex polytope*, JCTA 107 (2004), 147–151](https://www.sciencedirect.com/science/article/pii/S0097316504000470) study this minimization for a prescribed number \(n\) of vertices and give its fixed-dimension asymptotic order. The basic normal-fan refinement by the zonotope of the edge directions is classical; see also [Onn's 2006 slides, pp. 57–60](https://people.inf.ethz.ch/fukudak/conf/fim06/pres/Onn/cip.pdf#page=57). The new issue is the chamber collapse required to realize a particular vertex count, and the sharp parity exception to simply inverting the generic chamber bound. Searches by title, authors, exact vertex counts, and odd edge-direction extrema located no matching formula. The publisher abstract fixes the intended minimum; the [author-listed manuscript](https://drive.google.com/file/d/1GyG5ZkK6DYrcf6GF23Z7aW_jcxvXD2oY/view?usp=sharing) did not yield accessible full text in this check, so no additional explicitly numbered question from that paper is asserted.

## 1. Arrangement chambers and the first two parity obstructions

Take one representative vector for each of the \(D\) actual edge directions \(E\) of the polytope \(P\). The planes \(H_e=e^\perp\), \(e\in E\), meet the unit sphere in distinct great circles. A vector not on any circle exposes a unique vertex of \(P\), since a positive-dimensional maximizing face would have an edge perpendicular to the vector. This vertex is constant on each open chamber. Every vertex label occurs, because its normal cone has nonempty interior. The interiors of normal cones are convex, so any two chambers with the same label can be joined in that cone by a path crossing facets and avoiding circle intersection points. Thus the number of vertices is exactly the number of components of the chamber adjacency graph retaining only those adjacencies across which the label does not change.

Let \(L\) run over the two-dimensional spans of pairs of directions, with \(k_L\) directions in \(L\). The two antipodal intersections corresponding to \(L^\perp\) each have degree \(2k_L\) in the great-circle graph. As each pair of directions occurs once in such a span, Euler's formula gives the even chamber count
\[
 R(E)=2+2\sum_L(k_L-1)
     =V(D)-\sum_L(k_L-1)(k_L-2).
 \tag{1}
\]
The rightmost sum is the arrangement deficit. A nonzero deficit is even; if it is \(2\), there is exactly one span containing three directions, all other spans containing two.

Across a facet in \(H_e\), moving from \(\langle u,e\rangle<0\) to \(>0\), the label difference is \(\lambda e\) with \(\lambda\geq0\). Indeed the two maximizing linear forms agree on that facet, and convexity gives the sign. Call a facet missing if \(\lambda=0\). At an intersection of \(H_e,H_f\) with no third plane present, the four labels return to their starting value around the four chambers. Their changes are multiples of \(e,f,-e,-f\), so independence of \(e,f\) forces the two coefficients for \(e\) on either side of the intersection along \(H_e\) to be the same. Because \(e\) is an actual edge direction, some facet of \(H_e\) has \(\lambda>0\): the relative interior of the normal cone of an edge parallel to \(e\) has dimension two, and contains a point not on any other plane.

If the arrangement deficit is \(0\), this propagation goes all the way around every great circle. No facet is missing, so the vertex count is \(V(D)\), even. If the deficit is \(2\), a missing facet can only lie on the circle of one of the directions in the unique three-direction span. For such a circle the coefficient is constant on each of the two open semicircles separated by the two antipodal triple intersections. A missing facet therefore forces a whole open semicircle to be missing. There are \(D-3\) simple intersection points strictly inside this semicircle, one from each direction outside the triple, so it contains \(D-2\) missing facet arcs. Two distinct such arcs cannot have a chamber in common, since the intersection of a chamber closure with the plane defining one of its facets is convex and has only one facet there. Equivalently, on the circle the signs of the other directions are constant on that facet arc, but change at every intervening intersection. Hence these \(D-2\) missing facets identify at least \(D-2\) disjoint chamber pairs. The total deficit from \(V(D)\) is at least \(D\) in this case as soon as the vertex count is odd.

Finally, if the arrangement deficit is at least \(4\), an odd count is strictly below the even chamber count, so its vertex deficit is at least \(5\). This proves, for \(D\geq5\), that \(V(D)-1\) and \(V(D)-3\) are impossible with \(D\) directions, and in fact that every odd count is at most \(V(D)-5\).

## 2. Two pencils that hide just part of one great circle

Use \(e=(0,0,1)\), \(a=(1,0,0)\), and \(b=(0,1,0)\). For a vector \(w\), write \(S_w=[0,w]\). Form the Minkowski sum
\[
  P_0=\operatorname{conv}(0,e,a)+\operatorname{conv}(0,e,b)
       +S_a+S_{a-e}+S_b+S_{b-e}.
\]
It is full-dimensional. It has directions \(e,a,a-e,b,b-e\). To check this and all subsequent additions, each segment factor guarantees its own direction is present, by choosing a normal on its perpendicular plane and away from the others. Also a minimizing sign on either horizontal coordinate supplies the \(e\)-edge of the corresponding triangle. No other direction can occur: an exposed edge of a Minkowski sum is a sum of exposed faces of its factors, each a point or a segment parallel to the resulting edge.

The original list has exactly two three-direction spans, in the \(ea\)-plane and the \(eb\)-plane. All walls of the full arrangement except possibly those on \(H_e\) are present in the normal fan by the segment factors. On \(H_e\), write a normal as \((x,y,0)\) away from the other walls. The first triangle has a positive-length \(e\)-edge at \(x<0\) and a unique maximizing point at \(x>0\); the second does the same for \(y\). Thus the missing wall is exactly the open quadrant \(x,y>0\) of \(H_e\), divided into facet arcs by whichever additional planes cut it. For the base five directions no other plane cuts its interior, so \(P_0\) has \(V(5)-4-1=17\) vertices. If any \(D-5\) further generic segment directions are added, choosing both horizontal coordinates positive makes their planes avoid this quadrant; there is still one missing facet and hence exactly \(V(D)-5\) vertices.

More generally, for \(D\geq6\) and \(1\leq s\leq D-5\), take \(s\) of the added segment directions in one plane through \(e\) different from the first two, and take the other \(D-5-s\) directions individually in distinct other planes through \(e\). These projected horizontal lines can be chosen independently: a representative with horizontal coordinates of opposite sign gives a cut of the open quadrant and one with coordinates of the same sign gives none. Choose the vertical coordinates generically, giving no unintended spans of three or more directions. This genericity is elementary: two distinct directions in one pencil span its plane, so no direction of another pencil can enter their span; for a triple in three distinct pencils the coplanarity equation is a nontrivial linear equation in their vertical coordinates when any of its directions is new, since the two other horizontal directions are independent. The fixed directions have only the two stated triple spans. Within each new pencil choose distinct vertical coordinates after fixing a common horizontal representative. The same choices can be made rationally.

For this list the arrangement deficit is \(4+s(s-1)\) by (1), the new \(s+1\)-direction span including \(e\). When \(s=1\) the extra contribution is zero. There are \(D-s-4\) independent newly chosen pencil planes that may cut the quadrant, one for the \(s\)-group and one for each singleton. If exactly \(j\) cut it, the missing wall has \(j+1\) distinct facet arcs. These identify disjoint chamber pairs, as in §1, and all other adjacencies remain present. Thus the vertex deficit from \(V(D)\) is exactly \(5+s(s-1)+j\). In particular all the integers in
\[
 \bigl[\,5+s(s-1),\ D+(s-1)^2\,\bigr] \tag{2}
\]
are realized. We stress that the set of normals where an \(e\)-edge disappears is an intersection of two open half-circles, not an entire half-circle as it would be with just one pencil.

## 3. Covering the full eventual inverse range

Deficits \(0,2,4\) are realized by the zonotope on lists respectively with zero, one, or two three-direction spans and no others. Such lists are obtained by taking generic directions, or by putting the intended pairs of directions in distinct planes through a common direction \(e\) as in §2. Their complete chamber counts are given by (1).

For \(D\geq18\), take \(S=1+\lceil\sqrt{D+1}\rceil\). Then \(S\leq D-5\) and \(3(S-1)\leq D-3\): check \(18,19,20\) directly, and for \(D\geq21\) use \(D-6\geq3\sqrt{D+1}\). The intervals (2) for \(s=1,\ldots,S\) meet or are consecutive, since the next lower endpoint is at most the previous upper endpoint plus one whenever \(3s\leq D-3\). Their union therefore contains every deficit from \(5\) to \(D+(S-1)^2\geq 2D+1\). Together with \(0,2,4\) this gives every deficit through \(2D+1\) except \(1,3\).

For prescribed \(n\geq275\) the least \(D\) with \(V(D)\geq n\) is at least \(18\), since \(V(17)=274\), and other lists need at least \(D\) directions by (1). As \(V(D)-V(D-1)=2(D-1)\), the deficit \(V(D)-n\) is between \(0\) and \(2D-3\). Unless it is \(1\) or \(3\), the constructions give exactly \(n\) vertices with \(D\) directions. In those two exceptional cases §1 excludes \(D\), while the deficits with \(D+1\) directions are \(2D+1\) and \(2D+3\), both within the achieved range through \(2(D+1)+1\). This proves the claimed eventual formula.
