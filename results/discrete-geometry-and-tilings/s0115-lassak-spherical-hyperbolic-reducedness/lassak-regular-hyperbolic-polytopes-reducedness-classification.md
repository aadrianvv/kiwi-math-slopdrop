# Which compact regular hyperbolic polytopes are reduced?

**Theorem.** For minimal **Lassak width**, a compact regular convex polygon in \(\mathbb H^2\) is reduced if and only if its number of vertices is odd. In \(\mathbb H^d\), \(d\ge3\), a compact regular convex polytope is reduced if and only if it is a simplex. More generally, a centrally symmetric compact hyperbolic polytope with all vertices at equal distance from its center is not reduced if the barycenter of each minimum-support facet of its centered Klein image is the orthogonal foot of the center.

The positive odd-polygon case is prior, [Lassak, *Reduced polygons in the hyperbolic plane*, §2 Corollary 1](https://link.springer.com/article/10.1007/s00013-024-02009-6#Sec2). The positive simplex case is the [Lorentz Gram theorem, which also corrects the tetrahedron remark](lassak-hyperbolic-simplices-exact-reducedness-and-width.md). Here the [general finite reducedness criterion](lassak-hyperbolic-polytopes-exact-reducedness-criterion.md) gives the other direction in all dimensions together. Known nonregular reduced rhombi and crosspolytopes do not contradict the statement.

## 1. Find every minimum plane

Place the center at the origin of the Klein chart. The hyperboloid vertices are \((s u,C)\) where \(s>0\), \(C^2-s^2=1\), and \(u\) ranges over a finite set \(U\subset S^{d-1}\) with \(U=-U\). Write \(h(n)=\max_{u\in U}n\cdot u\) for unit \(n\), and \(p=(a n,-t/C)\) for a strip pole, \(a\ge0\). By central symmetry the evaluation bounds are exactly
\[
           0\le t\le1,\qquad s a h(n)\le\min(t,1-t).
\]
Since the Lorentz norm is \(a^2-t^2/C^2\), for each \(n,t\) its maximum takes the upper allowed \(a\). On \(0\le t\le1/2\) this norm is strictly increasing with \(t\), and on \(1/2\le t\le1\) it is a strictly convex quadratic (since \(s^2 h(n)^2<C^2\)); the value at \(1\) is negative. Thus every optimizing strip pole has \(t=1/2\) and \(h(n)\) as small as possible.

Put \(h_*= \min h>0\). The ball of radius \(h_*\) is inscribed at the center of \(\operatorname{conv}U\); for \(h(n)=h_*\) the contact is \(h_* n\). Every polytope facet containing that contact has distance at least \(h_*\) from the center. Its unit outward normal must then be \(n\), by the scalar-product bound at \(h_*n\). Consequently the contact is in the relative interior of one facet \(F\), not at the intersection of two distinct facets. The maximal strip evaluations are exactly the vertices of \(F\), and the zero evaluations are exactly the vertices of its opposite facet \(-F\). In particular there is no sole zero.

## 2. Why no far vertex is decisive

Write a far vertex as \(x=(s(h_* n+y),C)\) with \(y\in n^\perp\) in the spatial coordinates, and let \(Y\) be the roster of these tangential \(y\)'s. Put \(M=\langle p,p\rangle_L>0\). The ray of the perpendicular projection of \(x\) to the minimum supporting plane is that of \(x-p/M\), since \(\langle p,x\rangle_L=1\). Its spatial tangential component is \(s y\), and its time coordinate is \(C+1/(2CM)\). Thus in the affine Klein chart the projections have tangential coordinates
\[
             \frac{s}{C}\alpha\,y,\qquad
             \alpha=\frac{C}{C+1/(2CM)}\in(0,1).
\]
The support facet's tangential coordinates are \(-sY/C\) in this same supporting plane, with zero at the relative-interior facet foot. When \(Y\) has centered barycenter, after omitting a far vertex with coordinate \(y_0\) the mean tangential coordinate of the remaining projections is \(-s\alpha y_0/[C(|Y|-1)]\). This is in the **strict relative interior** of the support facet: it is a convex combination with coefficient \(0<\alpha/(|Y|-1)<1\) between its foot and the vertex opposite \(y_0\). The support facet is full-dimensional in its hyperplane, so this interior point of it, also in the convex hull of remaining projections, precludes even weak separation there. Neither test for reducedness in the general criterion can hold for any minimum pole. This proves non-reducedness.

## 3. Regular polytopes

In the compact regular case the isometry group is finite (it permutes the spanning vertex set faithfully) and fixes the unique circumcenter of that set. As the Klein chart centered there carries those isometries to ordinary orthogonal transformations, the image is a Euclidean flag-transitive regular polytope inscribed in a centered sphere. Every facet is itself a Euclidean regular polytope. Its barycenter is fixed by its vertex-transitive group and is equidistant from its vertices; the unique circumcenter in its affine hyperplane is the orthogonal foot of the center of the original sphere. Thus each facet meets the barycenter hypothesis of §2.

The classical classification of convex Euclidean regular polytopes (e.g. [Davis, *The Geometry and Topology of Coxeter Groups*, §B.2 and Theorem B.2.3](https://people.math.osu.edu/davis.12/second_edition.pdf#page=441)) says that in \(d\ge3\) the nonsimplex types are centrally symmetric: cubes and crosspolytopes in all dimensions, the icosahedral dual pair in dimension three, and the 24-cell and icosahedral 120/600-cell pair in dimension four. The symmetry can also be read from the usual signed coordinates for the cube, crosspolytope, icosahedron, 24-cell and 600-cell, and is preserved by taking the centered polar for their duals. In dimension two the even regular polygons are centrally symmetric, and the odd ones are exactly the regular polygons already covered by Lassak's positive theorem. This gives both classifications. Compactness is part of the scope; no claim is made for ideal or noncompact regular figures.
