# Half-plane aggregation forces decomposability, and seven is the minimum equiprojective shadow

**Theorem.** No Minkowski-indecomposable three-polytope has all of its aggregated edge normal cones equal to half-planes. Among indecomposable equiprojective three-polytopes, the minimum number of sides of the common generic orthogonal shadow is **seven**.

The first assertion negatively answers Question 6.2 in [Buffière–Pournin, *Many equiprojective polytopes*, Questions 6.1 and 6.2](https://arxiv.org/html/2307.11366v2#S6) (2023 preprint, [published version](https://doi.org/10.1007/s00454-024-00681-7)). The earlier [roof construction in this branch](buffiere-pournin-indecomposable-equiprojective.md) already answered Question 6.1 affirmatively and supplies an eleven-vertex seven-shadow witness. The new conclusions here are the negative half-plane answer and the sharp lower bound. Section 4 records a separate exact certificate for the seven-side upper bound, not a second existence result. Their equitruncated tetrahedron is decomposable. This is not a classification of all equiprojective polytopes, Shephard's original Problem IX (1968; also Croft–Falconer–Guy B10). The proof uses the prior aggregated-cone and incidence-pairing criteria, and the prior triangular-facet requirement for indecomposability, as specified below.

## 1. Normal fans and weak summands

Write \(h_Q(u)=\max_{x\in Q}u\cdot x\). A polytope is indecomposable if every splitting \(P=Q+R\) into polytopes has both summands translates of nonnegative homothetic copies of \(P\) (points allowed). For an unoriented edge direction \(e\), write \(C_P(e)=\bigcup_{E\parallel e}N_P(E)\subset e^\perp\), where \(N_P(E)\) is the ambient normal cone at an edge. For a full-dimensional three-polytope it is the closed wedge spanned by the two incident facet normals, of opening strictly between zero and \(\pi\).

We use an elementary support-function criterion. If the two-dimensional wall cones of the normal fan of \(Q\) are contained in the skeleton (the union of the nonfull cones) of the normal fan of \(P\), then \(\epsilon Q\) is a Minkowski summand of \(P\) for some \(\epsilon>0\). Indeed, each open maximal cone of the fan of \(P\) avoids all walls of \(Q\), hence \(h_Q\) is linear on it. Across any wall of \(P\), the changes of gradient of \(h_P\) and \(h_Q\) are nonnegative multiples of the same oriented normal to the wall, with the first multiple strictly positive. Thus the continuous piecewise-linear homogeneous function \(h_P-\epsilon h_Q\) has nonnegative gradient jumps across all walls for sufficiently small \(\epsilon\). Restricting to generic affine lines and then using continuity proves its convexity. It is the support function of the convex hull of its finitely many gradients, so \(P=\epsilon Q+R\) as required. This argument also applies to lower-dimensional \(Q\): its ambient fan can have lineality, and its walls are still two-dimensional.

In particular, if \(C_P(e)=e^\perp\), the segment in direction \(e\) is such a weak summand, since its only wall is \(e^\perp\). This whole-plane case is already noted in [Buffière–Pournin §6](https://arxiv.org/html/2307.11366v2#S6), crediting Deza–Pournin.

## 2. A triangular facet detects decomposability in the half-plane class

Let \(T\) be a triangular facet of \(P\), with outward normal ray \(\mathbb R_{\ge0}p\). Suppose the three edge directions of \(T\) all have half-planes as their aggregated cones. We show that \(\epsilon T\) is a Minkowski summand.

Fix an edge \(E\) of \(T\) with direction \(e\). If an \(e\)-edge normal cone contains \(p\), its edge must belong to the exposed face \(T\). The triangle has exactly one such edge, \(E\). In its wedge \(N_P(E)\), \(p\) is an extreme ray, and the finitely many other \(e\)-edge wedges are closed and miss \(p\). Hence \(p\) is on the boundary of the half-plane \(C_P(e)\), and its boundary line is \(\mathbb Rp\).

Let \(n\) be the outward planar conormal of \(T\) at \(E\), in the plane parallel to \(T\). The other incident facet normal of \(E\) has projection to that plane a strictly positive multiple of \(n\): its support inequality restricts to the support line \(E\) of \(T\), and its projection is nonzero. Therefore \(C_P(e)=\mathbb Rp+\mathbb R_{\ge0}n\). The latter is exactly the ambient normal cone of the two-dimensional triangle \(T\) at \(E\). This identifies all three normal walls of \(T\) inside the skeleton of the fan of \(P\); §1 gives the claimed summand.

Every indecomposable three-polytope has a triangular facet: in fact the stronger requirement of at least four is [Smilansky, *Decomposability of polytopes and polyhedra*, Corollary 6.8 (1987)](https://arxiv.org/html/2610.13441v1#S3.SS2). For completeness, the weaker requirement used here follows by assigning a real scale to each edge displacement and imposing vector closure on each oriented facet polygon. With \(f\) facets and \(m\) edges, this linear system has rank at most \(2f-3\): each component lies in the two-dimensional tangent plane of its facet, and the sum of all facet components is always zero because boundaries cancel. The map summing vectors in those planes is onto \(\mathbb R^3\), since not all facet planes are parallel. With no triangular facets, \(m\ge 2f\), giving at least three independent scale assignments, one of which is the constant assignment \(1\). Every sufficiently small perturbation of \(1\) in this kernel integrates to moved vertices (face boundaries generate the cycle space on the sphere), preserving all supporting facet planes up to translation and preserving their convex cyclic polygons. All other vertices remain strictly on the original side of each corresponding supporting plane, and the facets are the full list because their edges are already incident to two listed facets and the facet adjacency graph is connected. Thus the nearby polytopes have the same normal fan. Perturbing with opposite signs in a nonconstant kernel direction gives two polytopes whose average support function is \(h_P\), but which are not homothetic to \(P\). This proves the weaker requirement without using Smilansky.

Combining the triangular-facet requirement with the triangle summand proves the negative answer to Question 6.2. Together with §1, it shows more generally that no indecomposable three-polytope has all its aggregate cones planes or half-planes.

## 3. Why fewer than seven sides are impossible

By [Buffière–Pournin Theorems 1.3 and 4.2](https://arxiv.org/html/2307.11366v2#S4), if \(P\) is equiprojective, every \(C_P(e)\) is either the whole plane or satisfies
\[
 e^\perp\setminus C_P(e)=\operatorname{int}_{e^\perp}(-C_P(e)).
\]
A whole-plane edge direction contributes two sides to a generic orthogonal shadow; a proper one contributes one. Here generic means the line of sight is not parallel to any facet. Equivalently, if the plane is \(d^\perp\), then \(n\cdot d\ne0\) for every facet normal \(n\). The side count follows by intersecting the normal cones at \(e\)-edges with the line \(e^\perp\cap d^\perp\): two rays of this line are present in the whole-plane case, and exactly one in the proper case.

Let \(P\) be indecomposable and equiprojective. By §1 none of its aggregated cones is a whole plane, and §2 guarantees a direction \(e\) where \(C_P(e)\) is not a half-plane. Its trace on the unit circle of \(e^\perp\) is a finite union of nondegenerate closed arcs. The displayed complement identity makes membership away from the boundary change under the antipodal map. Thus the boundary rays occur in antipodal pairs, and membership toggles at each endpoint (there are no isolated points, since the union is of nondegenerate arcs). A generic half-turn crosses exactly one ray of each antipodal boundary pair. It reverses membership, so there is an odd number of pairs. One pair would give a half-plane, so there are at least three.

Each boundary ray is a facet normal \(p\), since it must be on the boundary of one of the wedges being unioned. The exposed facet has at least one edge in direction \(e\), and it has **exactly one**: if it had two (the maximum in a convex polygon), their planar outward conormals would point in opposite directions, and the corresponding edge wedges would cover both sides of \(p\) locally. This would make \(p\) interior to the aggregate. A convex polygon with only two unoriented edge directions is a parallelogram. Thus each such facet supplies at least two directions other than \(e\) in \(p^\perp\). Planes \(p^\perp\) from distinct antipodal boundary pairs share precisely the line in direction \(e\), so these contributions are disjoint. The number of directions, and hence the common shadow side count, is at least \(1+3\cdot2=7\).

## 4. A hand-checkable lattice witness

Let \(P\) be the convex hull of the following eleven points:
\[
\begin{array}{c|rrrrrrrrrrr}
 &A&B&C&D&E&F&G&H&I&J&K\\ \hline
x&-1&-1&-1&-1&0&0&0&0&0&1&1\\
y&0&1&1&2&0&0&1&2&2&1&1\\
z&1&0&2&1&0&2&3&0&2&0&2
\end{array}
\]
Its complete facet certificate is below. A row is a supporting inequality \(n\cdot x\le h\), followed by the vertices of the facet in cyclic order.

| \(n\) | \(h\) | Cycle |
| :-- | --: | :-- |
| \((-1,-1,-1)\) | 0 | ABE |
| \((-1,-1,1)\) | 2 | ACGF |
| \((-1,0,0)\) | 1 | ABDC |
| \((-1,1,-1)\) | 2 | BDH |
| \((-1,1,1)\) | 4 | CDIG |
| \((0,-1,0)\) | 0 | AEF |
| \((0,0,-1)\) | 0 | BEJH |
| \((0,1,0)\) | 2 | DHI |
| \((1,-1,0)\) | 0 | EFKJ |
| \((1,-1,1)\) | 2 | FGK |
| \((1,1,0)\) | 2 | HIKJ |
| \((1,1,1)\) | 4 | GIK |

All dot products agree with the table, with equality only at the listed vertices; the triangles are noncollinear and each quadrilateral in the row order is a nondegenerate parallelogram. The hull is full-dimensional (use \(E,F,H,A\)). The 21 edges read from this table each occur twice, so there is no unlisted neighboring facet and by dual connectivity the list is complete.

**Equiprojectivity.** Use [Hasan–Lubiw, *Equiprojective polyhedra*, Theorem 1](https://doi.org/10.1016/j.comgeo.2007.05.002), restated in [Buffière–Pournin §3, Definition 3.1 and Theorem 3.2](https://arxiv.org/html/2307.11366v2#S3): the edge-facet incidences must be partitionable into compensating pairs. Pair opposite edges within each parallelogram. For the triangles, the following are opposite-normal facet pairs whose polygons are **translates**, pairing corresponding edge incidences:
\[
 ABE+(1,1,2)=GIK,\qquad
 BDH+(1,-1,2)=FGK,\qquad
 AEF+(0,2,0)=DHI,
\]
where the displayed facet triples denote vertex sets. The translated triangle interiors are on the same side of the plane through the paired edge lines, exactly as required by the pairing criterion. This covers every incidence. There are exactly seven unoriented directions: the vertical direction and the six \(e_i\pm e_j\), \(1\le i<j\le3\), for the coordinate vectors \(e_i\). Alternatively, the line of sight \(d=(1,3,7)\) gives the seven silhouette edges \(AC,AF,CD,DH,FK,HJ,JK\), exactly those for which the two incident facet normals have opposite signs of their dot products with \(d\).

**Indecomposability.** If \(P=Q+R\), every vertex \(a\) has a canonical exposed split \(a=q_a+r_a\): the normal fan of \(P\) refines those of the two summands. For an edge \(ab\) there is a number \(\lambda_{ab}\in[0,1]\) with \(q_b-q_a=\lambda_{ab}(b-a)\). This follows by exposing the edge: both summand faces are collinear segments or points, and the endpoints are selected in the same order. Closing a triangle's three vector differences forces its three \(\lambda\)'s equal, and closing a parallelogram forces opposite \(\lambda\)'s equal.

The triangles \(ABE,AEF\) have a common value \(\alpha\) (edge \(AE\)); \(BDH,DHI\) have a value \(\beta\) (edge \(DH\)); and \(FGK,GIK\) have a value \(\gamma\) (edge \(GK\)). Now \(AC\) is opposite \(FG\) in \(ACGF\) and opposite \(BD\) in \(ABDC\), so \(\gamma=\beta\). Also \(CD\) is opposite \(AB\) in \(ABDC\) and opposite \(GI\) in \(CDIG\), so \(\alpha=\gamma\). The only edges not yet accounted for are \(CG, EJ, HJ, JK\): they are respectively opposite \(AF, BH, BE, EF\) in the indicated parallelograms. Thus all edges carry the same \(\lambda\). Connectedness gives \(q_a=\lambda a+t\) for all vertices \(a\); every vertex of a summand is exposed by some generic normal, so \(Q=\lambda P+t\) and \(R=(1-\lambda)P-t\). This proves indecomposability and, in conjunction with §3, the sharp minimum.