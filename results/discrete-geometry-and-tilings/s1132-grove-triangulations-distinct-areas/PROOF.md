# Distinct areas in convex-polygon triangulations: Grove's linear-order question

**Result.** For \(n\geq4\), let \(t(n)\) be the largest integer such that every convex \(n\)-gon with \(n\) extreme vertices has a triangulation using only those vertices with at least \(t(n)\) distinct triangle areas. Then
\[
  \left\lceil\frac{n-2}{3}\right\rceil\leq t(n)\leq
  \left\lfloor\frac{\,n+\lfloor(n-1)/2\rfloor-1\,}{2}\right\rfloor-1
  =\frac{3n}{4}+O(1).
\]
In particular the optimal order is linear, and even a single fan suffices for the lower bound. For a regular polygon with an odd prime number of vertices, the upper bound displayed here is the exact largest number of distinct areas in a triangulation of that polygon. This does not identify the exact minimax function \(t(n)\) or settle the separate question of a forced area of multiplicity three.

The source is [Eddie Grove, *Special Triangulations of Convex Polygons*, sci.math, 6 March 1990, archived by David Eppstein](https://www-dev.ics.uci.edu/~eppstein/junkyard/tri-diff-areas.html). Grove asks for a universal guarantee “as large as possible (linear would be ideal)” and singles out plane polygons whose vertices are lattice points in \(\mathbb R^3\). The lower bound is in the actual number of vertices and needs no lattice hypotheses; it therefore holds for that subclass, after identifying each plane with \(\mathbb R^2\) by an isometry. The exact phrase/author and fan-collision searches located the [Eppstein problem list](https://ics.uci.edu/~eppstein/junkyard/open.html), but no matching solution. The distinct-*distances* problem in convex position uses a related two-intersections count for perpendicular bisectors; see [Nivashch–Pach–Pinchasi–Zerbib, *The number of distinct distances from a vertex of a convex polygon*, §1](https://www.renyi.hu/~pach/publications/distdist042512.pdf#page=1). It does not concern the areas of faces in a triangulation.

## 1. The fan collision bound

Write \(v_0,\ldots,v_{n-1}\) for the vertices in counterclockwise order, with subscripts cyclic, and use the affine functions
\[
   L_i(x)=\det(v_{i+1}-v_i,\ x-v_i).
\]
They are nonnegative on the polygon; \(L_i\) vanishes exactly at the two endpoints of edge \(i\) among its vertices. In particular two distinct \(L_i,L_j\) cannot be identical, since their zero sets on the vertex set differ. A nonzero affine difference has at most a line as its zero set. No line contains three extreme vertices of a convex polygon, so at most two vertices satisfy \(L_i(v_k)=L_j(v_k)\).

The fan at \(v_k\) has the \(n-2\) triangles with bases the edges not incident to \(v_k\); their doubled areas are exactly the positive \(L_i(v_k)\). Let \(C_k\) count equal-area unordered pairs in that fan. Of all equal-value pairs at \(v_k\), exactly one, the pair of its two incident edges, is missing from \(C_k\): it gives two zeros, and there is no zero/positive equality. Summing the two-vertices bound over pairs of edge indices gives
\[
 \sum_k C_k\ \leq\ 2\binom n2-n=n(n-2).
\]
Thus some \(C_k\leq n-2\). If its distinct positive values have multiplicities \(m_1,\ldots,m_D\), then
\[
 \sum m_i=n-2,\qquad
 \sum m_i^2=(n-2)+2C_k\leq 3(n-2).
\]
Cauchy–Schwarz gives \(D\geq(n-2)/3\). All comparisons are of the actual areas, so no generic perturbation is needed. The triangular case is \(t(3)=1\).

## 2. A linear deficit in regular polygons

Consider any triangulation of the regular \(n\)-gon, \(n\geq4\), and let \(L\) be the number of ears (triangles with exactly two boundary edges). Its dual graph is a tree; its degree-one, degree-two and degree-three vertices are ears, one-boundary-edge triangles and no-boundary-edge triangles. Consequently the latter two counts are respectively \(n-2L\) and \(L-2\). All ears have the same area. For a one-boundary-edge triangle, the cyclic gaps between its three vertices are \(1,a,n-1-a\) with \(2\leq a\leq n-3\). Its area depends only on the unordered gaps since rotation and reflection realize all cyclic permutations and reversals of three gaps. There are exactly
\[
   R=\lfloor(n-1)/2\rfloor-1
\]
possible unordered triples of that form. Thus the number of distinct areas is at most \(L-1+\min(n-2L,R)\), the sum of the ear bound, the one-edge bound and the count of no-edge triangles. Since
\[
 \min\{L+R,n-L\}\leq\lfloor(n+R)/2\rfloor
\]
for integral \(L\), this proves the upper bound on \(t(n)\).

## 3. Sharpness of the regular-polygon bound at odd primes

Let \(p=2m+1\geq5\) be prime and take the circumradius to be one. If a counterclockwise triangle has positive cyclic gaps \(a,b,c\) summing to \(p\), twice its area is
\[
  \sin(2\pi a/p)+\sin(2\pi b/p)+\sin(2\pi c/p)
\]
by the signed determinant formula. Put \(\zeta=e^{2\pi i/p}\). An area equality gives a rational polynomial in \(\zeta\) of degree at most \(p-1\) with zero constant coefficient, by writing each \(2i\sin(2\pi a/p)=\zeta^a-\zeta^{p-a}\). Its divisibility by \(1+X+\cdots+X^{p-1}\) forces the polynomial to be zero. The resulting signed count at \(j\) is the multiplicity of the gap \(j\) minus that of \(p-j\). Neither triangle can contain both \(j\) and \(p-j\), because the third positive gap would make the sum exceed \(p\); also \(j\ne p-j\) as \(p\) is odd. Each gap multiset is recovered from the positive signed counts. Thus two equal areas have the same unordered gaps.

Label the vertices \(0,\ldots,p-1\) in order, and triangulate the residual interval of vertices \(0,\ldots,s\) by cutting off \((0,s-a,s)\) with \(a=1\) or \(a=2\). A step of length \(2\) also contributes the ear \((s-2,s-1,s)\); in both cases the next interval ends at \(s-a\). The step triangles have cyclic gaps \(\{a,s-a,p-s\}\). Begin at \(s=p-1\) and take steps of length \(1\) through \(s=m+1\), inclusive. The first is an ear. The other \(m-1\) triangles exhaust the distinct one-edge gap multisets (choose \(s-1\geq p-s\)). The residual interval ends at \(s=m\). Take steps of length \(2\) while \(s\geq4\); their gap multisets have no \(1\) and are distinct from each other because \(p-s\) is the largest part and decreases as \(s\) increases. There are \(\lfloor m/2\rfloor-1\) such steps. Complete the residual triangle if \(s=2\), or the residual quadrilateral if \(s=3\); if \(m=2\), the same \(s=2\) description applies. All chosen faces are in a triangulation because at each step they partition the portion outside the next interval. The distinct classes already counted total
\[
   1+(m-1)+(\lfloor m/2\rfloor-1)=m+\lfloor m/2\rfloor-1
   =\left\lfloor\frac{p+R}{2}\right\rfloor-1 .
\]
This exactly reaches the regular-polygon upper bound. In particular one cannot in general insist on a triangulation with \(n-o(n)\) distinct areas. The threefold-multiplicity question is logically different: the displayed deficit does not force any multiplicity above two.
