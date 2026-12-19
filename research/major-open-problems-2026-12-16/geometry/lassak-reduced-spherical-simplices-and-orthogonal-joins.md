# Reduced spherical simplices at every possible thickness

**Theorem.** For every \(d\ge 3\) and every \(0<w<\pi/2\), there is a reduced spherical \(d\)-simplex of thickness exactly \(w\). The complete set of possible thicknesses for reduced spherical polytopes, or just reduced spherical simplices, in each such dimension is \((0,\pi/2]\). At \(w=\pi/2\) the only reduced simplex up to spherical isometry is the orthant. More generally, an orthogonal join of at least two spherical convex bodies of positive relative dimensions is reduced **if and only if** its factors are reduced and have a common thickness at most \(\pi/2\).

[Lassak, *Width of spherical convex bodies*, printed p.566](https://link.springer.com/content/pdf/10.1007/s00010-013-0237-3.pdf#page=12) explicitly asks also for a reduced **simplex** other than the orthant, not just another reduced polytope; see also [survey Problem 7](https://arxiv.org/pdf/2012.13652v3#page=31). [Han, *Self-dual Polytope and Self-dual Smooth Wulff Shape*](https://link.springer.com/article/10.1007/s00025-024-02159-7) already answers the general polytopal existence question positively through constant width \(\pi/2\). The simplex clause, the exact subcritical thickness range, and the general join criterion are the additions here; this is not a new claim to the non-simplex \(\pi/2\) result.

## 1. Polarity and the extreme-point witness

Take closed, full-dimensional, geodesically convex sets contained in open hemispheres, in their indicated unit spheres. The corresponding positive cones are closed, pointed and full-dimensional in their ambient vector spaces. Write \(D=K^\circ=\{p\in S^d:p\cdot x\ge0\ \forall x\in K\}\) for the spherical polar. The two hemispheres with poles \(p,q\) bound a lune of thickness \(\pi-\arccos(p\cdot q)\), so
\[
  \Delta(K)=\pi-\operatorname{diam}D .
\]
For \(0<\delta=\operatorname{diam} D<\pi\), the center of the face of a minimum lune on \(p^\perp\) is \(x=(q-\cos\delta\,p)/\sin\delta\). [Lassak, Theorem 4, pp.565–566](https://link.springer.com/content/pdf/10.1007/s00010-013-0237-3.pdf#page=11) says that reducedness implies that each extreme point \(x\) has such a witness pair \(p,q\in D\). In sphere dimension one the same statement follows directly for an arc of length \(w\): its polar arc has length \(\pi-w\), and the two orders of its endpoint pair give the two primal endpoints by the displayed formula.

Here is the useful converse, with a sign that also applies to higher-dimensional joins. If every extreme point has a witness, take any proper convex subbody \(L\subsetneq K\). It must omit some extreme \(x\), since a spherical body is the closed spherical convex hull of its extreme points (equivalently, use a section of its cone by an affine hyperplane). The point \(x\) is outside the closed positive cone of \(L\), so strong separation from that cone supplies a unit \(z\in L^\circ\) with \(z\cdot x<0\). Let \(p_t=(p+t z)/|p+t z|\in L^\circ\) for \(t\ge0\) small. Then
\[
 \left.\frac{d}{dt}\,q\cdot p_t\right|_{t=0}
 = (q-(p\cdot q)p)\cdot z
 = \sin\delta\, x\cdot z<0.
\]
Thus \(\operatorname{diam}L^\circ>\delta\), proving \(\Delta(L)<\Delta(K)\). The full-dimensional assumption gives positive thickness; containedness in an open hemisphere prevents antipodal points in the body or its polar.

## 2. Orthogonal joins

Let \(V=\bigoplus_i V_i\) be an orthogonal sum with each \(\dim V_i\ge2\), and let \(K\) be the spherical convex hull of the factors \(K_i\subset S(V_i)\). Its cone is the direct sum of their cones, so \(D=K^\circ\) is the corresponding join of \(D_i=K_i^\circ\). It is a convex body: the cone is full-dimensional and has a strictly positive linear functional away from zero, by taking the sum of an interior dual vector in each block. Its extreme rays are precisely the individual extreme rays, each in a single factor.

Write \(\delta_i=\operatorname{diam}D_i\) and \(\delta=\max(\pi/2,\max_i\delta_i)\). The polar of the join has diameter exactly \(\delta\). Indeed, for unit points in it write \(p=\sum_i a_i p_i,\ q=\sum_i b_i q_i\) with nonnegative \(a_i,b_i\), unit \(p_i,q_i\in D_i\), and \(|a|=|b|=1\). Then
\[
  p\cdot q=\sum_i a_i b_i p_i\cdot q_i
     \ \ge\ \cos\delta\sum_i a_i b_i\ \ge\ \cos\delta .
\]
The bound is attained in a factor of diameter \(\delta\) when \(\delta>\pi/2\), and otherwise by points in two different factors.

If the factors are reduced and have a common thickness \(w\le\pi/2\), every pure-factor extreme point has a witness from that factor. Its separation in the polar remains \(\pi-w\), the full joined diameter, so §1 proves reducedness.

Conversely, if a factor is not reduced, replace it by a proper subbody of unchanged thickness. The join becomes a proper subbody of unchanged thickness by the formula, so the join was not reduced. If a reduced join has \(\delta>\pi/2\), equality in the two displayed inequalities implies \(a=b\), and \(a_i=b_i=0\) unless \(\delta_i=\delta\). Every witness center \((q-\cos\delta\,p)/\sin\delta\) therefore lies in the sum of the blocks with \(\delta_i=\delta\). Since each factor contributes extreme points of a reduced join, every block has \(\delta_i=\delta\). If a reduced join has \(\delta=\pi/2\), every witness center is simply \(q\in D\), hence \(K\subseteq D\) by extreme-point generation. On the other hand \(D\subseteq D^\circ=K\) since all points of \(D\) have pairwise nonnegative dot products. The equality \(K=D\) restricts to \(K_i=D_i\) in each block. Hence all \(\delta_i\le\pi/2\) are in fact equal to \(\pi/2\): otherwise every pair of points of a given \(D_i\) would have a uniformly positive dot product, precluding a supporting hemisphere at its boundary with pole in \(D_i^\circ=D_i\). This proves the claimed criterion.

## 3. Simplices and the endpoint

A two-dimensional vector block supports an interval of thickness \(w\) as in §1. A three-dimensional vector block supports a regular spherical triangle of any thickness \(w\in(0,\pi/2)\), as already follows from [Lassak, Example 1 and §5](https://link.springer.com/content/pdf/10.1007/s00010-013-0237-3.pdf#page=8). One direct check is to take polar rays \(p_1,p_2,p_3\) with common pairwise dot product \(b\in(-1/2,0)\). This Gram matrix is positive definite. A minimizing dot-product pair in their positive cone has disjoint supports in these rays: if a ray \(v\) has a positive coefficient in both unit points \(p,q\), stationarity against adding and subtracting a little \(v\) gives \(p\cdot v=q\cdot v=0\), since \(|p\cdot q|<1\). Then using normalized \(p+t v,q-t v\) decreases their dot product from \(a=p\cdot q\) to \((a-t^2)/(1+t^2)\), a contradiction. The minimum over disjoint supports is attained by \(p_i\) and the normalized sum of the other two rays, with dot product \(b\sqrt{2/(1+b)}\): for fixed sum of the two nonnegative coefficients, their norm is smallest at equality. This dot product varies continuously from \(-1\) to \(0\) as \(b\) varies from \(-1/2\) to \(0\). The unit inward normal \(x_i\) to the span of the other two rays is the paired lune center, since \(p_i\) lies in the span of their sum and \(x_i\) and has positive dot product with \(x_i\). The three \(x_i\)'s are all vertices of the primal triangle; the converse in §1 also proves its reducedness.

Write \(d+1=2a+3b\) with \(a\ge1\), \(b\in\{0,1\}\) for \(d\ge3\) (use intervals only if \(d+1\) is even). Take the corresponding orthogonal join of equal-thickness intervals and, if needed, one triangle. Their independent generating rays remain independent across the blocks, and number exactly \(d+1\), so the join is a simplex. Its thickness and reducedness follow from §2. For \(w<\pi/2\) it cannot be isometric to the orthant; in particular this provides the explicit simplex requested by Lassak.

For the upper endpoint, [Lassak's survey Theorem 23](https://arxiv.org/pdf/2012.13652v3#page=33) states that reduced bodies of thickness at least \(\pi/2\) have constant width. [Han, Lemma 1.1](https://arxiv.org/pdf/2307.10861#page=3) proves that a spherical polytope of constant width can only have width \(\pi/2\). At that width the orthant is already a classical reduced simplex. Any reduced simplex at this endpoint has self-polar cone by the witness and nonnegative dot-product argument of §2. A self-polar simplicial cone must be an orthant: its dual extreme rays are the rays of the dual basis to the original generators. Every original generator has positive dot product with itself, so if it is proportional to a dual basis vector it must be its own corresponding dual vector, orthogonal to all the other generators. This gives uniqueness at the endpoint without asserting uniqueness below it.
