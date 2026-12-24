# Universal affine polygon sections within one dimension of Klee's bound

**Theorem.** For each \(N\ge5\) there is one polytope of dimension \(\lceil(2N+1)/3\rceil\) with a proper affine two-plane section affinely equivalent to every convex \(N\)-gon (with \(N\) actual sides). Hence for the notation of [Klee, K22, p. 56](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=60),
\[
 \left\lceil\frac{2N}{3}\right\rceil
 \ \le\ \xi_{a,f}(2,N-1)\ \le\ A_f(2,N-1)\
 \le\ \left\lceil\frac{2N+1}{3}\right\rceil.                          
\]
Both values are consequently determined whenever \(N\equiv1,2\pmod3\), including the infinite families \(N=7,8,10,11,\ldots\). The known simplex baseline was \(N-1\). The companion hexagon construction gives the lower value also for \(N=6\); this note leaves the one-dimensional gap when \(N\ge9\) is a multiple of three. No similarity claim, no all-side-count fixed polytope, and no result for higher-dimensional sections.

The lower bound is Klee's original [*Polyhedral sections of convex bodies* (1960), Theorem 4.2 and its corollary discussion, pp. 260–262](https://scispace.com/pdf/polyhedral-sections-of-convex-bodies-2v2fwu048d.pdf#page=20), as recorded in K22. Davis's affine slack lift into an \((N-1)\)-simplex is also prior; the new point is a large family of fixed extra relations that can all be realized with positive slack weights simultaneously. Independent searches of the exact Klee notation and universal affine polygon dimension did not find the stated general upper bound; priority provisional.

## 1. Reserve a strict polar triangle

Translate a given convex \(N\)-gon so that its origin is interior, and let \(u_1,\dots,u_N\) be the cyclic vertices of its polar. Their convex hull contains \(0\) in its strict interior, and their positive ray directions are distinct (a shorter point on a ray from an interior origin cannot be extreme).

If no triple of these vertices contains \(0\) in its strict triangle interior, Carathéodory with a minimal support gives an opposite ray pair along a line \(L\) through \(0\). There are vertices on both open sides of \(L\), since \(0\) is interior. Take any \(b,c\) from opposite sides. Their segment crosses \(L\); if its crossing is not at \(0\), the original \(L\)-vertex on the other ray makes a triangle with \(b,c\) that contains \(0\) strictly: \(0\) is strictly inside the segment from that vertex to the interior crossing. Therefore every such cross-pair must be on opposite rays. This permits at most one ray on each side, so at most four ray directions in total. As \(N\ge5\), a strict triangle exists. Set its three vertices aside.

## 2. An arbitrary number of alternating relations with one shared anchor

Set \(r=\lfloor (N-4)/3\rfloor\) and \(s=N-4-3r\in\{0,1,2\}\). Among the \(N-3\) remaining polar vertices choose one anchor, and use \(3r\) vertices in \(r\) disjoint triples, leaving \(s\) unused vertices. In each quadruple, label its triple \(a_j,b_j,c_j\) in the order encountered cyclically after the common anchor \(0_*\) (this subscript names a **vertex**, not the spatial origin). For each \(j\) the two diagonals of the convex quadruple are \([u_{0_*},u_{b_j}]\) and \([u_{a_j},u_{c_j}]\), which cross strictly inside both. Thus there are positive weights on its four vertices satisfying the affine relation
\[
   \lambda_{0_*}(1,u_{0_*})+\lambda_{b_j}(1,u_{b_j})
        -\lambda_{a_j}(1,u_{a_j})-\lambda_{c_j}(1,u_{c_j})=0 .         \tag{1}
\]
One can prescribe any positive weight at the anchor by scaling that relation. Prescribe the same arbitrarily small \(\varepsilon>0\) in all rows. This is the only index shared between the rows, so (1) is simultaneous; every triple weight is \(O(\varepsilon)\) for this fixed target. Assign weight \(\varepsilon\) also to each unused vertex. For \(r=0\) just choose the anchor and these unused weights.

Let \(M\) and \(b\) be the total weight and vector sum outside the reserved triangle. Both are \(O(\varepsilon)\). For sufficiently small \(\varepsilon\), the point \(-b/(1-M)\) is strictly inside that triangle. Set its three vertex weights to \(1-M\) times its positive barycentric coordinates. This gives \(\lambda_i>0\) everywhere, \(\sum_i\lambda_i=1\), \(\sum_i\lambda_i u_i=0\), and leaves (1) intact because none of the reserved vertices occurs in those rows.

## 3. The single universal source polytope

Use a fixed labeling of the \(N\) coordinates as three reserves, one anchor, \(r\) triples in the order just prescribed within each triple, and \(s\) unused. The source polytope is given by the fixed equations and inequalities
\[
     z_i\ge0,\qquad \sum_i z_i=1,\qquad
            z_{0_*}+z_{b_j}-z_{a_j}-z_{c_j}=0\quad(1\le j\le r).
\]
It is compact as a simplex slice. The uniform vector with coordinates \(1/N\) is feasible and strictly positive. The rows are independent by their private triple coordinates and the reserve columns of the sum equation. Thus the dimension is exactly \(N-1-r=\lceil(2N+1)/3\rceil\).

The affine map \(w\mapsto (\lambda_i(1-u_i\cdot w))_{i=1}^N\) lies in the fixed equations for every \(w\), by (1) and the balance and normalization of the weights. It is injective since the \(u_i\) span the plane and \(\lambda_i>0\). Its image lies in the nonnegative orthant precisely for \(w\) in the prescribed polygon; at \(w=0\) all coordinates are strictly positive. This gives the required proper section, up to undoing the initial translation, and proves the theorem.
