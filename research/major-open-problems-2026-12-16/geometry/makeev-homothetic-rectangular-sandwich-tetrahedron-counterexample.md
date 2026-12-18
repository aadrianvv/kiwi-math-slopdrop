# Makeev's homothetic rectangular-sandwich bound fails for a tetrahedron

**Source and scope.** [Lassak–Szarek, *Banach–Mazur distance and related methods of comparing convex bodies*, §7.4, Definition 9 and Problem 29, printed pp. 50–51](https://arxiv.org/pdf/2611.21947#page=51) asks whether every convex body in dimension \(d\) fits between two homothetic rectangular boxes of positive ratio at most \(d\). It credits this question to [195], V. V. Makeev, *Applications of topology to some problems in combinatorial geometry*, Amer. Math. Soc. Transl. (2) 174 (1996), 223–228. The next Theorem 32 attributes the affirmative result for **similar** boxes to Makeev; that allows a relative rotation, and is not contradicted here. This is also distinct from the usual affine Banach–Mazur comparison with arbitrary parallelotopes and from the symmetric-body variant. The argument gives a strict counterexample in dimension three, not the best universal constant.

**Theorem.** For
\[
 S=\operatorname{conv}\{A,B,C,D\},\qquad
 A=(0,0,0),\quad B=(2,0,0),\quad C=(3,1,0),\quad D=(1,4,1),
\]
the least ratio of any pair of homothetic rectangular boxes \(P_-\subset S\subset P_+\) is strictly larger than \(3\). The boxes may have independent centers.

## 1. A fixed frame reduces to axial chords

Let \(S\) be any nondegenerate \(d\)-simplex and let \(u_1,\ldots,u_d\) be an orthonormal frame. Write \(w_i\) for the width of \(S\) in direction \(u_i\), \(L_i\) for the length of a longest chord of \(S\) parallel to \(u_i\), and \(\ell_m\) for the affine barycentric coordinates of \(S\), with gradients \(b_m\).

For ratio \(\lambda>1\), the outer box must have side lengths at least \(w_i\); the inner one then contains a box with side lengths \(w_i/\lambda\). Conversely, if the latter box fits, it can be taken as the inner box, and the tight enclosing box with side lengths \(w_i\) is its homothetic copy: the centers can be matched by choosing the center of the dilation, since \(\lambda\ne1\). A center \(x\) for the inner box is feasible precisely when
\[
 \ell_m(x)\ \ge\ \frac{1}{2\lambda}\sum_i w_i|b_m\cdot u_i|\qquad(0\le m\le d).
\]
The values \((\ell_m(x))_m\) range over the affine hyperplane with sum \(1\), so feasibility is equivalent to the sum of these lower bounds being at most \(1\). Moreover, a segment starting at \(x\) with vector \(s u_i\), \(s\ge0\), fits precisely when \(\ell_m(x)\ge s(-b_m\cdot u_i)_+\) for all \(m\). Since \(\sum_m b_m=0\), the same sum-of-bounds test gives
\[
 \frac{1}{L_i}=\frac12\sum_m |b_m\cdot u_i|,
 \qquad
 \lambda_{\mathrm{opt}}(S;u_1,\ldots,u_d)=\sum_i\frac{w_i}{L_i}\ge d .
\]
In particular the relevant \(\lambda_{\mathrm{opt}}\) is greater than 1 for \(d\ge2\). This is equivalently the diagonal-rescaling version of [Nevskii's axial-diameter formula, *Discrete Comput. Geom.* 46 (2011), 301–312](https://doi.org/10.1007/s00454-011-9355-7); the derivation is included to specify the independent-center problem exactly.

Equality holds precisely when every \(L_i=w_i\). Call such an axis *width-realizing*. It must carry a chord joining the two opposite supporting faces, because that chord has projection length \(w_i\) in its own direction. Conversely any parallel chord joining those faces gives equality. The displayed formula is continuous on the compact space of frames: \(w_i\) is a difference of extreme values over the vertices, and \(1/L_i\) is a finite sum of absolute values. Thus it suffices to rule out an orthonormal triple of width-realizing axes for the stated tetrahedron.

## 2. The exact tetrahedral obstruction

For a width-realizing chord, consider the minimal tetrahedral faces containing its two endpoints, so each endpoint belongs to the relative interior of its minimal face (including a vertex if applicable). The faces are disjoint because they belong to opposite supporting planes, and the chord is perpendicular to both tangent spaces. Thus the possible types are vertex–vertex, vertex–edge, vertex–opposite facet, and opposite edges.

The four facet planes \(ABC,ABD,ACD,BCD\) are graphs over the horizontal plane with gradients respectively
\[
 (0,0),\quad (0,1/4),\quad (-1,3)/11,\quad (-1,1)/5.
\]
All their gradient norms are less than \(1/3\). Every vertex–vertex or vertex–edge chord lies in a facet plane, since the union of the minimal faces uses at most three vertices. Each such unit direction has absolute vertical component less than \(1/3\), so three such directions cannot be an orthonormal basis (their squared vertical components would have to sum to \(1\)).

No vertex–opposite-facet chord is possible even allowing the foot in the closed facet. The perpendicular feet for \(D\to ABC,C\to ABD,B\to ACD,A\to BCD\) have, respectively, \(y=4\), \(x=3\), \(z=-22/131\), and \(y=-2/27\). These are outside the corresponding facets, given \(y\le1,x\le2,z\ge0,y\ge0\), respectively. For example the last two planes are \(x-3y+11z=0\) and \(x-y+5z=2\), which give the indicated feet by orthogonal projection.

For opposite edges, imposing perpendicularity to both supporting lines for \(AB\)–\(CD\) gives the parameter \(-3/10\) in \(C+s(D-C)\). For \(BC\)–\(AD\) it gives \(-6/11\) in \(A+s(D-A)\). These values follow by taking the dot products of the endpoint difference with the two edge vectors and setting them to zero; they exclude both pairs even on closed segments. The only remaining possible edge–edge axis, from \(AC\)–\(BD\), is parallel to
\[
 W=(C-A)\times(D-B)=(1,-3,13).
\]

Every facet contains exactly one of the edges \(AC,BD\). Its tangent plane intersects \(W^\perp=\operatorname{span}(C-A,D-B)\) along the direction of that edge, because the other edge joins a point of this facet to the unique vertex off its plane. It follows that a vertex–vertex axis perpendicular to \(W\) is parallel to \(AC\) or \(BD\). A vertex–edge axis perpendicular to \(W\) would likewise be parallel to the indicated edge in its facet and perpendicular to an edge of that same facet, which is impossible. Indeed, two distinct edges of a triangular facet meet at a vertex, and the dot products of the two outward edge vectors at the respective vertices in each of \(ABC,ABD,ACD,BCD\) are
\[
 (6,-2,4),\qquad(2,2,16),\qquad(7,3,11),\qquad(3,-1,15),
\]
none zero. The two remaining candidate directions \(C-A,D-B\) have dot product \(1\), so cannot supply the two perpendicular axes accompanying \(W\). This excludes all orthonormal triples and, by compactness of the frames, proves the strict gap.