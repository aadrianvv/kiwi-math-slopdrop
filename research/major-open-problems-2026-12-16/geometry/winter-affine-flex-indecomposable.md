# A Minkowski-indecomposable affine flex, first possible in dimension four

Research draft, December 18, 2026.

**Theorem.** There is an explicit twelve-vertex, full-dimensional convex lattice polytope in \(\mathbb R^4\) that is Minkowski indecomposable, yet admits a nontrivial real-analytic affine flex preserving all labeled edge lengths and the face lattice. Every member of the flex is Minkowski indecomposable; for positive parameters sufficiently close to zero their four-volumes are strictly decreasing. No such example exists in dimension three: every affinely flexible convex \(3\)-polytope is either a zonotope or a Minkowski sum of two nontrivial planar polytopes in planes through the origin (a planar summand here is allowed to be a segment). In fact its affine flex is a sum of length-preserving motions of nonhomothetic summands.

**Exact question and priority.** [Adrian-Himmelmann–Schulze–Winter, *Rigidity of polytopes with edge length and coplanarity constraints*, arXiv:2505.00874v2, Question 4.1](https://arxiv.org/html/2505.00874v2#S4.SS3) asks for an affine flex that is not a Minkowski flex. Section 4.1 defines the latter as flexes arising as Minkowski sums of motions; only a nontrivial decomposition is at issue since adding a point is vacuous. The same paper §4.4 already gives indecomposable **non-affine** flexes via stacking, thus also answering Winter's earlier [IMRN 2024 Question 5.9](https://wrap.warwick.ac.uk/id/eprint/182244/1/WRAP-rigidity-tensegrity-reconstruction-polytopes-under-metric-constraints-Winter-2023.pdf#page=21); we make no novelty claim on that earlier question. [Adrian-Himmelmann–Winter–Zhang 2026, Appendix A](https://arxiv.org/html/2607.09252v1#A1) classifies familiar Minkowski and zonotopal flexes, not the example below. [Padrol–Poullot §4.3.1](https://arxiv.org/html/2512.05307v3#S4.SS3.SSS1) treats indecomposability under stacking, which is not used here. [Smilansky, Mathematika 33 (1986)](https://www.cambridge.org/core/journals/mathematika/article/abs/an-indecomposable-polytope-all-of-whose-facets-are-decomposable/587365B6202FFC85B460474AD71D11FF) and [Pineda-Villavicencio, arXiv:2612.14887](https://arxiv.org/abs/2612.14887) give indecomposable \(4\)-polytopes whose prescribed dimensional faces are decomposable, a different property. The classical conic-at-infinity characterization is recalled in §4.3 of the question paper. No novelty is claimed for that criterion or the planar summand theory. The new obstruction/constructive mechanism is a balanced square of convex fibers with no nontrivial compatible Minkowski splitting.

## 1. Construction and the affine flex

Write \(\mathbb R^4=\mathbb R^2\oplus U\), \(U=\mathbb R^2\), with standard basis \(u_1,u_2\) in \(U\). Set
\[
T=\operatorname{conv}(0,u_1,u_2),\qquad
a=u_1,\quad b=u_2-u_1,\quad c=-u_2.
\]
Over the four vertices \((i,j)\in\{0,1\}^2\) of a unit square put the fibers
\[
K_{00}=T,\qquad K_{11}=-T,\qquad
K_{10}=[0,c],\qquad K_{01}=[0,a]+[0,b].
\]
Take \(P=\operatorname{conv}\bigcup_{i,j}(\{(i,j)\}\times K_{ij})\). Each corner fiber is an exposed face, hence all its vertices are vertices of \(P\) and there are no others. This gives \(3+3+2+4=12\) vertices. The two square directions and the two directions within \(T\) show full affine dimension.

The directed edges of \(T\) are \(a,b,c\). Its difference hexagon has those three vectors and their opposites as its six directed edges. The centered zonotope \([0,a]+[0,b]+[0,c]\) has the same cyclic edge vectors and center \(0\) (since \(a+b+c=0\)), so
\[
K_{00}+K_{11}=T-T=[0,a]+[0,b]+[0,c]=K_{10}+K_{01}.
\tag{1}
\]
This also follows by listing the six nonzero differences of the triangle's vertices.

Let \(h_{ij}=h_{K_{ij}}\), \(A=h_{10}-h_{00}\), and \(B=h_{01}-h_{00}\) on \(U^*\). For dual coordinates \((x,y,z)\), (1) gives
\[
h_P(x,y,z)=h_{00}(z)+(x+A(z))_++(y+B(z))_+,
\tag{2}
\]
where \(s_+=\max(s,0)\). Specifically, the projection of the face exposed by \((x,y,z)\) is the product of the maximizing subsets of \(\{0,1\}\) for \(i(x+A(z))\) and \(j(y+B(z))\), taking their convex hulls. If both coordinates allow both indices this projection is the whole square, so the face cannot be an edge. Thus each edge displacement \((\Delta X,\Delta Y,\Delta Z)\) satisfies \(\Delta X\,\Delta Y=0\).

For \(|t|<1\) take the positive square root \(L_t\) of the positive definite Gram matrix
\[
G_t=\begin{pmatrix}1&t\\t&1\end{pmatrix}\oplus I_U .
\]
Each edge has unchanged squared norm under \(L_t\), because its norm change is \(2t\Delta X\,\Delta Y\). Invertibility preserves the whole face lattice, and \(L_t\) is real analytic on this interval. The volume multiplier is \(\sqrt{1-t^2}\), strictly decreasing on \([0,1)\). In particular these are genuine non-isometric motions even if the labels are forgotten.

## 2. Minkowski indecomposability

Suppose \(P=Q+R\) with compact convex summands. They are polytopes: on each open vertex normal cone of \(P\) their support functions sum to a linear function, so both must be affine there by convexity; homogeneity and continuity across the finitely many cones give piecewise-linear support functions.

For each \(z\), define the four open sign regions by \(x+A(z)\) and \(y+B(z)\), where sign index \(0\) means negative and \(1\) positive. On every one of their \(x,y\) slices the function \(h_P\) is affine by (2), so convexity of both summands forces \(h_Q\) affine there, with coefficients \(a_{ij}(z),b_{ij}(z)\). Each coefficient is locally constant in \(z\): near fixed \(z_0\) choose a single small rectangle of \((x,y)\) that stays in this sign slice. Differences of support values at two fixed pairs of points show the coefficients continuous in this neighborhood, and each slope is in the finite set of corresponding vertex coordinates of \(Q\). Thus the two coefficients are independent of \(z\), since \(U^*\) is connected.

Continuity across \(x=-A(z)\) with \(y+B(z)\) of a fixed strict sign gives equality of the two \(y\)-slopes on either side (the identity holds on an open \(y\)-ray). The same reasoning across \(y=-B(z)\) gives equality of the \(x\)-slopes. Thus the slopes are \(\alpha_i,\beta_j\), and with \(\lambda_x=\alpha_1-\alpha_0\), \(\lambda_y=\beta_1-\beta_0\), another comparison of constant terms on the walls gives the full formula
\[
h_Q(x,y,z)=\alpha_0 x+\beta_0 y+C(z)+
      \lambda_x(x+A(z))_++\lambda_y(y+B(z))_+.
\tag{3}
\]
In particular the four intercepts are
\[
C_{ij}(z)=C(z)+i\lambda_x A(z)+j\lambda_y B(z).
\]
Each is a finite convex positively homogeneous function of \(z\): for the convexity inequality along any compact \(z\)-segment choose fixed \(x,y\) deep enough in the appropriate sign slice throughout, and subtract the constant \(x,y\) terms. Homogeneity follows from the homogeneity of \(h_Q,A,B\) by scaling \((x,y,z)\) together with a positive factor. The analogous four intercepts for \(h_R\) satisfy the same properties and sum with these to \(h_{ij}\).

Consequently \(C\) is the support function of a Minkowski summand of the triangle \(T\). A triangle is Minkowski indecomposable, so \(C=\lambda_0 h_{00}+\ell\) for some \(0\le\lambda_0\le1\) and linear \(\ell\). For completeness, a summand has no facet normal not among the triangle's three normals: any planar exposed edge persists on adding another face. A possible nontrivial segment would contribute two opposite exposed-edge normals, which the triangle lacks. A two-dimensional summand has the same three normals, and is a translate of a positive dilate; a point is the zero dilate.

At the outward normal \(-u_2\) to edge \(a\) of \(T\), \(h_{00}\) is not differentiable, whereas \(h_{10}\) is linear on some neighborhood (the supporting endpoint of \([0,c]\) is unique). Two convex functions whose sum is locally affine are each locally affine. It follows that \(C_{10}\) is differentiable there. Since
\(C_{10}=(\lambda_0-\lambda_x)h_{00}+\lambda_x h_{10}+\ell\), we obtain \(\lambda_x=\lambda_0\). At the outward normal \(-u_1\) to edge \(c\) the supporting vertices of \([0,a]\) and \([0,b]\) are unique, so the same argument with \(C_{01}\) gives \(\lambda_y=\lambda_0\). Substitution in (3) gives \(h_Q=\lambda_0 h_P+\alpha_0 x+\beta_0 y+\ell(z)\). Thus every summand is a translate of a scalar dilate. The property persists under each invertible \(L_t\), ruling out a nontrivial Minkowski flex.

## 3. The three-dimensional boundary

Suppose a full \(3\)-polytope \(M\) admits a nontrivial affine flex \(T_t M+v_t\), normalized at \(t=0\). At some time \(T_t^\top T_t-I\ne0\), else all motions are Euclidean isometries. The associated nonzero real quadratic form \(q\) vanishes on all edge displacements. Since they span the ambient space, \(q\) cannot be semidefinite (its zeros would lie in its kernel). If \(q\) is nonsingular indefinite, its signature is \((2,1)\) or \((1,2)\), so no two-plane is totally isotropic. Every face plane therefore has at most two null lines. A convex polygon whose edges use at most two line directions is a parallelogram: distinct parallel edges can only have opposite orientations, and closure forces opposite sides equal. By the classical characterization of zonotopes by centrally symmetric \(2\)-faces (McMullen's zonotope characterization), \(M\) is a zonotope.

It remains to consider \(q\) of split rank two. By an invertible linear coordinate change write \(q(X,Y,Z)=XY\). Projection of \(M\) onto the \((X,Y)\)-plane is a nondegenerate rectangle: each exposed edge of the projection lifts to an exposed face of \(M\), one of whose edges projects nontrivially onto the exposed segment (the face graph is connected and its vertex projections are not all equal). Thus each projected edge is axis parallel. Write the fibers over that rectangle as \([l(X,Y),u(X,Y)]\) in the \(Z\)-coordinate. The upper and lower endpoint functions are continuous piecewise-affine and concave/convex, respectively. Indeed one may write them as the minimum/maximum of the affine bounds coming from the nonvertical facets; vertical facets only restrict the base. The boundaries between their two-dimensional affine pieces come from projected edges of \(M\), so are horizontal or vertical.

It follows that \(u(X,Y)=u_1(X)+u_2(Y)\). To see this without assuming a rectangular subdivision is a global grid, exclude the finitely many \(X\)-coordinates of vertical piece boundaries, all projection vertices, and the rectangle's left and right endpoints. For each other \(X\), the vertical base line crosses only horizontal piece boundaries, where continuity of neighboring affine functions forces equality of their \(X\)-slope. Thus \(\partial_X u\) is constant along the entire line except for its finitely many breakpoints, and is independent of \(Y\) at almost every \((X,Y)\). Integrating piecewise-affine functions along horizontal lines (or first along almost every horizontal line and using continuity) gives the separation, with each \(u_i\) concave. The same proof gives \(l=l_1+l_2\) with each \(l_i\) convex. As
\(\min_X(u_1-l_1)+\min_Y(u_2-l_2)\ge0\), add a constant to \(u_1\) and subtract it from \(u_2\) so that both individual differences are nonnegative. Then \(M\) is exactly the Minkowski sum of the planar polygons between \(l_1,u_1\) in \(Y=0\) and between \(l_2,u_2\) in \(X=0\). Both have positive extent in their own respective base coordinate. Undoing the initial linear change preserves this nontrivial decomposition.

Finally, for any decomposition of a polytope as \(M=M_1+M_2\), every edge direction of either summand occurs in \(M\): choose a generic covector in the relative interior of the edge normal cone, which is relatively open in the hyperplane perpendicular to that edge. Avoid normal walls of the other summand not contained in that hyperplane. The exposed face of the other summand is then a point or a parallel edge, and the sum exposes an edge of \(M\) in the direction sought. Thus the given affine flex carries the displayed summands through individual edge-length-preserving motions (each combinatorics is fixed by the affine map). A three-dimensional zonotope can likewise be split into a segment and the sum of the other segments. This explains why dimension four is the first dimension at least three with an affine flex that is not a Minkowski flex.
