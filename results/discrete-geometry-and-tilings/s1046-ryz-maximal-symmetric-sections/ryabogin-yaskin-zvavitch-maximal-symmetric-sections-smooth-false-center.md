# Centrally symmetric maximal sections force central symmetry in the smooth positive-curvature class

Research draft, 19 Dec 2026. **Theorem.** Let \(d\ge3\), and let \(K\subset\mathbb R^d\) be a convex body with \(C^2\) boundary and positive principal curvatures. If in each direction the maximal-volume parallel hyperplane section is centrally symmetric, then \(K\) is centrally symmetric. More precisely all these sections have one common center. No congruence, common maximal volume or concurrency assumption is used.

This answers [Ryabogin–Yaskin–Zvavitch, §8 Question 17](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=9) in the \(C^2_+\) class; Question 17 is literally phrased for arbitrary convex bodies, which is not asserted here. It differs from §8 Question 16, which permits general continuously chosen symmetric sections, not necessarily maximal. An important antecedent is [Montejano (2004), §1 Theorem 1.2](https://www.matem.unam.mx/~luis/pdfs/keldish.pdf#page=2): in \(\mathbb R^3\), a strictly convex body is symmetric if it has a centrally symmetric 2-cycle of sections. The literal 2-cycle assumption requires that the odd continuous choice of sectional planes meet pairwise inside the body's interior. It is not dropped by the wording of the original theorem, even though several abstracts paraphrase it more loosely. The final concurrent-plane characterization used below is [Makai–Martini–Ódor (2000), Corollary 3.2](https://www.renyi.hu/~makai/maxsect.pdf#page=5); our new step is to force concurrency from maximality and intrinsic central symmetry.

## 1. Differentiability and nondegeneracy of the selected slices

Write \(m=d-1\). For \(u\in S^{d-1}\) and \(s\) strictly between the two supporting heights, set \(A(u,s)=\operatorname{vol}_m(K\cap\{x:\langle x,u\rangle=s\})\). The maximum lies strictly between the supporting heights, as each extreme slice is at most a point. Strict convexity gives strict concavity of \(A(u,s)^{1/m}\) at distinct interior heights: every proper Minkowski average of the two slices is, after re-inserting its height, a compact subset of the interior of \(K\), so the slice strictly contains a uniform parallel enlargement of that average, and Brunn–Minkowski applies.

In a neighborhood of any interior slice choose a smooth orthogonal frame on \(u^\perp\) and a smooth point \(a(u,s)\) in the slice interior (orthogonally project a fixed local interior point onto the varying hyperplane). The radial distances from \(a(u,s)\) to the slice boundary are \(C^2\) in these variables and the radial direction: the radial derivative of a local defining function for \(\partial K\) is nonzero at the boundary, by a supporting-plane separation of the interior reference point from the boundary. Polar integration shows that \(A\) and the slice centroid are \(C^2\).

In fact \(A_{ss}<0\) at its maximum. Fix \(u\) and let \(b(\theta,s)\) be the support function of the orthogonal projection of the section to \(u^\perp\), for \(\theta\in S^{d-1}\cap u^\perp\). Writing \(h=h_K\) for the homogeneous support function gives
\[
 b(\theta,s)=\min_{\beta\in\mathbb R}\{h(\theta+\beta u)-\beta s\},\qquad
 b_{ss}(\theta,s)=-\frac{1}{\partial^2_{\beta\beta}h(\theta+\beta u)}<0.
\]
Indeed \(h\) is \(C^2\) away from zero, its Hessian is positive away from the radial kernel, and \(\theta\ne0\) makes the \(\beta\) direction strictly positive. Existence of the minimizer follows from the interior height and the two linear asymptotes at \(\beta\to\pm\infty\); its stationarity says the support point of \(K\) has height \(s\), proving the equality. The implicit formula is uniform for \(\theta\) on the compact transverse sphere and heights in a sufficiently small compact interval about the maximum \(t=t(u)\). Thus \(b(\theta,t)\ge\frac12[b(\theta,t+\delta)+b(\theta,t-\delta)]+c\delta^2\) for small \(\delta\), uniformly in \(\theta\), for some \(c>0\). The section at \(t\), projected to \(u^\perp\), contains the average Minkowski sum of the projected sections at \(t\pm\delta\), enlarged by \(c\delta^2 B^m\). Applying Brunn–Minkowski to this inclusion gives \((A(u,\cdot)^{1/m})_{ss}(t)<0\), hence \(A_{ss}(u,t)<0\) since \(A_s(u,t)=0\). The implicit function theorem now makes the unique maximizing height \(t(u)\) and its centroid \(c(u)\) both \(C^1\). The maximal-volume function \(M(u)=A(u,t(u))\) is \(C^2\) by the envelope formula, and is positive.

## 2. First variation and vanishing of the even normal slope

Fix \(u\), put \(V=u^\perp\), and let \(B=(K\cap\{\langle x,u\rangle=t(u)\})-c(u)\). The centroid is its symmetry center, so \(B=-B\). For \(w\in\partial B\) let \(\nu(w)\) be its outer unit normal in \(V\). The ambient outer unit normal at \(c+w\) is a positive multiple of \(\nu(w)+q(w)u\), with continuous \(q\): the tangential component does not vanish because the slice crosses the interior of \(K\). Denote by \(q_e,q_o\) the even and odd parts under \(w\mapsto-w\).

For \(v\in V\) write \(D c[u][v]=C v+(p\cdot v)u\), where \(C:V\to V\) and \(p\in V\). Use local smooth orthogonal frames to parametrize the centered sections radially from zero. The component \(\dot w_v\in V\) of the centered boundary point's velocity is odd in \(w\), as the radial profiles are even in every frame. Its normal component is \(-(w\cdot v)u\) by differentiating \(w\cdot u=0\) along the direction curve. Tangency of the sum of the centroid and centered boundary velocities to \(\partial K\) gives
\[
 \nu(w)\cdot(Cv+\dot w_v)+q(w)\,[p\cdot v-w\cdot v]=0. \tag{1}
\]
Parallel infinitesimal motion at fixed \(u\) gives projected boundary normal speed \(-q(w)\) by the same tangency computation with ambient velocity \(u\) plus the in-plane velocity. Height stationarity and ordinary variation of volume therefore give \(\int_{\partial B}q\,dS=0\). Integrating (1), the translation term integrates to zero, and \(\int\nu\cdot\dot w_v\,dS=D_v M\): in the local orthogonal frame this is the usual radial domain volume derivative; an infinitesimal in-plane frame rotation has zero volume derivative. Thus
\[
 \int_{\partial B} q(w)w\,dS=\nabla M. \tag{2}
\]
Subtract (1) at \(w\) and at \(-w\) and use oddness of \(\nu,\dot w_v\). In vector form this is
\[
 C^T\nu(w)=q_e(w)w-q_o(w)p. \tag{3}
\]

Let \(P\) project \(V\) orthogonally to \(p^\perp\) if \(p\ne0\), and be the identity if \(p=0\). Then \(P C^T\nu(w)=q_e(w)P w\). If \(P C^T\) does not surject to the range of \(P\), the points with \(P w\notin\operatorname{range}(P C^T)\) are dense on \(\partial B\): their complement lies in a proper linear subspace of \(V\), and radial projection \(\partial B\to S(V)\) is a homeomorphism. Consequently \(q_e\equiv0\). Otherwise the kernel of \(PC^T\) has dimension at most one, so zeros of \(q_e\) can occur only at the two antipodal boundary points for the two unit normals in that kernel, or at no points if the kernel is zero dimensional. Each normal has a unique support point since \(B\) is strictly convex, and the points are antipodal by symmetry. For \(m\ge3\), the boundary minus these points is connected. For \(m=2\), the two complementary arcs are interchanged by the antipodal map, and \(q_e\) is even. In either case \(q_e\) would have a constant strict sign off its zero set, contrary to \(\int q_e\,dS=\int q\,dS=0\). This rules out the surjective case and proves \(q_e=0\) for every \(u\).

## 3. A rank-one centroid variation would contradict shadow uniqueness

Take the tensor product of (3) with \(w\) and integrate. The divergence theorem gives \(\int_{\partial B}\nu(w)\otimes w\,dS=M\,I_V\); (2) and the previous step give \(\int q_o w\,dS=\nabla M\). Therefore
\[
 C^T=-p\otimes\nabla\log M,\qquad
 Dc[u][v]=(p\cdot v)N(u),\qquad N(u)=u-\nabla\log M(u). \tag{4}
\]
In particular \(u\cdot N=1\). On the open set \(p\ne0\), (3) also gives \(q(w)=q_o(w)=\nu(w)\cdot\nabla\log M(u)\). Thus every ambient normal along the maximal slice boundary is orthogonal to \(N(u)\).

For a nonzero vector \(N\) let its shadow boundary be the set of support points of \(K\) with unit supporting normals in \(N^\perp\) (unique at each supporting normal). At \(p\ne0\) this shadow boundary is **exactly** \(c(u)+\partial B\). One inclusion was just proved. For the other, the projection \(N^\perp\to V\) is a linear isomorphism since \(u\cdot N=1\). Given any nonzero \(n\in N^\perp\), use the direction of its projection as a supporting normal of the section, yielding some \(w\). The ambient normal at \(c+w\) belongs to \(N^\perp\) and has a positive multiple of the same projection, hence is a positive multiple of \(n\). This is the unique support point for \(n\). So the *line* \(\mathbb R N(u)\) determines the affine hyperplane of the section as the affine span of the shadow boundary. Locally the map \(u\mapsto\mathbb R N(u)\) is therefore injective on the set \(p\ne0\): if two such lines coincide, the section planes coincide, and their two unit normals must be equal or antipodal.

On the other hand, (4) makes \(c\) a \(C^1\) map of constant rank one on this open set. By the \(C^1\) constant-rank theorem, in local source and target coordinates \(c\) depends on just one source coordinate and parametrizes a regular curve there. The image line of \(Dc\), namely \(\mathbb R N(u)\), is the tangent line to the curve at \(c(u)\). Thus it is constant along the local \((m-1)\)-dimensional fibers, which contain distinct points since \(m\ge2\). This contradicts local injectivity. Therefore \(p=0\) everywhere and (4) makes \(c(u)\) constant, say \(c_0\).

The point \(c_0\) is interior to \(K\): it is the relative interior centroid of any interior slice, and a supporting plane of \(K\) through it would have to contain that whole section, whose plane instead crosses \(\operatorname{int}K\). All maximizing hyperplanes now pass through \(c_0\). Makai–Martini–Ódor's concurrence theorem gives \(K-c_0=-(K-c_0)\), as required.

In particular, under the same regularity, congruent maximal sections yield a ball. A continuous common congruence type in the tangent hyperplanes is a complete turning, so the template is centrally symmetric by [Montejano's complete-turning theorem](https://ems.press/content/book-chapter-files/28269?nt=1#page=4). The theorem above makes \(K\) centrally symmetric; a constant maximum-volume function is then the spherical Radon transform of \(\rho_K^{d-1}/(d-1)\) after centering, and injectivity on even functions forces \(\rho_K\) to be constant. This is the smooth full-dimensional version of §4 Question 5, not a claim for a nonsmooth nonsymmetric body.
