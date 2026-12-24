# Second projection bodies: reduction to full-support smooth factors

Let \(\Pi K\) be the projection body, with \(h_{\Pi K}(u)=|K|_{u^\perp}\) for unit \(u\), and take homotheties after translating the center to the origin. We prove:

1. In every dimension, **each solution of \(\Pi^2K=\alpha K\), \(\alpha>0\), is linearly equivalent to a Cartesian product of intervals, centrally symmetric planar bodies, and fixed bodies in dimensions at least three whose generating measure has full projective support.** Conversely, a product of fixed bodies is fixed. In particular the higher-dimensional factors have \(C^1\) boundaries. In dimension three every solution that is not \(C^1\) is an affine prism, with arbitrary centrally symmetric planar base; in all dimensions \(d\ge3\), failure of \(C^1\) forces a nontrivial product. Full support need not mean a density, and we do not classify the remaining \(C^1\) fixed bodies.
2. In every \(d\ge3\), if a generator direction \(v\) is an atom and deleting it leaves a body \(K_0\) for which the supporting face of \(\Pi K_0\) at \(v\) is a point, then a fixed \(K\) must be a product of a segment in that direction and a lower-dimensional factor. As a different consequence, **no fixed body has generating measure equal to an atomic part plus a nonzero hyperplane-null part with both parts present.** More generally, if a fixed generating measure has any nonzero hyperplane-null submeasure, every plane spanned by two of its atoms must carry a nonzero nonatomic component of that measure.

## 1. The incidence closure forced by a second iterate

Write \([v]\) for the direction of a unit vector \(v\) in real projective space. An origin-centered zonoid has its unique generator measure \(\mu\) in the normalization
\[
 h_K(u)=\int |\langle u,v\rangle|\,d\mu([v]).
\]
A fixed body is automatically such a zonoid, since every projection body is one (Cauchy's formula). If \(\nu\) generates \(\Pi K\), then
\[
 \nu=\frac{2^{d-1}}{(d-1)!}
 \int \|v_1\wedge\cdots\wedge v_{d-1}\|\,
 \delta_{[* (v_1\wedge\cdots\wedge v_{d-1})]}\,
 d\mu([v_1])\cdots d\mu([v_{d-1}]).
 \tag{1}
\]
Here \(*\) takes a \((d-1)\)-vector to its normal, and a vanishing wedge contributes zero. For discrete \(\mu\), this is the projected-zonotope determinant formula, with ordered rather than unordered tuples. General \(\mu\) follows by approximation: integrated against a continuous test function the weighted integrand extends continuously by zero on dependent tuples, and the projection volumes converge with the zonoids. Let \(S\) be the closed support of \(\mu\), and \(S'\) the closure of normals to \(d-1\) independent directions in \(S\). Then \(\mathrm{supp}\,\nu=S'\): an independent tuple in \(S\) has product neighborhoods of positive mass, and the wedge weight is positive there. The fixed equation gives \(S''=S\).

Call a linear subspace \(S\)-spanned if a basis can be taken from its directions in \(S\). If \(U\) is \(S\)-spanned, extend a basis of \(U\) to a basis of \(\mathbb R^d\) in \(S\). In the orthogonally dual basis, every vector is normal to \(d-1\) of the primal basis vectors; the dual vectors corresponding to the added primal vectors form a basis of \(U^\perp\) in \(S'\). In particular \(S'\) spans the whole space. Given two \(S\)-spanned subspaces \(U,W\), their annihilator sum \(U^\perp+W^\perp\) is \(S'\)-spanned. Applying the same argument with \(S'\) and \(S''=S\) proves
\[
 U\cap W=(U^\perp+W^\perp)^\perp\quad\text{is \(S\)-spanned.}
 \tag{2}
\]
This includes zero spaces; a one-dimensional intersection therefore puts its direction in \(S\).

## 2. The closed real incidence system and factorization

Take a basis \(e_1,\ldots,e_d\) in \(S\), not necessarily orthonormal. Connect indices \(i,j\) if some direction in \(S\) has both coordinates nonzero. Each point's coordinate support is contained in one connected component. Also, for any edge \(ij\), a direction with precisely its two nonzero coordinates belongs to \(S\): if \(p\) witnesses that edge, intersect \(\operatorname{span}\{p,e_s:s\ne i,j\}\) with \(\operatorname{span}(e_i,e_j)\) and use (2).

We use an elementary three-dimensional step. Suppose independent \(a,b,c\) have directions in \(S\), and \(S\) includes two mixed directions \([a+r b]\), \([b+s c]\) with \(rs\ne0\). Intersect the line-spans of \(a+rb,c\) and \(a,b+sc\) in the projective plane. The resulting direction \([a+rb+rs c]\) belongs to \(S\) by (2). Rescale these three basis vectors and choose them as the coordinate directions: we have the three coordinate points and \([1:1:1]\). In the affine chart \(z=1\), they supply the origin, horizontal and vertical directions at infinity, and \((1,1)\). Projecting that point supplies \((1,0)\), \((0,1)\); the diagonal through the origin and \((1,1)\) and the one joining the two axis unit points supply the slope \(+1,-1\) directions at infinity. From \((t,0)\), project vertically to \((t,1)\), then use the two diagonals to construct \((t\pm1,0)\). From \((t,0),(u,0)\), intersect their opposite diagonals and project vertically to construct \(((t+u)/2,0)\). (If \(t=u\), nothing is needed.) All dyadic numbers on the horizontal axis follow; the slope \(-1\) lines transfer them to the vertical axis, and horizontal/vertical intersections give the dyadic grid. Every construction uses (2) on two distinct projective lines. Closure gives the entire real projective plane, including its line at infinity.

A component of order at least three has a path of length two, so the step fills a three-dimensional subspace \(U\) spanned by three of its basis vectors. To attach the next coordinate \(e_j\) adjacent to a coordinate \(e_i\) already in \(U\), note that for every \(a\in U\) independent of \(e_i\) there is a mixed direction in \(\operatorname{span}(a,e_i)\) since the entire \(\mathbb P(U)\) is filled; there is also a mixed direction for \(e_i,e_j\). Thus the step fills \(\mathbb P(\operatorname{span}(a,e_i,e_j))\). The directions with their \(U\) part parallel to \(e_i\) are included in any such plane, and all other directions in \(U+\mathbb R e_j\) lie in a plane with \(a\) equal to their \(U\) part. Connectedness completes the induction. Therefore \(S\) is supported in a union of complementary coordinate subspaces, and on each subspace of dimension at least three it is the entire projective space.

Restrict \(\mu\) to the subspaces. Their zonoids are full dimensional within their respective summands (their measure supports contain the basis directions), and their Minkowski sum is \(K\). After a linear change of coordinates this is the orthogonal product \(K=\prod K_i\). Linear changes preserve fixedness since \(\Pi(AK)=|\det A| A^{-T}\Pi K\). Put \(d_i=\dim K_i\), \(v_i=|K_i|_{d_i}\), \(v=\prod_i v_i\). On such a product the surface area measure has contributions from the individual factor normals, with each multiplied by the volume of the other factors. Indeed, almost every point of its boundary belongs to a product of just one factor boundary with interiors of the others; the pieces with two or more factor boundaries have zero \((d-1)\)-measure. Thus
\[
 \Pi K=\prod_i a_i\Pi_{d_i}K_i,\qquad a_i=v/v_i.
 \tag{3}
\]
In dimension one use \(\Pi_1 I=[-1,1]\). Write \(u_i=|\Pi_{d_i}K_i|_{d_i}\) and \(U=|\Pi K|\). The \(i\)-th factor of the next iterate is \(U/(a_i u_i)\) times \(\Pi_{d_i}^2K_i\). In particular if the product is fixed each factor is fixed. Conversely, the scalar of any fixed factor is \(u_i/v_i\): by Cauchy's formula and symmetry of the double integral, in any dimension \(m\ge2\) one has \(V(A[m-1],\Pi B)=V(B[m-1],\Pi A)\). Set \(A=\Pi K_i,\ B=K_i\); in dimension one the normalization gives the same scalar directly. Thus if all factors are fixed, their product has a common scalar \(U/v\). In dimension two \(\Pi_2 K_i\) is twice the \(90^\circ\) rotation of a centered symmetric \(K_i\), so every symmetric planar body is fixed.

If a factor's generator support is full, \(h_{K_i}\) is strictly subadditive on pairs of nonzero vectors that are not positively proportional: there is an open set of directions on which the two dot-products have opposite signs. Thus its polar is strictly convex, equivalently \(K_i\) has a unique supporting hyperplane at every boundary point, and a convex boundary with this property is \(C^1\). A nontrivial product has points with two different supporting hyperplanes (take a support point in each of two factors). This proves the first statement. In the finite-support case it recovers the earlier polytopal classification, not a new polytopal result.

## 3. A stationary obstruction to an isolated generator

Let a unit direction \(v\) have generator atom \(w>0\). Delete the atom to form \(K_0\), and let \(K_t=K_0+t[-v,v]\). Set \(b=|K_0|_{v^\perp}>0\), so \(V_d(K_t)=V_d(K_0)+2bt\). By the same volume increment for projections,
\[
 \Pi K_t=H+tQ,\quad H=\Pi K_0,\quad
 Q=2\Pi_{v^\perp}(K_0|v^\perp)\subset v^\perp,\qquad
 \mathrm{width}_v(H)=2b.
 \tag{4}
\]
Here the projection body in \(v^\perp\) is made in that Euclidean space. For a unit test direction \(u\not\parallel v\), the increase in brightness per unit \(t\) is \(2\|v|u^\perp\|\) times the \((d-2)\)-projection volume of \(K_0\) in \((\mathrm{span}\{u,v\})^\perp\). This is \(h_Q(u)\), and both sides vanish for \(u\parallel v\). Since \(b>0\), \(Q\) is full dimensional in \(v^\perp\).

At a fixed body \(K=K_w\), variation in any Minkowski direction \(L\) gives
\[
 \left.\partial_s V_d(\Pi(K+sL))\right|_{0^+}
 =(d-1)\alpha\left.\partial_s V_d(K+sL)\right|_{0^+}.
 \tag{5}
\]
To see this, use the mixed projection body given by Cauchy's formula with the mixed surface area measure. The left derivative is \(d(d-1)V(\Pi K[d-1],\Pi(K[d-2],L))\). Exchange the two surface area measures in its Cauchy double integral to get \(d(d-1)V(K[d-2],L,\Pi^2K)\), which implies (5). No differentiability of the original body is required. Taking the segment \(L=[-v,v]\), (5) says \(\partial_t V_d(H+tQ)|_w=(d-1)\alpha\cdot 2b\).

Assume \(F_H(v)\) is a point. Then \(F_{H+wQ}(v)=F_H(v)+wQ\), with area \(w^{d-1}|Q|_{d-1}\). In our projective generator normalization the mass of \([v]\) for \(\Pi(H+wQ)\) is that area: the factor \(1/2\) in Cauchy's sphere formula combines the two equal opposite facet areas. Fixedness therefore says \(\alpha=w^{d-2}|Q|_{d-1}\). The highest-order term of \(V_d(H+tQ)\) is \(2b|Q|_{d-1}t^{d-1}\). This follows by slicing \(H+tQ\) at heights along \(v\), since its slices are those of \(H\) plus \(tQ\), and scaling the \((d-1)\)-dimensional slices by \(t^{-1}\) gives a uniformly bounded family converging to \(Q\) for each nonempty slice. All polynomial coefficients are nonnegative mixed volumes. If \(K_0\) were full dimensional, so would \(H\) be, giving a strictly positive linear coefficient (compare \(H\) with an inscribed ball and \(Q\) with a nonzero segment). For \(d\ge3\) this is a lower-order term and makes the derivative at \(w\) strictly larger than \((d-1)w^{d-2}|Q|_{d-1}\cdot2b\), contradicting (5). Therefore \(K_0\) is \((d-1)\)-dimensional, and its linear span is complementary to the segment since \(K\) is full dimensional. This proves the isolated-generator assertion.

## 4. Mixed diffuse and atomic generators

A measure on projective space is *hyperplane-null* if it gives zero mass to each projective hyperplane. For a nonzero finite hyperplane-null measure in a real vector space of dimension \(m\), \(m-1\) independent draws span a hyperplane almost surely, and their normal distribution, even with the wedge weight in (1), is itself hyperplane-null. Indeed, for any fixed nonzero \(x\), the output belongs to \(x^\perp\) exactly when \(x\) belongs to the span of the draws. The fixed vector \(x\), together with the draws successively, is independent almost surely: the current proper linear span has zero measure. This includes \(m=1\) under the zero-tuple convention.

If the generator has just one atom and its nonzero remainder is hyperplane-null, the preceding observation with \(x=v\) shows that the generator of \(\Pi K_0\) gives no mass to \(v^\perp\). Consequently its support function is differentiable at \(v\) (differentiate under the integral off the null equator by dominated convergence), so \(F_H(v)\) is a point. But the hyperplane-null nonzero remainder gives \(K_0\) full dimension, contradicting Section 3.

If \(v_1,v_2\) are distinct atom directions and the generator has a nonzero hyperplane-null submeasure \(\rho\), set \(P=\operatorname{span}(v_1,v_2)\). Formula (1) shows \(\nu\) dominates a nonzero measure \(\nu_P\) supported in \(P^\perp\), obtained by using these two atoms and \(d-3\) draws from \(\rho\). The projected directions of \(\rho\) in \(P^\perp\) remain hyperplane-null there, since the inverse image of any proper hyperplane under projection is a proper hyperplane. The wedge formula reduces to the wedge of these projections in \(P^\perp\) times the nonzero two-atom wedge weight (with the projection lengths included). The observation above thus makes \(\nu_P\) hyperplane-null relative to \(P^\perp\). Also \(\nu\) dominates a nonzero ambient hyperplane-null measure \(\nu_D\) from \(d-1\) draws from \(\rho\).

In computing the next generator, use \(d-2\) draws from \(\nu_P\) and one from \(\nu_D\). The former span \(P^\perp\) almost surely, and the latter is outside \(P^\perp\) almost surely. The weighted output is a nonzero measure supported on \(\mathbb P(P)\), with no atoms: an atom at a chosen \([x]\in\mathbb P(P)\) would require the last direction in \(x^\perp\), a null event. As the next generator is \(\alpha\mu\), this proves the necessary nonatomic contribution on every such plane. In particular a generator consisting solely of atoms plus a hyperplane-null remainder cannot have two atoms, and the single-atom case has already been excluded.

## Sources and scope

The structural reduction concerns the ordinary projection body, the last-order case discussed under [Gardner’s *Geometric Tomography*, Problem 4.4, author update p. 10](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=10). It does not settle the proposed classification of the smooth factors, nor the intermediate operators.

[Weil, *Über die Projektionenkörper konvexer Polytope*, Arch. Math. 22 (1971), 664–672](https://doi.org/10.1007/BF01222633) proved precisely the polytope classification into products of centrally symmetric polygons and segments. [Saroglou–Zvavitch, *Iterations of the projection body operator and a remark on Petty's conjecture*, §1](https://olympias.lib.uoi.gr/jspui/bitstream/123456789/30805/1/Iterations%20of%20the%20projection%20body%20operator%20and%20a%20remark%20on%20Petty%E2%80%99s.pdf#page=2) state this exact scope and study local convergence near a ball; [Ivaki, *A local uniqueness theorem for minimizers of Petty's conjectured projection inequality*](https://arxiv.org/abs/1610.03796) treats nearby fixed points in a \(C^2\) neighborhood. The result here is a structural reduction for arbitrary fixed bodies and an atom obstruction; neither is a classification of their higher-dimensional smooth factors. Petty's projection-volume minimization, solved in dimension three by [Chen–Feng–Li–Xi–Xu](https://archive.ymsc.tsinghua.edu.cn/pacm_category/01?from=2&show=time&size=10&target=searchaffiliation) and in the remaining dimensions in [the OpenAI Math preprint](https://github.com/openai/math/tree/main/preprints/Pettys-projection-volume-conjecture-in-dimensions-at-least-four-September-24-2026), is distinct from classifying arbitrary solutions of the stationary equation. Recent results for the [polar projection operator](https://arxiv.org/abs/2611.17926) concern a different map.
