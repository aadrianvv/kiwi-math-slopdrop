# Sharp spherical covering for an entire product-of-simplices combinatorial class

Research manuscript, 17 December 2026. Independent proof audit passed; literature priority remains provisional.

Let \(P\subset\mathbb R^d\) be a convex polytope containing the origin-centered unit ball. Suppose its **face lattice**, not its affine geometry, is the Cartesian product \(\Delta^{d_1}\times\cdots\times\Delta^{d_q}\), where \(d_i\ge1\) and \(\sum_i d_i=d\). Label the facets by blocks \(i\), with \(d_i+1\) facets in block \(i\), and write their halfspaces as \(v_{i,a}\cdot x\le1\), \(0\le a\le d_i\). Ball containment gives \(\|v_{i,a}\|\le1\). Set \(b_i=(d_i+1)^{-1}\sum_a v_{i,a}\).

**Theorem.** For every enclosing-ball center \(z\in\mathbb R^d\),
\[
 \max_{x\in P}\|x-z\|^2
       \ \ge\ \|z\|^2+\sum_{i=1}^{q}\frac{d_i^2}{1-\|b_i\|^2}
       \ \ge\ \|z\|^2+\sum_{i=1}^{q}d_i^2.                       \tag{1}
\]
All \(\|b_i\|<1\). Equality with \(\|z\|^2+\sum_i d_i^2\) is possible exactly for \(z=0\) and a product of regular unit-inradius simplices in mutually orthogonal subspaces, all centered at the origin. In particular, after recentering at the center of a largest inscribed ball and scaling it to radius one, the sharp circumradius-to-inradius ratio, allowing the two sphere centers to be different, is \((\sum_i d_i^2)^{1/2}\).

For the spherical formulation, let \(V\) be \(d+q\) distinct centered unit directions, meaning points of \(\mathbb S^{d-1}\), not a condition on their arithmetic mean. Assume \(0\in\operatorname{int}\operatorname{conv} V\) and its polar has this face lattice. Then the optimal covering radius over that entire combinatorial class is
\[
             \arccos\big((\textstyle\sum_i d_i^2)^{-1/2}\big),
\]
achieved only by mutually orthogonal centered regular simplex blocks. Among these product types with fixed \(d,q\), the optimal dimensions are the balanced \(d_i\)'s (differing by at most one). This is a face-lattice case of the Böröczky–Wintsche conjecture, not a result for all configurations of \(d+q\) points.

## 1. Corner equations and the determinant sign

In an auxiliary Euclidean space \(\mathbb R^{d_i}\) for each block choose the vertices \(u_{i,a}\) of a regular unit simplex, so \(\sum_a u_{i,a}=0\) and \(u_{i,a}\cdot u_{i,a'}=-1/d_i\) for \(a\ne a'\). Let \(A_i:\mathbb R^d\to\mathbb R^{d_i}\) be the unique map with \(v_{i,a}=A_i^Tu_{i,a}+b_i\); the only relation among the \(u_{i,a}\)'s is their zero sum. Let \(A\) denote the square stacked matrix with row blocks \(A_i\). The tight-frame identity for the regular simplex (from its Gram matrix) gives
\[
  \frac{\|A_i\|_F^2}{d_i}
    =\frac{1}{d_i+1}\sum_a\|v_{i,a}-b_i\|^2
    =\frac{1}{d_i+1}\sum_a\|v_{i,a}\|^2-\|b_i\|^2
    \le 1-\|b_i\|^2.                                           \tag{2}
\]

The product face lattice has one corner \(x_s\) for each tuple \(s=(s_1,\ldots,s_q)\) of omitted facets, \(0\le s_i\le d_i\). Exactly the other facets are active there. Put \(y_i=-d_i u_{i,s_i}\), let \(y\in\mathbb R^d\) be the vector of all blocks, and set
\[
       M(s)=A+\sum_i \widetilde y_i b_i^T ,
 \qquad M(s)x_s=y,                                              \tag{3}
\]
where \(\widetilde y_i\in\mathbb R^d\) is \(y_i\) placed in slot \(i\). To see (3), the active equations in block \(i\) are \(u_{i,a}\cdot A_i x_s=1-b_i\cdot x_s\) for \(a\ne s_i\). The active \(u_{i,a}\)'s form a basis, and \(u_{i,a}\cdot y_i=1\) for precisely these \(a\). Also \(M(s)\) is invertible: multiplying on the left by the block-diagonal matrix \(U(s)\) of active reference simplex row normals gives the matrix \(N(s)\) of active original facet rows, which are independent at a simple vertex.

Every \(\det M(s)\) has the same nonzero sign. It suffices to check adjacent corners (differing in the omitted facet of a single block), since the product graph is connected. Order corresponding shared rows of \(N(s),N(s')\) identically, placing the single exchanged row in the same slot. For \(h=x_{s'}-x_s\), all shared rows vanish on \(h\) and span its perpendicular hyperplane. The nonshared active row at \(s\) evaluates strictly negatively on \(h\), since that facet is inactive at \(s'\); the incoming row at \(s'\) evaluates strictly positively. By linearity in the exchanged row, \(\det N(s)\) and \(\det N(s')\) with these row orders have opposite signs. The reference matrices \(U(s),U(s')\) have the same sign change: the new reference row is minus the replaced reference row minus the sum of the common rows in that block. Thus the quotient \(\det N(s)/\det U(s)=\det M(s)\) keeps its sign, independent of the temporary order.

## 2. A positive corner measure with an exact cross-moment

Choose the \(s_i\)'s provisionally independent and uniform, and denote this averaging by \(\mathbb E_0\). Then \(\mathbb E_0 y_i=0,\ \mathbb E_0(y_i y_i^T)=d_i I_{d_i}\). The determinant of the rank-one update matrix (3) is affine in the whole vector \(y_i\) with all other blocks fixed, since terms using two columns from the same rank-one update vanish. Thus
\(\mathbb E_0\det M(s)=\det A\), and the common nonzero sign proves that \(A\) is invertible. Define a probability law on corners by
\[
       \mathbb E_w F
         =\mathbb E_0\!\left[\frac{\det M(s)}{\det A}\,F\right].
                                                                  \tag{4}
\]
This is positive. Equivalently its masses are proportional to the volumes of the simplices in the polar spanned by the origin and the corresponding active original normals, since \(|\det U(s)|\) is constant.

By Cramer's rule, each coordinate of \(\det M(s)\,x_s\) is the determinant after replacing one column of \(M(s)\) by \(y\). This numerator is **also** separately affine in each block \(y_i\): the base matrix is \(A\) with replaced column zero, and each block's update still has rank one, with entry \(1\) in the replacement column of its row-vector factor. Averaging over all blocks gives the zero determinant with zero column. Averaging only over all blocks except \(i\) sets them to zero in the multilinear numerator; the remaining update contributes just its replacement column \(\widetilde y_i\), as terms updating other columns at the same time vanish and the base column is zero. Hence the conditional numerator vector is \(\det A\,A^{-1}\widetilde y_i\). In (4) this proves the two identities
\[
 \mathbb E_w x_s=0,\qquad
 \mathbb E_w[x_s y^T]=A^{-1} D,\qquad
 D=\operatorname{diag}(d_1I_{d_1},\ldots,d_qI_{d_q}).              \tag{5}
\]
The independence referenced here is the **uniform law** \(\mathbb E_0\); the probability law \(\mathbb E_w\) need not have independent blocks.

## 3. Spectral Jensen and the sharp radius

Let \(G=AA^T\succ0\) and \(O=A^{-1}G^{1/2}\), an orthogonal matrix. Thus \(O^TA^{-1}=G^{-1/2}\). For each \(i\), combine (5) with \(\|y_i\|=d_i\) to get
\[
 \mathbb E_w[(O^T x_s)_i\cdot y_i]
       =d_i\,\operatorname{tr}_i(G^{-1/2}),\qquad
 \mathbb E_w\|(O^Tx_s)_i\|^2\ge
             \operatorname{tr}_i(G^{-1/2})^2,                   \tag{6}
\]
where \(\operatorname{tr}_i\) is the trace on the diagonal block \(i\) and the bound is Cauchy–Schwarz. For each coordinate \(a\) in that block, spectral Jensen for the strictly convex function \(t\mapsto t^{-1/2}\) gives \((G^{-1/2})_{aa}\ge G_{aa}^{-1/2}\). Applying scalar Jensen to the \(d_i\) diagonal entries and then using (2) gives
\[
 \operatorname{tr}_i(G^{-1/2})\ge
       \frac{d_i}{\sqrt{\operatorname{tr}_i(G)/d_i}}
       \ge\frac{d_i}{\sqrt{1-\|b_i\|^2}} .
\]
Each denominator is positive by (2) and invertibility of \(A\). Sum (6) and use \(\mathbb E_w x_s=0\), obtaining (1) from
\(\max_s\|x_s-z\|^2\ge\mathbb E_w\|x_s-z\|^2=\|z\|^2+\mathbb E_w\|x_s\|^2\).

If the final bound is attained, all \(b_i\) are zero and equality holds in (2) and each Jensen inequality. Equality in the coordinate spectral Jensen means each coordinate unit vector is an eigenvector of \(G\); the scalar and trace equalities give all its eigenvalues \(1\). Hence \(A\) is orthogonal. The facet rows are exactly \(A_i^Tu_{i,a}\), and \(P\) is the claimed orthogonal product. All corners then have norm \((\sum d_i^2)^{1/2}\); if \(z\ne0\), at least one corner has strictly negative dot product with \(z\), since their convex hull contains \(0\) in its interior. Thus equality forces \(z=0\), and the product at \(z=0\) does attain equality.

For the spherical corollary the polar radial function in a unit direction \(p\) equals \(1/\max_{v\in V} p\cdot v\). The cosine of the covering radius is the minimum of this denominator over \(p\), so use (1) with \(z=0\). If the primal hull does not contain \(0\) in its interior, separation already gives covering radius at least \(\pi/2\). Balancing the integer dimensions decreases their squared sum whenever two differ by at least two.

## 4. Exact prior and strict scope

[Böröczky–Wintsche (2003), Conjecture 1.3 and Theorem 1.4](https://link.springer.com/chapter/10.1007/978-3-642-55566-4_10) give the unrestricted balanced orthogonal simplex conjecture and the unrestricted two-factor case; the one-factor case is classical. [Litvak–Sonnleitner–Szczepanski (2026)](https://link.springer.com/article/10.1007/s00454-025-00812-8) restate the conjecture. For the all-line case \(q=d\), [Zong (1994), as recorded in his 2005 Problem 8.1](https://math.uchicago.edu/~shmuel/AAT-readings/Combinatorial%20Geometry%2C%20Concentration%2C%20Real%20Algebraic%20Geometry/Zong%2C%20unit%20cubes.pdf#page=26) asks the centered lower bound without the combinatorial hypothesis; [Dalla–Larman–Mani-Levitska–Zong (2000), Theorem 6](https://link.springer.com/content/pdf/10.1007/s004540010032.pdf#page=9) handles dimension four. [Borodachov (2022), §1 and Theorem 2.2](https://arxiv.org/abs/2210.12472) explicitly explains why the spherical area argument covers any primal hull with at most \(2^d\) simplicial facets after triangulation (including the combinatorial cross-polytope), and singles out antipodal sets. Thus the unquantified centered all-line covering result is **not** a new claim.

For intermediate block sizes, [Hare–Jarry-Bolduc–Planiden (2023), §3.2 and Theorem 33](https://link.springer.com/article/10.1007/s11590-023-01973-2) give the optimum over orthogonally structured positive bases. The [November 2026 direct-sum manuscript, Theorems 3.1, 7.1, 8.2](https://github.com/ipitchford/direct-sum-positive-bases/blob/main/manuscript.tex) proves the optimum for algebraically complementary minimal positive-basis blocks, local optimality among all configurations, and a bound for sequential shifts in the convex hull of earlier blocks. It also uses averaging over polar corners; its direct-sum law consists of independent barycentric choices. Our claim is global over every combinatorial realization of the product, including configurations that are not positive bases at all, and the moment law (4) does not assume any linear splitting or admissible shift order. Its quantitative defect depends on the unweighted actual facet means, not the previously used shifts.

Strictness of the distinction: for \(q\ge2\) the product combinatorial type persists under small perturbations of its unit normals. In a simple bounded realization this follows from strict inactive slacks at each old vertex, stability of the old invertible active matrices, and a uniform enclosing ball for nearby halfspace systems. A hypothetical new active set has a subsequential feasible limit with the same \(d\) original active facets, hence is the old active set by simplicity. Generic nearby perturbed normals have every set of at most \(d\) linearly independent. They cannot admit any of the cited complementary or sequential decompositions, because an unshifted first block in \(q\ge2\) requires a positive dependence on at most \(d\) normals. Nor are we confined to any small neighborhood of the regular product: replace the block-1 normals by \(\sqrt{1-t^2}\,u_{1,a}+t e\), \(0<t<1\), where \(e\) is one of the block-2 normals, and leave the other blocks regular. Over each point \(x'\) of the standard product of the other blocks, the block-1 section is its standard simplex scaled by \((1-t\,e\cdot x')/\sqrt{1-t^2}>0\). All original active label patterns persist, so the polar remains a combinatorial product, but the block-1 unit normals approach one another as \(t\uparrow1\). At each fixed \(t\) one may make a further generic small unit-normal perturbation as above. This family therefore goes globally outside the earlier direct-sum and sequential hypotheses. No result here forces an arbitrary optimal covering to have a product polar.

## 5. A small-facet-mean criterion without assuming the face lattice

Let a full-dimensional bounded \(P\supset B(0,1)\) have \(d+q\) facets, partitioned in any way into blocks of \(d_i+1\) normalized facet rows \(v_{i,a}\) as before, with \(\sum_i d_i=d\). Then either \(P\) actually has the product face lattice with these blocks, or
\[
           \max_{x\in P}\|x\|\ \ge\ 1/\max_i\|b_i\|.             \tag{7}
\]
The right-hand side is interpreted as infinite if all block means vanish, in which case the nonproduct alternative cannot occur. Indeed, if some vertex has an entire block active, then \(b_i\cdot x=1\) at that vertex. Otherwise every vertex has at most \(d_i\) active facets in each block. It has at least \(d\) active facets with independent normals spanning \(\mathbb R^d\), so it has exactly \(d_i\) in each block and is simple. At any vertex the \(d\) incident edges are obtained by dropping one of these active faces; the other endpoint keeps the remaining \(d-1\) facets and must add the other facet in the same block as the dropped one. This follows since both endpoints have precisely \(d_i\) active in every block, and a distinct vertex cannot have the same active set. Starting from any vertex, every possible omitted-label tuple is therefore reached by edge steps, and no tuple can label two vertices (independence of the active \(d\) normals). This is exactly the product vertex-facet incidence matrix, which determines the face lattice by intersections of facets and their vertex sets. This proves the alternative.

In particular, if some such partition has all \(\|b_i\|<(\sum_j d_j^2)^{-1/2}\), the sharp centered radius lower bound \((\sum_j d_j^2)^{1/2}\) and regular equality classification hold without the face-lattice hypothesis. In the nonproduct branch the inequality is strict. No partition with small enough means is claimed to exist for arbitrary facet-normal sets.