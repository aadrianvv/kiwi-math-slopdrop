# Exact contact in the three-dimensional second projection inequality

For a full-dimensional centered zonoid \(Z\subset\mathbb R^3\), write \(h_Z(x)=\int_{S^2}|\langle v,x\rangle|\,d\mu(v)\) with its finite even generating measure \(\mu\), and let \(\Pi\) be the ordinary hyperplane projection body. Given \(x\ne0\), projectivize the nonhorizontal support to the affine plane \(\{\langle x,p\rangle=1\}\):
\[
 \mathcal P_x=\left\{v/\langle x,v\rangle:\ v\in\operatorname{supp}\mu,\ \langle x,v\rangle\ne0\right\}.
\]
Then \(\Pi^2Z\subseteq 8|Z|Z\), and **at an individual direction \(x\), equality of support values holds if and only if \(\mathcal P_x\) contains no four points in strictly convex position** (four distinct vertices of their convex hull and no three collinear). In particular \(\max_{x\ne0} h_{\Pi^2Z}(x)/(|Z|h_Z(x))=8\) if and only if there is at least one such direction. Equality of *bodies* still occurs precisely for centrally symmetric cylinders, as previously proved.

This corrects the literal equality clause of [Saroglou (2015), Theorem 1.2](https://www.sciencedirect.com/science/article/pii/S0196885815000354): \(M(Z)\) is defined as the **maximum** of the displayed ratio and the theorem says equality iff \(Z\) is a centrally symmetric cylinder. The [author's arXiv text, p. 4](https://arxiv.org/pdf/1409.4347#page=4) says the same. In the actual equality proof [§4, pp. 11–12, especially lines 856–861 and 913–922 of the PDF extraction](https://arxiv.org/pdf/1409.4347#page=12), the hypothesis is equality **for all** \(x\). That proof concerns full-body equality, not the printed maximum equality. The inequality and the full-body classification are unaffected. The contact criterion below concerns the missing quantifier; it does not address the different lower-inclusion theorem or higher-dimensional nonregular zonoids.

## Exact polarized slack

For four ordered vectors \(v_1,\ldots,v_4\), set \(A_i=(-1)^i\langle x,v_i\rangle\det(v_{\widehat i})\), where the triple determinant keeps original order. Laplace expansion with a repeated row shows \(\sum_i A_i=0\). Define the orientation-independent quantities
\[
 S=\sum_{i=1}^4 |\langle x,v_i\rangle|\,|\det(v_{\widehat i})|,
 \qquad T=\sum_{\{ij\mid kl\}} \big|\det(v_i\times v_j,v_k\times v_l,x)\big|,
\]
where the second sum is over the three unordered pair partitions. The vector triple-product identity gives, for the partition \(12\mid34\),
\[
 \det(v_1\times v_2,v_3\times v_4,x)
 =\det(v_1,v_2,v_4)\langle x,v_3\rangle-\det(v_1,v_2,v_3)\langle x,v_4\rangle
 =-A_3-A_4=A_1+A_2.
\]
Relabeling only changes a common cofactor sign and possibly exchanges the complementary pair, hence \(T=\sum_{j=2}^4 |A_1+A_j|\). This is symmetric in the four positions. Choose an entry of greatest modulus as the first, change all signs if necessary, and now each \(A_1+A_j\ge0\). Their sum is \(2A_1\). Consequently
\[
 T=2\max_i|A_i|\le S,\quad\text{and}\quad
 S>T\ \Longleftrightarrow\ A_1,\ldots,A_4\text{ consist of two positive and two negative entries}.
 \tag{1}
\]
Indeed \(S/2\) equals both the sum of the positives and the magnitude of the sum of the negatives. This also handles every horizontal case with no extra genericity: if any \(\langle x,v_i\rangle=0\), then \(A_i=0\), so at least one sign class has at most one entry and \(S=T\). The same holds for any zero cofactor. Equivalently, if one writes nonhorizontal vectors in the form \((p,1)\) after scaling and horizontal vectors as \((q,0)\), three nonhorizontal vectors give on both sides the sum of the three absolute planar determinants of \(q\) with the three pairwise differences of the \(p\)'s; two give twice the absolute determinant of the two \(q\)'s, and zero or one give zero.

The exact normalization is
\[
 8|Z|h_Z(x)-h_{\Pi^2Z}(x)=\frac{64}{4!}\int_{(S^2)^4}(S-T)\,d\mu^4. \tag{2}
\]
To see it first for a zonotope with segment generators \(a_i v_i\), the volume determinant formula is \(|Z|=(8/3!)\sum_{i,j,k} a_i a_j a_k|\det(v_i,v_j,v_k)|\), using ordered triples. The additional choice of the \(h_Z(x)\) factor is symmetrized over four positions, giving \(64/(3!\cdot4)\) in front of \(S\). The generators of \(\Pi Z\) are \(4a_i a_j(v_i\times v_j)\), \(i<j\), by the planar projection determinant formula. For \(\Pi^2 Z\) the resulting support determinant has scale \(4\cdot4^2=64\). The ordered four-index form has divisor \(2!2!2!=8\) (orders of the two pairs and of each pair). Symmetrizing the three pair partitions divides by another 3, giving \(64/(8\cdot3)\) in front of \(T\). Repeated indices cause no problem: a pair with equal indices, or a duplicated pair, gives zero in its cross determinant; distinct pairs sharing just one index are properly counted. Neither this calculation nor (1) chooses orientations of segment directions. Approximate a general generating measure weakly by finite even measures. The support functions converge uniformly (common Lipschitz bound and pointwise weak convergence), volumes and projection bodies converge in the Hausdorff topology, and the bounded continuous integrands \(S,T\) converge in product integrals. This proves (2) as written.

## Geometric interpretation and the two equality quantifiers

When none of the four factors \(b_i=\langle x,v_i\rangle\) vanishes, put \(p_i=v_i/b_i\). The homogeneous vector dependence \(\sum_i(-1)^i\det(v_{\widehat i})v_i=0\) becomes \(\sum_i A_i p_i=0\), and \(\sum_i A_i=0\) makes it affine. If all \(A_i\ne0\), the four affine points have no collinear triple. For such four points the signed affine relation has a two-against-two partition exactly when the two joining segments cross strictly in their interiors, which is exactly a convex quadrilateral. With any zero determinant strict convex position is impossible. Thus (1) is precisely the strict-quadrilateral test. The gap integrand is nonnegative continuous, so its integral is positive iff it is positive at some support tuple (an open neighborhood of that tuple has positive product measure). This proves the claimed all-zonoid contact classification, including unbounded projective images and purely atomic or diffuse measures.

For comparison, if there are four projective generator directions with all three-element subsets independent, their unique relation \(\sum_i \lambda_i v_i=0\) has every coefficient nonzero. The linear map \(x\mapsto(\lambda_i\langle x,v_i\rangle)_{i=1}^4\) has rank three and image the zero-sum subspace. Choose, for instance, the value \((1,1,-1,-1)\). The contact criterion then gives strict inequality at that direction. If no such four directions exist, choose three noncollinear points \(A,B,C\) in the projective support; there are three by full dimension. Every other point lies on one of the three joining lines or would give four points with no collinear triple. Points \(D,E\) in the interiors of two different sides in the sense of excluding the original projective endpoints, say \(D\in AB\setminus\{A,B\}\) and \(E\in AC\setminus\{A,C\}\), would make \(B,C,D,E\) another such four. Hence all extras belong to a single projective line. In vector terms the generator support is in a two-dimensional linear plane plus a transverse one-dimensional line. The zonoid is then an affine product of a planar zonoid and a segment, a centrally symmetric cylinder. Conversely for that support every projective image in the criterion is collinear except at most one point, so all directions are equality directions. This supplies a direct proof of the already known full-body statement, not an additional novelty claim.

## Explicit noncylindrical maximum contact

A small example is \(Z=[-1,1]^3+[-(1,1,1),(1,1,1)]\). Its four generator directions have all triples independent, so it is not a cylinder. At \(x=e_1\) only two distinct projective points remain; thus it attains 8 there. For another direct numeric witness, take the graphic \(K_4\) zonotope with generators \(e_1,e_2,e_3,e_1-e_2,e_1-e_3,e_2-e_3\) and unit segment weights. Sixteen triples have determinant of magnitude one and four have determinant zero, so \(|Z|=128\), and \(h_Z(e_1)=3\). The fifteen pair cross products project to \(e_1^\perp\), up to sign, in the directions \(0,e_2,e_3,e_2+e_3\) with counts \(3,4,4,4\), and no further scale factors. Thus 48 of the \(\binom{15}{2}\) projected determinants have magnitude one and the rest vanish. The support value is \(h_{\Pi^2Z}(e_1)=64\cdot48=3072=8\cdot128\cdot3\). The first four directions \(e_1,e_2,e_3,e_1-e_2\) need not be used to see noncylindricity: the four \(e_1,e_2,e_1-e_3,e_2-e_3\) have every triple independent, so by the preceding characterization this zonoid also is not a cylinder.

Saroglou's [§4, Lemma 4.1 and equation (15)](https://arxiv.org/pdf/1409.4347#page=9) used equivalent ordered determinant sums for the original inequality; (1) is their explicit signed-cofactor evaluation in dimension three. Targeted searches for a correction of the maximum equality statement or for a projective strictly-convex-four criterion did not locate one. This companion is grouped with, and distinct in scope from, the regular-zonotope higher-dimensional inclusion.
