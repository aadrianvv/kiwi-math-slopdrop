# Complete orthocenter dynamics of a quadrangle

[Branko Grünbaum, *On quadrangles derived from quadrangles, Part 2*](https://faculty.washington.edu/moishe/branko/BG215.Quads%20from%20quads%202.pdf), *Geombinatorics* 7 (1997), 41–46 ([journal contents](https://geombina.uccs.edu/past-issues/volume-vii)), proves that his orthocenter map sends a quadrangle to an equiaffine copy, and that cyclic quadrangles go to a half-turn image. On [printed pp. 45–46](https://faculty.washington.edu/moishe/branko/BG215.Quads%20from%20quads%202.pdf#page=5) he conjectures that only rectangles (including permissible self-crossed orders) and orthocentric quadruples are fixed, and that every congruent image is obtainable by a translation or half-turn. He also asks to characterize the equiaffinity in terms of the starting quadrangle. We prove both conjectures, give the equiaffinity explicitly, and derive all iterations modulo translation. No convexity, simplicity of the drawn polygon or genericity beyond noncollinear triples is required. Targeted searches did not locate these classifications. Grünbaum's [Part 3](https://faculty.washington.edu/moishe/branko/BG216.Quads%20from%20quads%203.pdf#page=4) already gives a different coordinate formula for the circumcenter affinity and treats its second iterate, neither of which we claim as new; its dynamics are different from those of the orthocenter map here. [Part 1](https://faculty.washington.edu/moishe/branko/BG214.Quads%20from%20quads%201.pdf) instead concerns incenters.

## 1. The equiaffinity in intrinsic matrix form

Let \(Q=(v_1,v_2,v_3,v_4)\subset\mathbb R^2\) consist of four distinct points with no three collinear. It is convenient to let \(h_i\) be the orthocenter of the triangle **omitting** \(v_i\). This differs from Grünbaum's output order by a cyclic shift by two, so it leaves the polygon unchanged as a geometric quadrangle. Write \(\lambda=(\lambda_1,\ldots,\lambda_4)\) for its nonzero affine relation, unique up to nonzero scale: \(\sum_i\lambda_i=0,\ \sum_i\lambda_i v_i=0\). Every coefficient is nonzero. Put
\[
 S=\sum_i\lambda_i v_iv_i^{\mathsf T},\qquad
 W=\sum_i\lambda_i v_i |v_i|^2,\qquad
 v_\Sigma=\sum_i v_i.
\]
\(S\) is real symmetric and invertible. Indeed an invertible affine coordinate change replaces \(S\) by a congruence, up to the common scaling of \(\lambda\). Normalize the points to \(0,e_1,e_2,(u,v)\); one can use \(\lambda=(u+v-1,-u,-v,1)\). Then
\[
 S=\begin{pmatrix}u^2-u&uv\\uv&v^2-v\end{pmatrix},
 \qquad \det S=uv(1-u-v)\ne0
\]
by the exclusion of collinear triples. This normalization verifies only invertibility; all Euclidean computations below are in the original orthonormal coordinates.

Let \(c_i\) be the circumcenter omitting \(v_i\). There is a scalar \(a_i\) such that \(|v_j|^2-2c_i\cdot v_j-a_i=0\) for \(j\ne i\), by the common circumradius. Multiply by \(\lambda_j\) and sum over \(j\): the missing-value residual at \(j=i\), multiplied by \(\lambda_i\), is \(\operatorname{tr} S\). Instead multiplying by \(\lambda_j v_j\) and summing gives
\[
                2S c_i=W-(\operatorname{tr}S)v_i .
\]
In each triangle the orthocenter is the sum of its vertices minus twice its circumcenter, since this vector satisfies all three altitude equations. Thus
\[
 h_i=L v_i+b,\qquad
 L=(\operatorname{tr}S)S^{-1}-I=(\det S)S^{-2},\qquad
 b=v_\Sigma-S^{-1}W .                                           \tag{1}
\]
The second expression for \(L\) is the two-dimensional Cayley–Hamilton identity. In particular \(\det L=1\), so the formula is an equiaffinity and ensures all future triangles are noncollinear. It is unchanged by rescaling \(\lambda\), and determines the exact translation in the given coordinates. It also makes the linear part definite, with sign \(\operatorname{sign}(\det S)\).

## 2. Congruence, equality, and labeling

Normalize \(\sum_i|\lambda_i|=1\) if comparing different point lists. Then any permutation only permutes the entries (possibly changing their common sign), and an affine map sends the relation to that same relation. The ratio \(\kappa(S)\) of the larger to smaller absolute eigenvalue of \(S\) is therefore invariant under arbitrary unlabeled Euclidean congruence, and even under similarities: translating cancels by the relation identities, an orthogonal map conjugates \(S\), and uniform dilation scales it. For the image (1),
\[
             S'=L S L^{\mathsf T}=(\det S)^2S^{-3},
             \qquad \kappa(S')=\kappa(S)^3 .                      \tag{2}
\]
Consequently congruence, even allowing a reflection and every relabeling, forces \(\kappa(S)=1\). Then \(S^2=|\det S|I\), so \(L=+I\) or \(-I\). Conversely either matrix in (1) gives a genuine rigid isometry of the entire quadrangle, with the cyclic shift by two in the printed labeling. Thus unordered necessity is stronger than needed.

* If \(L=+I\), for each distinct \(i,j\) and complementary indices \(k,\ell\), the two altitude equations give \(v_i+b-v_j\perp v_k-v_\ell\) and \(v_j+b-v_i\perp v_k-v_\ell\). Hence \(b\) is orthogonal to every edge between old points, so \(b=0\). Precisely the orthocentric quadruples have this property. If one point is the orthocenter of the other three, the three pairwise-perpendicular opposite-edge relations hold, so these same altitude equations also identify each point as the orthocenter of its complementary triple. There is no nonzero pure translation in this case.
* If \(L=-I\), the formula for \(L\) is equivalent to \(\operatorname{tr}S=0\). The formula for \(c_i\) says this is equivalent to all circumcenters being equal, in turn equivalent to the original four points being cyclic (the complementary circles have shared vertices). In this case \(h_i=b-v_i\), a half-turn as already known to Grünbaum. If the set itself is fixed, this half-turn center must be its circumcenter, by uniqueness of the circle through the four points. There are then two antipodal pairs (a point on the circle cannot be the half-turn center), so the set is the four vertices of a rectangle. Conversely any such set is fixed: with circumcenter \(c\) the sum of its vertices is \(4c\), so \(h_i=2c-v_i\). This yields exactly the rectangular and self-crossed rectangular cases in the source, also for the polygon as an unordered geometric union of its cyclic edges.

The coincidences are understood as in the source, allowing a permutation corresponding to the same geometric quadrangle, not insisting that the printed index \(H_i\) equal \(V_i\). The proof of necessity allowed any vertex bijection, not just a cyclic or dihedral one.

## 3. All iterations and explicit examples

Keep labeling by omitted vertex at each step, and let \(s_1,s_2\ne0\) be the initial eigenvalues in a fixed orthonormal eigenbasis of \(S\); write \(D=\det S\). Under (2) the determinant is unchanged, so the scalar recurrence is \(s_{i,j+1}=D^2 s_{i,j}^{-3}\) and its solution is
\[
 s_{i,j}=\operatorname{sign}(s_i)\sqrt{|D|}
        \left(\frac{|s_i|}{\sqrt{|D|}}\right)^{(-3)^j}.
\]
Thus modulo translations the \(j\)-th quadrangle is obtained from the initial one by a diagonal linear map in the same basis with factors
\[
 \operatorname{sign}(D)^j
        \left(\frac{|s_i|}{\sqrt{|D|}}\right)^{(({-3})^j-1)/2},
 \qquad i=1,2.                                                   \tag{3}
\]
Indeed the cumulative eigenvalue magnitude is \(\sqrt{|s_{i,j}/s_i|}\) by covariance of \(S\), and each step of \(L\) has sign \(\operatorname{sign}(D)\) along either axis. The translation at every step is furnished by (1).

If \(\kappa>1\), the iterates are pairwise nonsimilar, since their ratios are \(\kappa^{3^j}\). The diameter is of order \(\kappa^{|(-3)^j-1|/4}\) up to constants depending on the starting quadrangle: this is the larger of the two stretch factors in (3), and both starting directional widths in the two axes are positive. The stretched axis alternates; the transverse width contracts by the reciprocal factor. At \(\kappa=1\), orthocentric sets are fixed, and in the cyclic case applying the map twice returns the original because the orthocenter construction commutes with the half-turn carrying this quadrangle to its first image. Rectangles are the fixed cyclic cases.

For a noncyclic nonorthocentric explicit orbit, take the points \((-1,0),(1,0),(0,1),(0,-2)\). The relation \((-3,-3,4,2)\) yields \(S=\operatorname{diag}(-6,12)\), \(L=\operatorname{diag}(-2,-1/2)\), and \(b=0\). The image consists of \((2,0),(-2,0),(0,-1/2),(0,1)\), and the ratio goes from \(2\) to \(8\), then to \(512\). Formula (3) gives its alternating stretches exactly. For a strict two-cycle, take \((1,0),(0,1),(-1,0),(3/5,-4/5)\), which lie on the unit circle but are not antipodally paired. The first image is their half-turn about \((3/10,1/10)\), not the set itself. As a nonrectangular fixed example, the orthocentric quadruple \((0,0),(2,0),(1,3),(1,1/3)\) has distinct vertices and every complementary triangle noncollinear.
