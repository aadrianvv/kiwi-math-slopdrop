# Three vertices are necessary and sufficient for a common-complement obstruction

A family of full-row-rank \(m\times n\) real matrices has a *common complement* if there is one \(m\)-dimensional linear subspace \(L\subset\mathbb R^n\) such that every restriction \(A|_L:L\to\mathbb R^m\) is invertible. This is equivalent to adjoining the same \(n-m\) rows to every matrix to obtain invertible square matrices, by taking \(L\) to be the joint kernel of the new rows.

**Theorem.** For every \(2\le m<n\), the minimum number of vertices of a compact convex matrix polytope consisting of full-row-rank matrices but having no common complement is **three**. In fact one fixed \(L\) works at **every finite parameter of full row rank** in any real affine matrix pencil. For \(m=1\) or \(m=n\) there is no obstruction among compact convex full-row-rank families.

This is a sharp refinement, not the original negative answer. [Bartl–Fabian, JMAA 497 (2021), 124858](https://doi.org/10.1016/j.jmaa.2020.124858) already found the obstruction in \(\mathbb R^{2\times3}\), via a four-vertex hull and a five-vertex realized Clarke Jacobian; see their [author slides, Proposition 4 and Theorem 9](https://www.mocao.org/wp-content/uploads/2020/07/Fabian.pdf#page=47). They credit Izmailov (2010) for the segment result in \(\mathbb R^{2\times3}\); see also [Bartl–Fabian, Proc. AMS (2021)](https://doi.org/10.1090/proc/15571), introduction. The existence of a continuous calm selection under the full-row-rank hypothesis was settled affirmatively by [Arutyunov–Izmailov–Zhukovskiy (2020)](https://optimization-online.org/wp-content/uploads/2019/09/7391.pdf); no new claim on the general Lipschitz-selection question is made here.

## 1. The matrix pencil has a fixed complement

Apply the classical [real Kronecker canonical form](https://www.tandfonline.com/doi/full/10.1080/23311916.2017.1319786) to \(A+tB\). Thus constant invertible row and column transformations bring it to a direct sum of a square regular part and right and left singular blocks. If any parameter has full row rank, no left singular block is possible, since such a block is taller than wide and has a permanently deficient row. A right singular block is \(k\times(k+1)\), with \(t\) (up to sign) on the diagonal and \(1\) on the superdiagonal, by a standard choice of coordinates. Retain its last \(k\) columns, giving a triangular square block of determinant one at every finite parameter; when \(k=0\), retain nothing. Retain all columns of the regular part, whose determinant is nonzero at every parameter of full row rank of the whole pencil. These selections together are one \(m\)-dimensional coordinate subspace in the canonical form, and the column change transports it to \(L\). This proves the claimed all-dimensional statement, and in particular rules out counterexamples with only one or two vertices. Here \(t=\infty\) is not asserted.

The cases \(m=n\) and \(m=1\) are simpler: take the entire domain in the former, and strictly separate the compact convex family of row vectors from zero in the latter.

## 2. A triangle in the smallest nontrivial dimension

Use the matrices
\[
 P=\begin{pmatrix}0&-2&1\\-2&2&2\end{pmatrix},\qquad
 Q=\begin{pmatrix}0&2&0\\0&2&1\end{pmatrix},\qquad
 R=\begin{pmatrix}1&-2&1\\1&0&-1\end{pmatrix},
 \qquad K=\operatorname{conv}\{P,Q,R\}.
\]
For \(A=xP+yQ+zR\), \(x,y,z\ge0\), \(x+y+z=1\), the first row is \((z,4y-2,x+z)\) and is never zero. If the second row is \(\lambda\) times the first, the first coordinate reads \(-2x+z=\lambda z\). If \(z=0\), this forces \(x=0\), and \(Q\) has independent rows. Otherwise \(\lambda\le1\). If \(\lambda<0\), then \(2x>z\) and the third coordinate equality \(2x+y-z=\lambda(x+z)\) is impossible. For \(\lambda=0\), \(2x=z>0\) contradicts the second coordinate equality \(2(x+y)=0\). Finally if \(0<\lambda\le1\), the second equality \(2(x+y)=\lambda(4y-2)\) implies \(4y-2\ge0\) and \(2(x+y)\le4y-2\), i.e. \(y\ge1+x\), incompatible with \(z>0\). Thus all of \(K\) has row rank two.

Let \(k(A)\) be the cross product of the first row of \(A\) with the second. Positive rescalings of \(k(A)\) at \(A=R,(Q+R)/2,Q,(3P+R)/4\), respectively, are
\[
  (1,1,1),\quad(-2,1,2),\quad(1,0,0),\quad(-64,-25,-34).
\]
Their sum with positive coefficients \(16,9,66,1\), respectively, is zero. For any proposed \(L\), the determinant of the restriction in an oriented orthonormal basis of \(L\) equals \(k(A)\cdot v\), for the unit normal \(v\) determined by the basis. If the restrictions are all invertible, this determinant has constant nonzero sign on the connected set \(K\). The positive zero combination contradicts this. The three vertices are affinely independent, so this gives the sharp triangle.

For any \(2\le m<n\), embed \(K\) as
\[
 \left\{
 \begin{pmatrix}
 A&0&0\\
 0&I_{m-2}&0
 \end{pmatrix}: A\in K
 \right\},\qquad
 \mathbb R^n=\mathbb R^3\oplus\mathbb R^{m-2}\oplus\mathbb R^{n-m-1}.
\]
If there were a common \(m\)-plane, its projection to the middle coordinate factor would be onto. The kernel of that projection within the plane would have dimension two, and its projection to \(\mathbb R^3\) would be injective because the last coordinates are annihilated by every matrix. The resulting two-plane would be a common complement for \(K\), a contradiction.

## 3. Exact Clarke-Jacobian consequences

By [Bartl–Fabian's realization theorem](https://doi.org/10.1090/proc/15571), each of the above triangles is the Clarke Jacobian at the origin of a Lipschitz map; their theorem also realizes its restrictions as the Clarke Jacobians of all linear restrictions of the map. Conversely, if the full-row-rank Clarke Jacobian at a point lies in an affine line, §1 provides \(L\). The generalized-Jacobian restriction rule puts the Clarke Jacobian of the map restricted to the affine translate of \(L\) inside the invertible family of restrictions, so Clarke's square inverse theorem gives a local Lipschitz right inverse of the original map. This assertion for pencil-valued Jacobians does not imply nonexistence of a Lipschitz right inverse for our triangle: it rules out the common-complement approach.

A targeted search located the earlier four/five-matrix obstruction and the smallest-dimensional segment theorem specified above, but not the three-vertex threshold nor the all-dimensional pencil application. The use of matrix-pencil normal form itself is classical.