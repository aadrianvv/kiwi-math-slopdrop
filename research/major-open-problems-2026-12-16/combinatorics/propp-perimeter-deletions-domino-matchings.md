# Perimeter deletions strictly decrease domino tilings of an even rectangle

**Theorem.** In an arbitrary \(2n\)-by-\(2m\) rectangle, \(n,m\ge1\), deleting a nonempty subset of the boundary vertices of the square grid strictly decreases its number of perfect matchings. The same remains true if other edges are deleted. In addition, deleting only a nonempty collection of edges anywhere also strictly decreases the count. One can also delete interior vertex sets admitting a perfect matching alongside the perimeter deletions, by adjoining a fixed tiling of those interior vertices.

This resolves all perimeter deletions in the \(2n\)-by-\(2n\) case of [Propp's Problem 24 (1999), pp. 280–281](https://arxiv.org/pdf/math/9904150#page=29); his [2015 update, p. 36](https://faculty.uml.edu/jpropp/eom.pdf#page=36) retains the same question and only reports small examples for this case. The numbered problem asks about *all* proper subgraphs, including arbitrary interior monomers. We do not settle those. The full rectangle determinantal formula is classical Kasteleyn; Jacobi's complementary-minor identity is also classical. The added lemma is a strict inverse-column bound after restriction to the entire perimeter. Targeted literature and direct Cinna repository searches found no earlier exact perimeter theorem. In particular generic formulas for boundary monomer correlations do not directly give this norm estimate.

## 1. Signed matrix and the perimeter claim

Number grid coordinates \(0\le x<2n,\ 0\le y<2m\). Put the even-parity vertices in the rows (black), the odd-parity vertices in the columns (white), and let \(K\) be the zero-one adjacency matrix with its vertical entries in column-coordinate \(x\) signed \((-1)^x\); horizontal entries retain sign \(+1\). The signed product around each elementary cell is \(-1\).

The determinant counts perfect matchings in absolute value on the full board, and likewise after any vertex deletions confined to its geometric perimeter. To see both directly, the ratio of determinant-term signs for two perfect matchings factors over alternating cycles. A simple alternating cycle of length \(2r\) has sign product \((-1)^{A}\) where \(A\) is its enclosed area in unit squares. Its permutation sign is \((-1)^{r-1}\), and \(A=I+r-1\) by lattice area (or Euler's formula), with \(I\) the number of enclosed vertices of the original grid. None of the exterior rectangular perimeter vertices can lie strictly inside this cycle. All interior vertices are therefore present and paired amongst themselves in either matching: the cycle vertices are already paired on the cycle and grid edges cannot cross its edges. Hence \(I\) is even and the ratio is \(+1\). This holds also in a disconnected remaining graph. Edge deletions are treated by monotonicity, not by requiring any determinant for their resulting graph.

For subsets \(U\) of black and \(W\) of white deleted vertices, if \(|U|\ne|W|\) the remaining graph is not matchable. Otherwise Jacobi's complementary-minor identity, using invertibility of \(K\) from its positive matching count, gives
\[
 \frac{Z(G-(U\cup W))}{Z(G)}=
    \big|\det (K^{-1})_{W,U}\big|.
\tag{1}
\]
We show that **each column of \(K^{-1}\), restricted to all perimeter white vertices, has Euclidean norm strictly less than one**. Hadamard applied to (1) then proves strict decrease for every nonempty perimeter deletion. An edge-only strict decrease follows because every horizontal edge is contained in a tiling: start with the vertical tiling made from consecutive row pairs and switch the two vertical dominoes in the appropriate two-column square to horizontal; for a vertical edge interchange the coordinates. If additionally an interior deleted set is tileable, extend each remaining tiling by a single fixed tiling of that set and apply the perimeter result. With no perimeter deletion but a nonempty tileable deleted set, strictness follows by choosing a tiling that omits one of its fixed dominoes: every edge can also be avoided, by using the all-parallel tiling of the other orientation.

## 2. Mixed one-dimensional Green functions

Let \(H_j=D_j^T D_j\), with \((D_ja)_i=a_i-a_{i+1}\) for \(i<j-1\) and \((D_ja)_{j-1}=a_{j-1}\). Thus \(H_j\) is the tridiagonal Laplacian with reflecting left endpoint and killed right endpoint, implemented by \(a_{-1}=a_0,\ a_j=0\); this includes \(H_1=(1)\). Write
\[
 G^{(j)}_{uv}(\lambda)=\big[(H_j+\lambda I)^{-1}\big]_{uv}.
\]
For \(\lambda>0\) let \(0<r<1\) satisfy \(r+r^{-1}=2+\lambda\). The two boundary Green entries and the diagonal are
\[
\begin{split}
 G^{(j)}_{0b}(\lambda)&=\frac{r^{b+1}(1-r^{2j-2b})}{(1-r)(1+r^{2j+1})},\\
 G^{(j)}_{j-1,b}(\lambda)&=\frac{r^{j-b}(1+r^{2b+1})}{1+r^{2j+1}},\\
 G^{(j)}_{aa}(\lambda)&=\frac{r(1+r^{2a+1})(1-r^{2j-2a})}{(1-r^2)(1+r^{2j+1})}.
\end{split}
\tag{2}
\]
For the first two, solve the homogeneous recurrence at non-source indices with right solution \(v_b=r^b-r^{2j-b}\) and left solution \(u_b=r^{-b}+r^{b+1}\), respectively. Their endpoint source normalizations are \((1-r)(1+r^{2j+1})/r\) and \(r^{-j}+r^{j+1}\). For the last, multiply \(u_a v_a\) and divide by the constant Wronskian \(u_{k+1}v_k-u_k v_{k+1}=(1-r^2)(1+r^{2j+1})/r\). The same formulas hold at \(j=1\), as direct substitution also verifies. In particular \(G^{(j)}_{aa}(\lambda)\le G^{(j)}_{00}(\lambda)\), since both numerator factors decrease with \(a\).

A useful exact cancellation in (2) gives
\[
 \lambda \big(G^{(j)}_{0b}(\lambda)\big)^2+
               \big(G^{(j)}_{j-1,b}(\lambda)\big)^2
 =\frac{r^{2b+1}+r^{2j-2b}}{1+r^{2j+1}}
 \le 1-\lambda G^{(j)}_{00}(\lambda).
\tag{3}
\]
For the equality put \(A=r^{2b+1},B=r^{2j-2b}\), so \(AB=r^{2j+1}\); the numerator of the sum of squares is \(A(1-B)^2+B(1+A)^2=(A+B)(1+AB)\). The maximum of \(r^t+r^{2j+1-t}\) on \(t\in[1,2j-1]\) is at \(t=1\) (convex and symmetric about the midpoint), yielding (3), with the right side by the first formula of (2). If \(\{(\lambda_i,\phi_i)\}\) is an orthonormal eigenbasis of \(H_j\), the right side of (3) equals
\[
 F_j(\lambda)=\sum_i|\phi_i(0)|^2\frac{\lambda_i}{\lambda+\lambda_i}.
\tag{4}
\]

## 3. Two-dimensional Green energies

The matrix \(KK^T\) has no entries between the black types even-even and odd-odd: for a pair at one horizontal and one vertical displacement the two intermediate white vertices contribute opposite signs, and both are present. The same-type second-neighbor entries are all \(+1\). On even-even sites \((2i,2j)\) gauge by \((-1)^{i+j}\); the resulting block is \(H_n\otimes I+I\otimes H_m\), with the diagonal terms given by the horizontal and vertical degrees in the original grid. The other block is equivalent by rotating the rectangle through \(180^\circ\), which reverses all vertical signs but can be undone by multiplying each vertex by \((-1)^y\), a diagonal sign change on rows and columns.

For a source \(b=(2a,2b_0)\) of even-even type let
\[
 g=(H_n\otimes I+I\otimes H_m)^{-1}e_{(a,b_0)}.
\]
Since \(K^{-1}=K^T(KK^T)^{-1}\), its column at this source agrees, up to coordinate signs, with \(D_x g\) at white sites \((2i+1,2j)\) and \(D_y g\) at \((2i,2j+1)\). For the first type the perimeter is \(j=0\) and \(i=n-1\); for the second it is \(i=0\) and \(j=m-1\). Thus the desired squared norm is
\[
 \|(D_xg)(\cdot,0)\|^2+\|g(\cdot,m-1)\|^2
 +\|(D_yg)(0,\cdot)\|^2+\|g(n-1,\cdot)\|^2
 -|g(n-1,0)|^2-|g(0,m-1)|^2.
\tag{5}
\]
The two subtractions count the shared corners of these edge lists, including when a size parameter is one. The corresponding white sites are distinct even when \(n=m=1\).

Let \((\lambda_i,\phi_i)\) and \((\mu_j,\psi_j)\) be the orthonormal spectral data of \(H_n,H_m\). Expanding in \(x\), the first two terms in (5) sum to
\[
 \sum_i|\phi_i(a)|^2
   \left[\lambda_i (G^{(m)}_{0b_0}(\lambda_i))^2+
                    (G^{(m)}_{m-1,b_0}(\lambda_i))^2\right]
 \le \sum_i|\phi_i(a)|^2 F_m(\lambda_i)
 \le \sum_{i,j}|\phi_i(0)|^2|\psi_j(0)|^2
                                      \frac{\mu_j}{\lambda_i+\mu_j}.
\]
The last step uses (4) and \(G^{(n)}_{aa}(\mu_j)\le G^{(n)}_{00}(\mu_j)\). Expanding in \(y\) bounds the next two terms by the same double sum with numerator \(\lambda_i\) in place of \(\mu_j\). Their two bounds add to exactly one. The corner entries subtracted in (5) are strictly positive since the Green kernel of the connected finite nearest-neighbor grid with killing is positive (integrate the positive heat kernel for positive time). Hence (5) is strictly less than one. The rotation handles the other black type. This proves the asserted column bound, and completes the theorem.

## 4. What a naive reflection argument fails to prove

For illustration of a distinct obstacle, let \(T_S\) denote row transfer with columns in \(S\) absent, and \(T=T_\varnothing\). The same-mask two-row fact \(T_S^2\le T^2\) entrywise is immediate by filling missing pairs with vertical dominoes. It cannot be iterated through an arbitrary already-filled middle block: in width two with state masks \(0,1,2,3\), one finds \((T_{\{1\}}T^2T_{\{1\}})_{2,2}=2>1=(T^4)_{2,2}\) (here column labels \(1,2\) correspond to the low and high bits). This is only a transfer-domination counterexample, not a counterexample to Propp. For interior deletions also the alternating-cycle determinant sign argument no longer applies, since an odd number of actual deleted vertices can be enclosed. No overall interior conclusion is drawn.
