# Exact sizes of free extreme points of the three-generator Clifford pencil

Let \(P_1=\left(\begin{smallmatrix}1&0\\0&-1\end{smallmatrix}\right)\), \(P_2=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\), \(P_3=\left(\begin{smallmatrix}0&i\\-i&0\end{smallmatrix}\right)\) be the Pauli generators in the convention of [Evert–Passer, arXiv:2507.20325](https://arxiv.org/pdf/2507.20325), (2.1)–(2.2). Their three-generator universal Clifford pencil is \(\mathcal D_{P\oplus\bar P}\). Its free extreme points occur in dimension \(1\) and in **every dimension \(n\ge4\)**, and not in dimensions \(2,3\). Consequently it is not the (even levelwise closed) matrix convex hull of any finite initial segment of its matrix levels. Evert–Passer Theorem 2.9 explicitly constructed free extreme points at sizes 4 and 6; the statement here is the exact set of sizes, with a uniform elementary construction. This does not resolve their Question 2 about the lifting property, or rule out approximation by finite levels as the cutoff grows.

## 1. Cyclic construction

At matrix size \(n\) use the three Hermitian coordinates \(X_1,X_2,X_3\). Write \(A=X_1\) and \(B=X_2-iX_3\). Put
\[
 M=P_1\otimes X_1+P_2\otimes X_2+P_3\otimes X_3
   =\begin{pmatrix}A&B^*\\ B&-A\end{pmatrix}.
\]
Conjugating the pencil for \(\bar P\) by \(P_3\otimes I_n\) gives the one for \(-P\), since Pauli generators anticommute. Hence \(X=(X_1,X_2,X_3)\) belongs to \(\mathcal D_{P\oplus\bar P}(n)\) exactly when \(-I\preceq M\preceq I\).

For every \(n\ge4\), tile the directed cycle of indices by at least two consecutive groups of sizes 2 or 3 (all pairs for \(n\) even, one triple and all the rest pairs for \(n\) odd). Assign distinct real values in \((-1,1)\) to the groups, for example distinct rational values in \((0,1/2)\), and let \(a_j\) be the value of the group of \(j\). Set \(A=\operatorname{diag}(a_j)\) and let \(B e_j=w_j e_{j+1}\) with
\[
 w_j=\sqrt{1-a_j a_{j+1}-|a_j-a_{j+1}|}>0.
\]
Subscripts are cyclic. The radicand is \((1-\max(a_j,a_{j+1}))(1+\min(a_j,a_{j+1}))>0\). The subspaces spanned by the upper-layer \(e_j\) and the lower-layer \(e_{j+1}\) give a reducing decomposition of \(M\), with blocks
\[
 M_j=\begin{pmatrix}a_j&w_j\\w_j&-a_{j+1}\end{pmatrix}.
\]
The diagonals of \(I\pm M_j\) are positive. Their determinants are \(1-a_j a_{j+1}-w_j^2\pm(a_j-a_{j+1})\): both are nonnegative, at least one is zero, and both are zero precisely when \(a_j=a_{j+1}\). In every singular case its kernel vector has both entries nonzero because \(w_j>0\).

## 2. Boundary and irreducibility

In a dilation in the pencil, let \(U\) be the upper-right block of the enlarged \(A\), and \(C,D\) the upper-right and lower-left blocks, respectively, of the enlarged \(B\). Upon reordering the two Pauli layers into the old and new subspaces, the coupling between them in the enlarged \(M\) is
\[
 Q=\begin{pmatrix}U&D^*\\ C&-U\end{pmatrix}.
\]
For each sign, positivity of the corresponding enlarged \(I\pm M\) implies \(Q^*\) annihilates the kernel of the old \(I\pm M\). This is the general fact that a positive semidefinite matrix annihilates every vector on which its quadratic form vanishes, applied to the vector with no new component.

On a within-group edge \(j,j+1\), the two singular signs give independent vectors spanning its two-layer block (the eigenvectors of \(M_j\) for \(+1,-1\)). Thus \(Q^*\) annihilates both basis vectors there, in particular \(U^* e_j=U^*e_{j+1}=0\). Every index is incident with a within-group edge, so \(U=0\). Now even at an edge of unequal adjacent values, the singular sign gives a kernel vector with two nonzero coefficients; \(Q^*\) on it has components proportional to \(C^*e_{j+1}\) and \(D e_j\). Hence \(C=D=0\). Thus every dilation of the triple inside the pencil splits off the original triple as a reducing summand.

The triple is irreducible. A projection commuting with all coordinates commutes with \(A,B,B^*\), hence with the polar unitary of \(B\), the cyclic permutation \(e_j\mapsto e_{j+1}\). Such a projection is circulant; any of its nonzero coefficients at a shift \(\ell\) would force \(a_j=a_{j+\ell}\) for all \(j\). The diagonal word has no nontrivial cyclic period: choose any one of its distinct groups, whose individual value occurs on precisely one consecutive cyclic interval of length \(2\) or \(3\) and not everywhere; the unique entrance into that interval would have to be fixed. Thus only the shift-zero coefficient is possible and the projection is scalar. Irreducibility and the dilation property characterize free (absolute) extreme points by [Evert–Helton–Klep–McCullough, Theorem 1.1(3)](https://igorklep.codeberg.page/files/extreme05may2017v4.pdf).

For the matrix-convex hull consequence, a matrix convex representation by smaller levels would be an isometric compression of a direct sum of smaller tuples. By the dilation property, each component of the compression isometry intertwines the coordinate operators and its squared norm commutes with the irreducible tuple. One component is nonzero and then has squared norm a positive scalar times \(I_n\), impossible with target dimension less than \(n\). The fixed-level hull of finitely many compact matrix levels is compact: normalize each compression coefficient \(W\) by \(\operatorname{tr}(W^*W)=1\), take the ordinary convex hull of \((W^*W,W^*X_1W,W^*X_2W,W^*X_3W)\) (compact by Carathéodory), intersect with first coordinate \(I_n/n\) and multiply by \(n\). Thus closure gives no extra point at this cutoff.

## 3. Exact excluded sizes

For \(n=2,3\), put \(R=I_2\otimes I_n+\sum_i P_i\otimes X_i\). It and its partial transpose in the first factor are positive, and its partial trace over the first factor is \(2I_n\). The [Horodecki–Horodecki–Horodecki PPT separability theorem](https://arxiv.org/abs/quant-ph/9605038) for dimensions \(2\times2\) and \(2\times3\) makes \(R\) a finite sum \(\sum_\ell E_\ell\otimes G_\ell\) with both factors positive. Normalize the nonzero \(E_\ell\) to trace 2 by adjusting \(G_\ell\), and write \(E_\ell=I_2+\sum_i x_{\ell,i}P_i\) with \(x_\ell\in\mathbb R^3\). Its positivity is equivalent to \(\|x_\ell\|_2\le1\) by anticommutation. Comparing coefficients gives \(\sum_\ell G_\ell=I_n\), \(X_i=\sum_\ell x_{\ell,i}G_\ell\). This expresses \(X\) as a matrix convex combination of scalar points of the closed Euclidean ball, using finitely many spectral rank-one terms of the \(G_\ell\). The preceding compression argument rules out free extremality at these two sizes. At size 1 the scalar points with \(\|x\|_2=1\) have a Pauli matrix \(M\) with eigenvalues \(+1,-1\); the two kernels again force every coupling zero, so these points are free extreme. The points of smaller norm are not even scalar extreme.

Evert–Passer §2.1 already makes the connection with PPT maps and notes the role of the two small-dimensional cases. Their finite examples at dimensions 4 and 6 and the general absolute-extreme criterion are credited. The new input is the cyclic family and its boundary argument across every higher dimension; it applies to the specific unital matrix convex pencil, not a classification of extreme points in the full cone of PPT states.
