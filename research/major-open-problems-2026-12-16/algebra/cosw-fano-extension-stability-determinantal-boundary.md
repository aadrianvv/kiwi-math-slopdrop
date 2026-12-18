# The full stability triangle and determinantal boundary in COSW Example 11.6

Research manuscript, 18 December 2026. Both questions in the 2002 Choe–Oxley–Sokal–Wagner example, for its explicit seven-variable family.

## 1. Statement and priority

Let \(F_7\) be labeled so its lines through 4 are \(246,147,345\), and use the labeling of Example 11.6 of Choe–Oxley–Sokal–Wagner (COSW). Write \(B_{F_7}\) for its basis-generating polynomial, and set
\[
 P_{\mu,\nu,\rho}(z)=B_{F_7}(z)+\mu z_2z_4z_6+\nu z_1z_4z_7+\rho z_3z_4z_5,
 \qquad \mu,\nu,\rho\in\mathbb R.
\]
Then:

* \(P_{\mu,\nu,\rho}\) has the half-plane property exactly when \(\mu,\nu,\rho\ge0\) and \(\mu+\nu+\rho=4\).
* It has a determinant representation \(P_{\mu,\nu,\rho}(z)=\det(A\,\mathrm{diag}(z)\,A^*)\) with a complex \(3\times7\) matrix \(A\) exactly on the boundary of this triangle. More generally, no size-three Hermitian linear pencil that is positive definite at an interior point of the positive orthant represents a triangle-interior polynomial.

The half-plane property in [COSW, arXiv:math/0202034v2, printed pp. 78–79, Example 11.6](https://arxiv.org/pdf/math/0202034v2#page=78) is for the right half-plane; for a homogeneous polynomial this is equivalent to upper-half-plane nonvanishing by rotation. The example proves the necessary triangle condition, exhibits the full triangle boundary by determinants, and establishes stability on the smaller region additionally satisfying \(\mu,\nu,\rho\le 2\). It asks both whether the necessary conditions are sufficient and whether any additional cases arise as \(\det(A\,\mathrm{diag}(z)\,A^*)\). Thus the new assertions relative to the example are triangle-interior sufficiency and exclusion of every interior point from its determinant form. Sufficiency alone is a short implication of their three known vertices: for a fixed stable deletion \(f\), stability of \(f+z_4q\) is convex in \(q\), since it means \(\operatorname{Im}(q/f)\le0\) throughout the upper half-planes. We give a self-contained matrix proof including necessity and the exact boundary. The generic symmetric determinant interlacer cone is prior; see [Kummer–Plaumann–Vinzant, arXiv:1212.6696, §4](https://arxiv.org/pdf/1212.6696#page=10). No novelty is claimed for the generic cone or for the already exhibited boundary points. This is distinct from the non-Fano coefficient \(4\) of COSW Example 11.5 and from ordinary Rayleigh without stability.

## 2. Cofactor identity

Use real deletion columns indexed by \((1,2,3,5,6,7)\):
\[
 v_1=e_1,\quad v_2=e_1+e_2,\quad v_3=e_2,\quad
 v_5=e_3,\quad v_6=e_1+e_3,\quad v_7=e_1+e_2+e_3 .
\]
Their maximal minors are \(0,\pm1\), with the four zero triples \(123,156,257,367\): these are exactly the four \(F_7\) lines not through 4. Put \(M(z)=\sum_{i\ne4}z_i v_i v_i^T\). Thus the deletion polynomial is \(f=\det M\). The map from its six real variables to \(\mathrm{Sym}_3(\mathbb R)\) is a linear isomorphism: the off-diagonals are \(M_{yz}=z_7\), \(M_{xy}=z_2+z_7\), \(M_{xz}=z_6+z_7\), and then the three remaining variables recover all diagonals.

For a real symmetric \(C\), the coefficient of \(z_i z_j\) in \(\operatorname{tr}(C\operatorname{adj}M)\) is \(l_{ij}^T C l_{ij}\), where \(l_{ij}=v_i\times v_j\); this follows from the \(2\times2\) Cauchy–Binet identities, or by testing on \(C=ww^T\) and expanding \(\det(M+tww^T)\). Here are all fifteen forms, up to signs:
\[
\begin{array}{c|c|c}
ij&l_{ij}^T(x,y,z)& \text{required coefficient of }z_4z_i z_j\\\hline
12,13,23&z&1\\
15,16,56&y&1\\
25,27,57&x-y&1\\
36,37,67&x-z&1\\
26&x-y-z&\mu\\
17&z-y&\nu\\
35&x&\rho
\end{array}
\]
The first four rows and the last two determine
\[
 C=\begin{pmatrix}
 \rho&\rho/2&\rho/2\\
 \rho/2&1&1-\nu/2\\
 \rho/2&1-\nu/2&1
 \end{pmatrix}.
\]
The \(26\) coefficient supplied by this \(C\) is \(4-\rho-\nu\); so for general parameters,
\[
 q:=\partial_4 P=\operatorname{tr}(C\operatorname{adj}M)
       +(\mu+\nu+\rho-4)z_2z_6.
\]
If the sum condition holds, the \(y-z\) direction has eigenvalue \(\nu/2\), and in the orthonormal basis \((e_1,(e_2+e_3)/\sqrt 2)\) of its complement the matrix is
\[
 \begin{pmatrix}\rho&\rho/\sqrt2\\\rho/\sqrt2&2-\nu/2\end{pmatrix},
 \qquad \text{with determinant }\rho\mu/2.
\]
Consequently nonnegative parameters on the triangle give \(C\succeq0\) and \(\det C=\mu\nu\rho/4\). Conversely \(C\succeq0\) gives each of the three special coefficients nonnegative by the table.

## 3. Exact stability

For all six upper-half-plane arguments, \(\operatorname{Im} M\succ0\) because the columns include a basis. In particular \(f\ne0\) there. At a fixed such argument, \(f+z_4q\) has no root with \(\operatorname{Im}z_4>0\) exactly when \(\operatorname{Im}(q/f)\le0\); if \(q=0\) it has no root at all. Under the nonnegative triangle condition,
\[
 \operatorname{Im}(q/f)=\operatorname{tr}\!\big(C\,\operatorname{Im} M^{-1}\big)\le0 ,
\]
since \(\operatorname{Im} M^{-1}=-M^{-*}(\operatorname{Im}M)M^{-1}\prec0\).

For completeness, necessity can be seen directly. Fix the real SPD matrix \(Y=M(1,\ldots,1)\). For arbitrary real \(X=M(z^0)\) the rational function \(t\mapsto q(z^0+t\mathbf 1)/\det(X+tY)\) has nonpositive imaginary part for \(\operatorname{Im}t>0\). It cannot have a pole of order two or higher at a real point: the imaginary part of its real nonzero leading Laurent term changes sign among rays in the upper half-plane. At \(X=ww^T\) with \(w=(1,2,3)^T\), the denominator at \(0\) vanishes to order two because \(Y\succ0\), so \(q(z^0)=0\). Since \(z^0_7=6,\ z^0_2=-4,\ z^0_6=-3\), and \(\operatorname{adj}X=0\), the cofactor identity forces the sum condition. Now choose \(X=I-uu^T\) for an arbitrary real unit vector \(u\). The residue of \(q/f\) at \(0\) (or zero in the removable case) is \(u^TCu/(u^TYu)\). It must be nonnegative, by approach along \(t=i\epsilon\). Hence \(C\succeq0\). The table implies the desired nonnegativity of the parameters.

## 4. Exact Hermitian determinant boundary

Suppose \(A=(a_1,\ldots,a_7)\) gives the ordinary rank-one determinant representation. Cauchy–Binet and the coefficient at \(135\) give \(|\det(a_1,a_3,a_5)|=1\). Left multiplication by the inverse of this ordered basis normalizes the three columns to \(e_1,e_2,e_3\), and only row congruences with determinant modulus one and column unit phases are subsequently used, so the polynomial is unchanged.

The zero deletion triples \(123,156\) force \(a_2=(u,v,0)^T\) and \(a_6=(s,0,t)^T\). Replacing a basis column by one of these columns or by \(a_7=(\alpha,\beta,\gamma)^T\) gives modulus one for each displayed nonzero coordinate \(u,v,s,t,\alpha,\beta,\gamma\). The zero triples \(257,367\) imply \(u:v=\alpha:\beta\) and \(s:t=\alpha:\gamma\). Left multiplication by \(\mathrm{diag}(\overline\alpha,\overline\beta,\overline\gamma)\), then individual column phases restoring the three basis columns and making the nonzero equal entries of \(a_2,a_6\) both 1, gives exactly the deletion columns in §2.

Writing now \(a_4=a+ib\) with real \(a,b\), its real quadratic coefficient matrix is \(aa^T+bb^T\) by \(|l^T a_4|^2=(l^T a)^2+(l^T b)^2\) for real \(l\) and has rank at most two. The table forces it to be the displayed \(C\), and forces the sum condition. The matrix is PSD; the table again gives nonnegativity. On the triangle it has rank at most two exactly on the boundary, by its determinant. Conversely if a triangle point lies on the boundary, factor its rank-at-most-two PSD \(C=aa^T+bb^T\) and take \(a_4=a+ib\). All coefficients match, including the deletion.

For the optional general-pencil assertion, a Hermitian pencil representing \(P\) and positive definite at a positive point is positive definite on the full positive orthant: move on a segment there and use the strictly positive determinant. Every coefficient matrix is PSD by taking its coordinate large and holding the others positive. Its rank is at most one because fixing the other coordinates at a positive point and varying this coordinate gives a degree-at-most-one determinant, while \(\det(I+t B)\) for a PSD \(B\) has degree \(\operatorname{rank}B\). Thus the pencil is already of the rank-one form just classified.
