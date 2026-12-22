# Exact determinantal powers of generic symmetric cofactor extensions

Research manuscript, 18 December 2026. Companion to the [COSW Example 11.6 answer](cosw-fano-extension-stability-determinantal-boundary.md).

## 1. Statement

Let \(r\ge1\), let \(X\) range over all real symmetric \(r\times r\) matrices, and let \(C\succeq0\) be real symmetric, with \(k=\operatorname{rank}C\). Set
\[
 H_C(X,t)=\det(X)+t\,\operatorname{tr}(C\operatorname{adj}X).
\]
For a positive integer \(m\), a Hermitian definite determinantal representation means a homogeneous Hermitian linear pencil of size \(rm\) with determinant \(H_C(X,t)^m\), positive definite at \((I,0)\). The admissible \(m\) are exactly:
\[
 \boxed{\,2^{\lfloor(k-1)/2\rfloor}\mid m\quad (k\ge1)\,}.
\]
For \(k=0\) all \(m\) work. If the pencil itself must be **real symmetric**, the criterion instead is \(k\le \rho(m)\) for the classical Hurwitz–Radon function: \(\rho(2^{4a+b}u)=8a+2^b\), for \(u\) odd and \(0\le b\le3\) (again \(k=0\) is automatic).

In particular, on the COSW stability triangle every interior point has Hermitian definite representations exactly for the even powers, and every boundary point for all powers. With real symmetric coefficients, \(4\mid m\) is required in the interior, \(2\mid m\) on each open edge, and all powers work at vertices. This is a statement about definite pencils (in COSW variables, equivalently positive definite at a positive variable vector); it does not address indefinite pencils.

The interlacer statement is old: [Kummer–Plaumann–Vinzant, arXiv:1212.6696, Proposition 4.1 and Example 6.2](https://arxiv.org/pdf/1212.6696#page=17) identify the entire generic symmetric interlacer cone as the displayed cofactors \(C\succeq0\). [Netzer–Thom, arXiv:1008.1931, Theorem 4.3 and Example 4.5](https://arxiv.org/pdf/1008.1931#page=16) give the general representation-theoretic framework, and already use ordinary complex Clifford representations to classify a quadratic model; there is no claim of a new Clifford dimension theorem. What is proved here is the exact generic cofactor-extension classification in every degree. Focused exact-title/phrase and named-family web searches, and direct Cinna/Kiwi searches, located no matching such classification; this is not a certification of priority.

## 2. Deletion is rigid

Write a hypothetical pencil \(L(X)+tB\), normalized by a fixed positive congruence to \(L(I)=I_{rm}\). The normalizing congruence has determinant modulus \(1\) because the determinant at \((I,0)\) is \(1\). Then
\[
 \det(L(X)+sI_{rm})=\det(X+sI_r)^m.
\]
By Hermitian spectral theory \(L(X)\) has every eigenvalue of \(X\) with multiplicity multiplied by \(m\). In particular \(L(P)\) is an orthogonal projection for every orthogonal projection \(P\). If \(P,Q\) are orthogonal, \(L(P)+L(Q)=L(P+Q)\) is a projection, so their image projections are orthogonal: for a unit vector in the range of the first projection the quadratic form of the second is nonpositive, and therefore zero. Applying this to a spectral decomposition of \(X\) shows \(L(X^2)=L(X)^2\). Polarizing, \(L(XY+YX)=L(X)L(Y)+L(Y)L(X)\).

Use \(L(E_{ii})\) to decompose the target as the orthogonal direct sum of \(r\) subspaces \(\mathcal H_i\), each of dimension \(m\). Put \(F_{ij}=E_{ij}+E_{ji}\) for \(i\ne j\). Its Jordan products with the diagonal matrix units imply that \(L(F_{ij})\) has only the \(ij\) and \(ji\) blocks; its square is \(L(E_{ii}+E_{jj})\), so the block \(W_{ij}:\mathcal H_j\to\mathcal H_i\) is unitary, with \(W_{ji}=W_{ij}^*\). The Jordan product \(F_{ij}F_{jl}+F_{jl}F_{ij}=F_{il}\) for distinct indices gives \(W_{ij}W_{jl}=W_{il}\). Choose identifications of all subspaces with \(\mathcal H_1\) using \(W_{i1}\); every block becomes the identity. This also works for \(r=2\), when there is just one block, and \(r=1\) requires none. We have proved, after a fixed unitary equivalence,
\[
 L(X)=X\otimes I_m .
\]
For real symmetric pencils identical reasoning uses orthogonal, rather than unitary, identifications.

## 3. The one extra variable is precisely a Clifford frame

If \(C=0\), take \(B=0\). Otherwise \(H_C(I,t)^m=(1+t\,\operatorname{tr}C)^m\), so the spectral theorem applied to \(\det(I_{rm}+tB)\) forces \(B\succeq0\) of rank \(m\). Write \(B=UU^*\), with \(U\) an \(rm\)-by-\(m\) matrix, partitioned into \(r\) square blocks \(U_i\) of size \(m\). For real \(X\succ0\) the matrix determinant lemma and the required identity give
\[
 \det\big(I_m+t\,U^*(X^{-1}\otimes I_m)U\big)
     =(1+t\,\operatorname{tr}(CX^{-1}))^m.
\]
The compressed Hermitian matrix therefore has just one eigenvalue, giving
\[
 U^*(Y\otimes I_m)U=\operatorname{tr}(CY)I_m
       \qquad(Y\in\mathrm{Sym}_r(\mathbb R)).
\]
Indeed it holds for \(Y=X^{-1}\succ0\) and then everywhere by linearity on an open set. This condition is also sufficient, by the same determinant identity on the open set of \(X\succ0\), which extends polynomially. In coordinates the conditions are \(U_i^*U_i=C_{ii}I_m\) and \(U_i^*U_j+U_j^*U_i=2C_{ij}I_m\).

An orthogonal change of basis on \(X\) lets us assume \(C\) is diagonal. Blocks for zero eigenvalues vanish, and divide the remaining blocks by the square roots of their positive eigenvalues to obtain unitaries \(V_1,\ldots,V_k\). Right multiplying all by \(V_1^*\) preserves the equations, so set \(V_1=I_m\). Then \(J_i=V_{i+1}\), \(1\le i\le k-1\), are skew-Hermitian unitaries and satisfy \(J_iJ_j=-J_jJ_i\) for \(i\ne j\). Conversely any such tuple supplies the required blocks, multiplying each by the square root of the corresponding eigenvalue and undoing the change of basis.

Put \(a=\lfloor(k-1)/2\rfloor\). For necessity in the complex case, the \(a\) operators \(iJ_{2j-1}J_{2j}\) are commuting Hermitian involutions. Conjugation by \(J_{2j-1}\) reverses just the \(j\)-th involution and leaves the others fixed. Their joint eigenspaces thus all have the same dimension, so \(2^a\mid m\). For sufficiency, with the usual Pauli matrices \(X_0=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\), \(Y_0=\left(\begin{smallmatrix}0&-i\\i&0\end{smallmatrix}\right)\), \(Z_0=\mathrm{diag}(1,-1)\), use
\[
 iZ_0^{\otimes(j-1)}\otimes X_0\otimes I_2^{\otimes(a-j)},\quad
 iZ_0^{\otimes(j-1)}\otimes Y_0\otimes I_2^{\otimes(a-j)}
\]
for \(1\le j\le a\), and \(i Z_0^{\otimes a}\) if one extra generator is needed. They are skew-Hermitian anticommuting unitaries. Take direct sums for every multiple of \(2^a\), with the empty tensor interpreted as \(1\). In the real case the tuple instead consists of orthogonal skew-symmetric matrices, and the [Hurwitz–Radon matrix theorem](https://doi.org/10.1007/BF02940576) says that the exact maximum number of such anticommuting generators in size \(m\) is \(\rho(m)-1\). This proves both tests.

## 4. Graphical and original specializations

For any rank-one real frame \((v_i)\) whose outer products span \(\mathrm{Sym}_r(\mathbb R)\), set \(X=\sum_i x_i v_i v_i^T\). The polynomial becomes
\[
 f(x)+t\,q(x)=\det X+t\,\operatorname{tr}(C\operatorname{adj}X).
\]
It is multiaffine: the determinant at a rank-one perturbation of \(X\) is affine in that variable, and each cofactor derivative can be written as a linear combination of rank-one bordered determinant coefficients. More explicitly diagonalize \(C=\sum_a w_aw_a^T\); then \(q=\sum_a\partial_s\det(X+s w_aw_a^T)|_{s=0}\), and each term is multiaffine by Cauchy–Binet. It is real stable because \(\operatorname{Im}X\succ0\) for all \(x_i\) upper-half-plane and \(\operatorname{Im}\operatorname{tr}(CX^{-1})\le0\).

The same power tests hold for this restriction: if a pencil represents the power in the \(x_i,t\) variables and is positive definite at one positive old variable vector with \(t=0\), normalize there and use the shifted determinant identity on every direction \(w\) in the kernel of \(x\mapsto X\). The restriction of the pencil to \(w\) has all eigenvalues zero, hence vanishes as a Hermitian matrix. The pencil factors through \(X\). On the connected SPD cone with \(t=0\) its determinant is nonzero, so it is also positive definite at \(X=I\). If instead definiteness is given at a fully positive variable vector including \(t>0\), the positive determinant persists on the path sending \(t\) to zero with the other coordinates fixed, yielding the same conclusion. The converse is direct substitution.

For a complete graph on vertices \(0,1,\ldots,r\), the incidence frame, with row for vertex \(0\) omitted, consists of \(e_i\) and \(e_i-e_j\) up to signs. These outer products span the whole symmetric space; the deletion is the spanning-tree polynomial. With \(C\succ0\) the \(t\)-extension has as bases the old spanning trees and \(t\) together with any independent \((r-1)\)-set, because the latter coefficient is a nonzero wedge quadratic for \(C\) and the former coefficients are unchanged. Thus this gives stable weightings of the free one-element extension of the complete-graph matroid, in every rank, whose exact least Hermitian determinantal power is \(2^{\lfloor(r-1)/2\rfloor}\). This is not a classification of arbitrary graph deletions whose rank-one matrices do not span the full symmetric space.

For COSW Example 11.6 the companion proof gives exactly this map with \(r=3\) and \(C\) of determinant \(\mu\nu\rho/4\). The table there shows rank \(3\) in the triangle interior, rank \(2\) on open edges, and rank \(1\) at its three vertices, giving the stated specializations.
