# Odd Hermitian rank five: star–ball rigidity and exact EKR for large fields

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

**Theorem.** For all sufficiently large prime powers \(q\), every pairwise intersecting family of generators in \(H(9,q^2)\) either has \(O(q^{15})\) members, is contained in a point-star, or is contained in a ball of radius two about a generator. The radius is in the dual polar graph, i.e., the latter ball consists of all generators meeting its center in vector dimension at least three. In particular the unique largest types are full point-stars:
\[
\max |\mathcal F|=(q+1)(q^3+1)(q^5+1)(q^7+1).
\]
The largest family not contained in a point-star is, for all sufficiently large \(q\), a full radius-two ball. Together with the [rank-\(\ge6\) companion](hermitian-polar-ekr-large-fields.md), this settles all fixed odd ranks at least five for sufficiently large \(q\), not arbitrary small fields.

The original odd-rank gap is documented in [Metsch, 2016, Theorem 1.1 and Remarks 1](https://arxiv.org/pdf/1502.05259#page=2), whose rank-five upper bound has order \(q^{17}\). This companion resolves the balanced tangent exception in the main proof by determining the full deformation of that compression. The older count of the natural radius-two family itself is not the novelty. The related complex-incidence work of [Coskun–Riedl](https://arxiv.org/abs/2612.12027) treats Morin-type families over \(\mathbb C\); we do not use it or infer any finite-field result from it.

## 1. The balanced tangent from polynomial closure

Use the rank-five case of the companion's polynomial closure \(Z\) of a chart family \(S\) of Hermitian matrices. Thus \(\det(X-Y)=0\) for all geometric \(X,Y\in Z\). The bounded-complexity descent there covers \(S\) by boundedly many geometrically irreducible \(K=\mathbb F_q\)-defined subvarieties \(W\subseteq Z\), each with a \(K\)-rational smooth point for sufficiently large \(q\). Each has dimension at most 16 by the tangent-compression argument. If \(|S|\) exceeds a suitable constant times \(q^{15}\), one of these varieties has dimension 16. At a rational smooth point \(p\), its tangent is either the full common-kernel compression (already treated in the companion), or the balanced compression of matrices vanishing as forms on a fixed three-dimensional \(E=\mathbb F_{q^2}\)-subspace. Indeed in the compression dimension bound \(2ab-u^2\), with \(a+b=6\), equality with codimension nine for the non-endpoint case requires \(a=b=u=3\).

View the graph chart using the skew-Hermitian form \(h((u,y),(u',y'))=u^\dagger y'-y^\dagger u'\); multiplying this form by a nonzero trace-zero scalar identifies its zero geometry with the usual Hermitian form (in even characteristic one can take scalar one). Generators in the chart are graphs of Hermitian matrices. By a translation by \(-p\) and a congruence over \(E\), both realized by isometries in this model, assume \(p=0\) and that the balanced tangent consists of bottom-right \(3\)-by-\(3\) zero blocks. Write matrix coordinates over \(\overline K\) as
\[
X=\begin{pmatrix}A&B\\ C&D\end{pmatrix},\quad
A\in M_{2,2},\ B\in M_{2,3},\ C\in M_{3,2},\ D\in M_{3,3}.
\]
Projection to \(x=(A,B,C)\) is an isomorphism on tangent spaces at the smooth point. Hence formally \(W\) is the graph \(D=F(x)\) of a \(3\)-by-\(3\) power series with zero constant and linear terms. Here \(B,C\) are independent after scalar extension. The formal family still satisfies \(\det(X(x)-X(y))=0\) in two independent sets of variables.

## 2. Only quadratic deformation is possible

If \(F\ne0\), let \(f\) be its first nonzero homogeneous part, of degree \(r\ge2\). Substitute \(tx,ty\) in the pairwise determinant and extract the coefficient of degree \(r-1\) after dividing out \(t^5\). This is the linear variation of the determinant at \(M=\begin{psmallmatrix}\Delta A&\Delta B\\\Delta C&0\end{psmallmatrix}\) in the bottom block \(f(x)-f(y)\), where \(\Delta\) denotes difference. Fix arbitrary nonzero vectors \(u,v\) in the three-dimensional column and row coordinates respectively. On the linear set of pairs with \(\Delta B u=0\) and \(v^T\Delta C=0\), both \(\Delta B,\Delta C\) generically have rank two. Then \(M\) has rank four, its right kernel is \(\langle(0,u)\rangle\), and its left kernel is \(\langle(0,v^T)\rangle\). The adjugate identity for the determinant variation gives, on that dense set and hence on the whole linear set,
\[
v^T(f(x)-f(y))u=0.                                                   \tag{1}
\]
In particular \(v^T f(A,B,C)u\) depends only on \(Bu\) and \(v^T C\). This is an identity over the infinite field \(\overline K\), not a finite-point interpolation claim.

We record the elementary implication of (1). First \(f\) is independent of \(A\), as witnessed by all \(u,v\). For fixed \(v,C\), let \(g(B)=v^T f(B,C)\). Since \(g(B)u\) depends only on \(Bu\) for every \(u\), there are a row \(w\) and a constant row \(\gamma\) with \(g(B)=wB+\gamma\). Indeed taking a standard basis vector for \(u\) shows each coordinate of \(g\) depends only on the matching column; taking \(u=e_i+e_j\) shows the column functions differ only by constants and have a common additive linear part, because their sum at columns \(x,y\) depends only on \(x+y\); taking \(u=e_i+\lambda e_j\) for all \(\lambda\) makes that part homogeneous over the field. Thus \(f(B,C)=L(C)B+G(C)\). Applying the transposed argument gives \(f(B,C)=CR(B)+H(B)\). Subtracting \(f(B,0)+f(0,C)-f(0,0)\) leaves \((L(C)-L(0))B=C(R(B)-R(0))\). Take one fixed full-row-rank \(B_0\) and multiply this identity on the right by a right inverse of \(B_0\); it follows that \(L(C)-L(0)=CM\) for one constant \(2\)-by-\(2\) matrix \(M\). In particular
\[
f(B,C)=D_0+L_0 B+CR_0+CMB
\]
has degree at most two. The first nonzero term of \(F\), if present, is therefore \(F_2=CMB\).

The matrix \(M\) is Hermitian. Indeed the \(K\)-descent on graph matrices is transpose followed by coefficient \(q\)-Frobenius. The unique formal graph about the rational point is equivariant for this action; on the quadratic bottom block the transformation sends \(CMB\) to \(C(M^{[q]})^T B\). Equality for independent \(B,C\) gives \(M=(M^{[q]})^T\), hence also \(M^{[q^2]}=M\), so \(M\in M_2(E)\). Concretely the equivariance can be tested on every arc \(tx\) by acting on its coefficients and fixing the formal parameter \(t\).

Set \(K_0=\operatorname{diag}(M,0_{3})\). The upper shear \(\begin{psmallmatrix}I&K_0\\0&I\end{psmallmatrix}\) is an isometry for the chosen skew-Hermitian form and acts in graph coordinates by \(X\mapsto X(I+K_0X)^{-1}\). It is defined formally about zero, where its linear part is the identity. Its quadratic effect on the bottom block is to subtract \(CMB\); expressing in the new coordinates \((A,B,C)\) does not alter that cancellation, since the bottom block has zero linear part. Hence after this shear the formal bottom graph has order at least three. The preceding determinant and fibre argument again applies (intersection is preserved by the shear), and rules out any nonzero term of that order. We conclude the transformed formal graph has \(D=0\) identically. Injectivity of the local ring into its completion at a smooth point, followed by irreducibility and equality of dimensions, identifies the transformed variety's chart closure with the full affine \(D=0\) compression.

## 3. The projective ball and finite-field maximum

The geometric closure of the chart \(D=0\) in the Grassmannian is the Schubert variety of generators meeting
\[
T_0=U_{\rm last\,3}\oplus Y_{\rm first\,2}
\]
in dimension at least three. In the graph chart this is exactly the requirement that every vector of \(U_{\rm last\,3}\) be mapped into \(Y_{\rm first\,2}\). The Schubert variety is irreducible of dimension 16; for example it is the image of the projective Grassmann bundle parameterizing a three-space in \(T_0\) inside a five-space in the ambient ten-space, of dimension \(6+10=16\), and the \(D=0\) chart is a nonempty open piece. Here the geometric closure is taken after identifying Hermitian chart coordinates with all matrices over \(\overline K\); no Hermitian constraint on individual geometric points has been added.

For a *full* EKR family \(\mathcal F\), not only its chart members but every \(T\in\mathcal F\) meets every point of every geometric \(W\) associated to its chart subset \(S\). Indeed meeting \(T\) is the vanishing of the ten-column determinant made from a basis of \(T\) and the five graph columns of the variable chart point. It is a polynomial in chart coordinates of degree at most five, with coefficients in \(E\), vanishing on \(S\). By the linear evaluation argument in the companion, it belongs to the scalar extension of the defining vanishing space of \(Z\). It therefore vanishes on \(W\); incidence is closed in the Grassmannian, so after the isometries used above, \(T\) meets the entire radius-two ball of rational generators about \(T_0\).

Any generator outside that ball is disjoint from some member of it. More explicitly, in a common hyperbolic basis for \(T_0,T\), let \(T_0=\langle e_1,\ldots,e_5\rangle\) and \(T=\langle e_1,\ldots,e_{5-j},f_{6-j},\ldots,f_5\rangle\), where \(j\ge3\). Such a shared basis comes from choosing dual bases of the transverse images modulo the common intersection and completing the common intersection to hyperbolic pairs in their orthogonal complement. The isotropic generator \(\langle f_1,\ldots,f_{5-j},e_{6-j},\ldots,e_5\rangle\) is disjoint from \(T\) and meets \(T_0\) in dimension \(j\ge3\). It follows that the full \(\mathcal F\) is contained in the ball after the isometries. If the top tangent was the common-kernel type, the star conclusion for the full family follows instead from the companion (or the same polynomial extension and a disjoint member of the full star).

A uniformly random chart still retains \(1-O(1/q)\) of any family on average, as in the companion; hence families not of the two stated types have \(O(q^{15})\) members. The radius-two ball is indeed intersecting: any two of its generators share a nonzero subspace inside their common center, since \(3+3>5\). Its size is
\[
1+q{5\brack1}_{q^2}+q^4{5\brack2}_{q^2}=q^{16}+O(q^{14}).
\]
For a fixed intersection with the center of dimension \(5-i\), the quotient has rank \(i\) and \(q^{i^2}\) transverse generators, giving the formula for \(i=0,1,2\). The point-star has size \(q^{16}+q^{15}+O(q^{13})\), so it strictly exceeds the ball for large \(q\), whereas the ball exceeds the small-family bound. The full ball cannot be contained in a point-star: it includes the center, and for any point of the center one may choose a three-dimensional intersection avoiding that point and a transverse extension in the quotient. Therefore among non-star families precisely the full balls are largest.
