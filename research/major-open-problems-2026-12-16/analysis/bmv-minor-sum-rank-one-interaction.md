# Exterior BMV positivity for a rank-one interaction cone

18 December 2026. Proof draft, awaiting independent cold review; no claim on unrestricted exterior BMV.

For complex Hermitian matrices, write \(e_k(M)\) for the sum of the \(k\times k\) principal minors. [Johnson–Leichenauer–McNamara–Costas, *Principal minor sums of \((A+tB)^m\)*, LAA 411 (2005), 386–389](https://doi.org/10.1016/j.laa.2005.06.018) ask whether \(e_k((A+tB)^m)\) has strictly positive coefficients for positive definite \(A,B\), all positive integers \(m\), and \(1\le k\le n\). The [authors' PDF](https://www.linux.bucknell.edu/~pm040/Papers/minorsums2.pdf#page=2) gives all \(k\) for \(m=1,2\) and the determinant case; the \(k=1\) case in general is ordinary BMV, subsequently proved by Stahl. [Hiriart-Urruty's 2009 open-problem survey, §7.2](https://www.math.univ-toulouse.fr/~jbhu/COCV_publi_2009.pdf#page=14) restates the extension.

**Theorem.** Let \(P,Q\succeq0\) be \(n\times n\) and suppose \(\operatorname{rank}(PQ)\le1\). Then for every \(1\le k\le n\) and \(m\ge1\) the homogeneous polynomial
\[
 f_{k,m}(x,y)=e_k((xP+yQ)^m)
\]
has nonnegative coefficients. Hence every pair of nonnegative linear combinations \(A,B\) of \(P,Q\) satisfies coefficientwise nonnegativity for \(e_k((A+tB)^m)\). If \(A,B\) are positive definite, all its coefficients in degrees \(0,\ldots,km\) are strictly positive, as in the original conjecture. No restriction on the ranks of the two generators or on \(k,m,n\) is imposed beyond the rank of their product.

## 1. A totally nonnegative Gram representation

Write \(P=XX^*, Q=YY^*\) with full-column-rank factors (allow an empty factor for a zero matrix). Put \(W=[X\ Y]\), \(G=W^*W\), and \(D(x,y)=\operatorname{diag}(xI_{\mathrm{cols}(X)},yI_{\mathrm{cols}(Y)})\), so \(xP+yQ=WD(x,y)W^*\). The off-diagonal block of \(G\) is \(X^*Y\). Because \(PQ=X(X^*Y)Y^*\), with \(X\) injective and \(Y^*\) surjective, it has rank exactly \(\operatorname{rank}(PQ)\).

If the off-diagonal block is zero, unitaries within the two coordinate parts diagonalize \(G\) nonnegatively. Otherwise write \(X^*Y=\sigma u v^*\) for unit vectors \(u,v\) and \(\sigma>0\). Apply the Hermitian Lanczos construction to \(X^*X\) starting at \(u\) and to \(Y^*Y\) starting at \(v\). In each cyclic subspace it gives an orthonormal basis beginning with the starting vector, with a real tridiagonal matrix and positive neighboring off-diagonal entries. Indeed Gram–Schmidt on the Krylov sequence gives an upper Hessenberg matrix; Hermitian symmetry gives tridiagonality, and the next residual is taken with positive norm. The orthogonal complements of the cyclic subspaces are invariant and have zero coupling to the other coordinate part; diagonalize each complement.

Reverse the order of the first cyclic chain, follow it by the second chain in its original order, and put the diagonal spectators after them. The sole interchain entry \(\sigma\) joins the two neighboring chain endpoints. In this simultaneous Gram basis \(G\) is therefore a real symmetric positive semidefinite tridiagonal matrix with nonnegative off-diagonal entries (including zeros between blocks); \(D(x,y)\) is still diagonal with entries \(x\) or \(y\). The transformations within the two original coordinate parts commute with \(D\), and the final reordering permutes its diagonal, so this is a simultaneous unitary similarity for the two factors.

A symmetric positive semidefinite tridiagonal matrix with nonnegative off-diagonals is totally nonnegative, meaning that every minor in increasing row and column order is nonnegative. Indeed, after adding \(\epsilon I\), its positive definite tridiagonal Cholesky factor is lower bidiagonal with positive diagonal and nonnegative subdiagonal: the subdiagonal at each step is the original off-diagonal divided by a previous positive pivot. Every nonzero determinant term in a minor of a nonnegative lower bidiagonal matrix uses columns in increasing order, so its minors are nonnegative, and similarly for its transpose. Cauchy–Binet gives total nonnegativity of the product, and continuity gives it at \(\epsilon=0\).

## 2. Exterior trace and the positive-definite scope

For \(k\) larger than the number of columns of \(W\) the result is zero. Otherwise the rectangular trace identity gives
\[
 e_k((WDW^*)^m)
   =\operatorname{tr}\big[(\wedge^k(WDW^*))^m\big]
   =\operatorname{tr}\big[(\wedge^k(GD))^m\big].
\]
Indeed the \(k\)-th compounds of \(WD\) and \(W^*\) multiply in the two orders to the compounds of \(WDW^*\) and \(GD\), and \(\operatorname{tr}(UV)^m=\operatorname{tr}(VU)^m\) even for rectangular factors. Now
\((\wedge^k(GD))_{I,J}=\det G_{I,J}\prod_{j\in J}D_{jj}\).
Every entry is a nonnegative scalar times a monomial. All entries of its positive integer powers, and in particular the trace, are consequently coefficientwise nonnegative. More generally this same argument works with any diagonal array of nonnegative-coefficient polynomial entries and any Gram matrix simultaneously reducible to a totally nonnegative matrix by a unitary preserving that diagonal array up to relabeling.

The transfer to \(A=aP+bQ,\ B=cP+dQ\) (\(a,b,c,d\ge0\)) is the substitution \((x,y)=(a+ct,b+dt)\). For strictness, the scalar case is immediate. For \(n\ge2\) the two generators cannot both be positive definite. If both are singular and both \(A,B\) positive definite, all \(a,b,c,d\) must be positive. Some monomial of \(f_{k,m}\) is positive since \(P+Q\) is positive definite (the combinations are positive definite); after substitution it contributes positively in every degree. If exactly one generator is positive definite, say \(P\), then \(a,c>0\) and the positive coefficient \(f_{k,m}(1,0)\) of \(x^{km}\) already does so.

The positive-definite subfamily includes genuinely noncommuting pairs in arbitrarily high dimensions with neither generator rank one. For example let \(n\ge4\), \(2\le s\le n-2\), \(L\) the positive definite real tridiagonal matrix with diagonal 3 and off-diagonal 1, and \(W=L^{1/2}\). Use its first \(s\) columns for \(X\) and the remainder for \(Y\). The cross Gram block has rank one, while \(\operatorname{rank}P=s\), \(\operatorname{rank}Q=n-s\). The ranges of \(P,Q\) have zero intersection since \(W\) is invertible, and \(PQ\ne0\); hence \(P,Q\) cannot commute (a commuting PSD pair has product range in both). Thus \(A=P+Q,\ B=P+2Q\) are positive definite and noncommuting, with arbitrary growing ranks on both sides.

**Priority.** This uses the original paper's compound/congruence viewpoint for \(m=2\), but the rank-one block Lanczos step yields nonnegative *all* compound entries in a common Gram basis and hence handles every \(m\). Targeted searches on the original paper, the 2009 restatement, rank-one product/rank-one interaction, tridiagonal/TN and exterior BMV, and direct code search in the solved-conjectures comparison repository did not locate this hypothesis or theorem. Rank-one individual summands, usual trace BMV, and commuting pairs do not subsume the displayed high-rank positive-definite subfamily. This is not a priority certification, and we do not assert the unrestricted conjecture.
