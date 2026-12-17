# Shumyatsky's coprime commutator conjecture for \(\mathrm{PSL}_3(q)\)

**Theorem.** For every prime power \(q\ge5\), every element of \(\mathrm{PSL}_3(q)\) is a commutator of a unipotent and a semisimple element (images of such elements of \(\mathrm{SL}_3(q)\)). Their orders are respectively a power of the field characteristic and coprime to it. Thus this proves the complete infinite projective special linear rank-two family in [Kourovka Notebook 18.117](https://alglog.org/20tkt.pdf#page=136), with the three smaller fields covered for coprime commutators by [Ferudun's exact bounded-group work](https://eulersolve.org/papers/kou-18-117/) (each small group has order below \(10^9\)). The unipotent–semisimple refinement is claimed only for \(q\ge5\); nothing here covers all groups of Lie type or all finite simple groups.

Use the convention \([x,y]=xyx^{-1}y^{-1}\), which makes no difference to the conjecture. In the proof, conjugating a target by \(\mathrm{GL}_3(q)\) is allowed: this preserves both factor types and the determinants of the factors. Put \(K=\mathbb F_q\).

## 1. Opposite unipotent factors give a semisimple conjugator

Let \(L,U\) be lower and upper unitriangular, respectively, with first subdiagonal entries \(a=L_{21}\), \(c=L_{32}\), and first superdiagonal entries \(x=U_{12}\), \(z=U_{23}\), all nonzero. Write \(A=ax\) and \(C=cz\). If \(A/C\) is a cube in \(K^\times\), then \(L\) and \(U^{-1}\) are conjugate by some \(y\in\mathrm{SL}_3(q)\). In fact let \(J\) reverse the three basis vectors, with determinant \(-1\). The first superdiagonal entries of \(JLJ^{-1}\) are \(c,a\), whereas those of \(U^{-1}\) are \(-x,-z\). Let D have ratios \(d_1/d_2=-c/x\), \(d_2/d_3=-a/z\), normalized by \(d_3=1\), so conjugation by D^−1 changes these two entries as desired. The determinant of D is \(-a^2c/(xz^2)\). A further conjugation by \(I+sE_{12}\) can prescribe the remaining top right entry, since the \(23\) entry is nonzero; it has determinant one. Inverting the total conjugator, so that it takes U^−1 to L, gives determinant \(a^2 c/(xz^2)=(ac)^3/(AC^2)\). It is a cube exactly when \(A/C\) is a cube. Multiplying the conjugator by a scalar achieves determinant one.

Both matrices are regular unipotents; their unique complete invariant flags are the ascending and descending coordinate flags, respectively, as seen from the kernels of the first two powers of the nilpotent parts. Thus \(y\) sends the ascending flag to the descending flag and has the form \(JT\) with \(T\) invertible upper triangular. Therefore \(y_{31}=T_{11}\ne0\) and \((y^{-1})_{31}=(T^{-1})_{33}\ne0\). The matrices \(y_s=y(I+sE_{13})\), \(s\in K\), still have determinant one and give the same conjugation from \(U^{-1}\) to \(L\). Their traces and inverse traces are
\[
 t_s=\operatorname{tr}(y)+s y_{31},\qquad
 u_s=\operatorname{tr}(y^{-1})-s(y^{-1})_{31}.
\]
The characteristic polynomial \(X^3-t_sX^2+u_sX-1\) has discriminant \(t_s^2u_s^2-4t_s^3-4u_s^3+18t_su_s-27\). In any characteristic this is a degree-four polynomial in \(s\) with nonzero leading coefficient \(y_{31}^2 (y^{-1})_{31}^2\). Since \(q>4\), some \(s\) makes the discriminant nonzero. Then \(y_s\) is semisimple and \(LU=y_s U^{-1}y_s^{-1}U=[y_s,U^{-1}]\), the desired commutator.

## 2. All cyclic targets admit these two factors

For cyclic \(g\in\mathrm{SL}_3(q)\), put \(T=\operatorname{tr}g\), \(S=\operatorname{tr}g^{-1}\). Choose \(A,C\in K^\times\) with \(A+C=T-3\) and \(A/C\) a cube. If \(T-3=0\) use \(A=-C\), since \(-1\) is a cube. Otherwise choose a cube \(r\ne-1\) and take \(C=(T-3)/(1+r)\), \(A=rC\). There are at least two nonzero cubes because \(q>4\).

Let
\[
 L=\begin{pmatrix}1&0&0\\a&1&0\\0&c&1\end{pmatrix},\qquad
 U=\begin{pmatrix}1&x&t\\0&1&z\\0&0&1\end{pmatrix},\qquad
 a,c\in K^\times,\quad x=A/a,\quad z=C/c .
\]
The traces of \(LU\) and \((LU)^{-1}\) are \(3+A+C\) and \(3+A+C+ac(xz-t)\), respectively. Set \(t=xz-(S-T)/(ac)\). Then \(LU\) and \(g\) have the same characteristic polynomial, including the constant coefficient \(-1\). The first basis vector is cyclic for \(LU\): its image has second coordinate \(a\) and third coordinate zero, and its second iterate has third coordinate \(ac\). The two cyclic matrices with the same characteristic polynomial are \(\mathrm{GL}_3(q)\)-conjugate. Section 1 applies.

## 3. The noncyclic targets

Aside from scalar matrices and scalar multiples of a transvection, the only noncyclic possibilities in dimension three are semisimple \((\lambda,\lambda,\lambda^{-2})\) with \(\lambda^3\ne1\). This follows directly from invariant factors: a noncyclic invertible matrix has minimal polynomial of degree at most two, and a degree-two irreducible minimal polynomial alone is impossible in dimension three. A scalar projects to the identity. A scalar multiple of a transvection projects to a transvection, since its scalar must have cube one. A transvection \(I+dE_{12}\) is \([\operatorname{diag}(r,1,r^{-1}),I+(d/(r-1))E_{12}]\) for any \(r\in K^\times\setminus\{1\}\), and arbitrary conjugates follow.

For the remaining semisimple case choose the representative
\[
 h=\lambda I+v w^{\mathsf T},\qquad v=(1,1,1)^{\mathsf T},\qquad
 w=(1-\lambda,\lambda^{-1}-1,\lambda^{-2}-\lambda^{-1})^{\mathsf T}.
\]
Since \(w^{\mathsf T}v=\lambda^{-2}-\lambda\ne0\), this rank-one perturbation has exactly the required eigenspaces and eigenvalues. The leading \(1\)- and \(2\)-minors of \(h\) are both 1 (for the latter use \(\lambda^2+\lambda(w_1+w_2)=1\)). Since \(\det h=1\), ordinary Gaussian elimination gives lower and upper unitriangular \(h=LU\). The first sub/superdiagonal entries are \(a=w_1\), \(x=w_2\), \(c=\lambda w_2\), \(z=\lambda w_3\): after the first pivot the remaining Schur complement is \(\lambda I_2+\lambda v' (w')^{\mathsf T}\), with next pivot 1. All four entries are nonzero because \(\lambda\ne1\), and \(ax=w_1w_2=\lambda^2w_2w_3=cz\). Thus §1 applies again.

## Literature and scope

The older [Shumyatsky alternating theorem](https://arxiv.org/abs/1208.3177), [Pellegrini–Shumyatsky for \(\mathrm{PSL}_2(q)\)](https://arxiv.org/abs/1209.6377), [Lucchini–Spiga](https://arxiv.org/abs/2504.02330) and [Ferudun](https://eulersolve.org/papers/kou-18-117/) give different families and bounded checks. The ambient GL factorization of prescribed eigenvalues or into two regular unipotents is classical but does not by itself provide their required \(\mathrm{SL}_3\) conjugacy or the semisimple conjugator; these are the arithmetic and discriminant steps in §1. The identity \([x,y]\) without the coprime orders is the classical Ore result and not the new scope. Focused priority searches did not locate the unbounded \(\mathrm{PSL}_3(q)\) family.