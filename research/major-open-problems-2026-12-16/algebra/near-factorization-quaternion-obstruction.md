# No nontrivial near-factorization of a generalized quaternion 2-group

Supplement to the Swan manuscript, with an independent norm argument. The Swan class criteria alone give only \(\pm1\bmod8\) on these groups. A targeted primary search for quaternion or dicyclic near-factorizations, including [Kreher–Paterson–Stinson, arXiv:2411.15884v2](https://arxiv.org/html/2411.15884v2) and the [1990 de Caen et al. paper](https://combinatorialpress.com/ars-articles/volume-029-ars-articles/near-factors-of-finite-groups/), did not find the result. Keep priority provisional.

**Theorem.** For every \(n\ge3\), the generalized quaternion group \(G=Q_{2^n}\) has no nontrivial near-factorization.

Let \(m=2^{n-1}\), and present \(G\) with generators \(x,y\), \(x^m=1,\ y^2=z=x^{m/2},\ yxy^{-1}=x^{-1}\). Thus \(z\) is a central involution. Suppose \(A\times B\to G\setminus\{1\}\) is a bijection by multiplication, with \(|A|,|B|\ge2\). Put \(a=\sum_{g\in A}g,\ b=\sum_{g\in B}g\), so that \(ab=\Sigma_G-1\).

Choose a primitive \(m\)th root \(\omega\). A nontrivial two-dimensional complex representation is
\[
\rho(x)=\begin{pmatrix}\omega&0\\0&\omega^{-1}\end{pmatrix},\qquad
\rho(y)=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
\]
The defining relations hold, and \(\rho(z)=-I\), so the norm sum \(\rho(\Sigma_G)\) is zero by pairing \(g,z g\). Write \(a=P(x)+Q(x)y\) with \(P,Q\) the two \(0,1\) coset polynomials of degree less than \(m\). Then
\[
D_A:=\det\rho(a)
= P(\omega)P(\omega^{-1})+Q(\omega)Q(\omega^{-1}).
\tag{1}
\]
The same formula gives \(D_B\). From \(\rho(a)\rho(b)=-I\) we obtain \(D_A D_B=1\). These are algebraic integers in \(K=\mathbb Q(\omega+\omega^{-1})\), because each summand is an algebraic integer fixed by complex conjugation. Hence \(D_A\) and \(D_B\) are units there.

Each of the summands in (1) is either zero or totally positive in \(K\): every real embedding extends to an embedding of the full cyclotomic field, where the corresponding value is an absolute square, strictly positive if nonzero. If both summands were nonzero, the absolute norm of \(D_A\) would strictly exceed the norm of the first summand by comparison in each embedding. But a nonzero totally positive algebraic integer has positive integer norm at least one, and \(D_A\), a totally positive unit, has norm exactly one. Contradiction. Thus exactly one of \(P,Q\) vanishes at \(\omega\), and the same statement holds for \(B\).

Since \(m\) is a power of two, \(\Phi_m(X)=X^{m/2}+1\). For a polynomial \(P\) of degree \(<m\), \(P(\omega)=0\) means exactly that its coefficient at \(X^j\) equals its coefficient at \(X^{j+m/2}\), for every \(0\le j<m/2\): reduce mod \(X^{m/2}+1\). Consequently the vanishing coset part of each of \(A,B\) is invariant under multiplication by \(z\). These parts are **nonempty**. Indeed the sign character \(\chi\) equal to \(1\) on \(\langle x\rangle\) and \(-1\) on \(\langle x\rangle y\) takes \(ab=\Sigma_G-1\) to \(\chi(a)\chi(b)=-1\); both integer differences of two coset sizes thus have absolute value one. A factor supported in only one coset would have size one.

Choose \(a_0,b_0\) in the nonempty \(z\)-invariant parts of the two factors. Then \((a_0,b_0)\) and \((z a_0,z b_0)\) are distinct pairs with the same product, a contradiction.

The only use of the 2-power order in this proof is the final single-orbit implication \(P(\omega)=0\Rightarrow\) central invariance of that full coset part. For general dicyclic groups with cyclic rotation order not a power of two there are several conductor orbits in the central-odd characters, and the branch that vanishes may vary between those orbits. For semidihedral 2-groups the faithful determinant is a difference of relative norms in a non-real fixed field rather than a sum of absolute squares; the positivity argument does not apply. Combined with the Swan manuscript, the only remaining unresolved noncyclic 2-group family for this approach is semidihedral; dihedral groups already have explicit constructions for every feasible size pair.
