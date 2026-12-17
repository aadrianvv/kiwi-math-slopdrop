# No finite universal test size for the Schur–Agler class of a polydisk

Independently checked research draft, 17 December 2026.

**Theorem.** For every fixed \(d\ge3\), no finite carrier dimension suffices to test the scalar Schur–Agler unit ball on \(\mathbb D^d\). More quantitatively, for every integer \(M\ge1\) there is an explicit real rational homogeneous polynomial of degree \(2M\), using only three variables, whose Schur–Agler norm is \(3\) but whose norm supremum over all commuting contraction tuples of size at most \(2M\) is strictly smaller than \(3\).

This answers the question in Agler–McCarthy–Young, *Calcular algebras* (2019), Example 1.8: the least universal test carrier has countably infinite dimension for each \(d\ge3\), while it has dimension one for \(d=1,2\). The infinity statement concerns a universal dimension **independent of the tested function**, not an obstruction to computing the norm of any one polynomial by finite tuples of sufficiently large size.

For a polynomial \(p\), define \(\|p\|_{\rm SA}\) by allowing commuting contractions with norms at most one on arbitrary complex Hilbert spaces. The value of this supremum is unchanged if all the contractions must have norm strictly less than one, or if their joint spectrum must lie in the open polydisk: replacing each by \(\rho T_i\), \(\rho\uparrow1\), makes the norms strictly less than one and \(p(\rho T)\to p(T)\) in norm. The same argument applies with a fixed size bound. The proof works in the compact closed contraction sets to establish strict finite-size gaps.

## 1. A rigid three-variable quadratic

Let \(J\) denote the \(3\)-by-\(3\) all-ones matrix. Define \(A=I-J/3\), the real orthogonal projection onto the plane perpendicular to \((1,1,1)\), and let
\[
 q(z)=\sum_{i,j=1}^3 A_{ij}z_i z_j
     =\frac23\left(\sum_i z_i^2-\sum_{i<j}z_i z_j\right).
\]
For a commuting contraction triple \(S_i\) and unit vectors \(\xi,\eta\), set \(u=(S_i\xi)_i,\ v=(S_i^*\eta)_i\). Use inner products linear in the first variable. Then
\[
 |\langle q(S)\xi,\eta\rangle|
   =|\langle (A\otimes I)u,v\rangle|
   \le \|(A\otimes I)u\|\,\|v\|
   \le \|u\|\,\|v\|\le3. \tag{1}
\]
Conversely, choose real unit vectors \(w_i\in\mathbb R^2\) with mutual inner products \(-1/2\), for example the three equilateral directions. On \(\mathbb C\oplus\mathbb C^2\oplus\mathbb C\) take the Varopoulos–Holbrook contractions
\[
 S_i(a,h,b)=(0,a w_i,w_i^{\mathsf T}h).
\]
They commute, and \(S_iS_j(a,h,b)=(0,0,a\,w_i^{\mathsf T}w_j)\). Their coefficient \(\sum A_{ij} w_i^{\mathsf T}w_j\) is the sum of three diagonal contributions \(2/3\) and six off-diagonal contributions \(1/6\), namely \(3\). Thus \(\|q\|_{\rm SA}=3\) and this value is attained in dimension four. The evaluation is the known equilateral block mechanism. What is needed next is its **necessary equality structure**, for arbitrary extremizing tuples, not just this example.

Suppose a finite-dimensional triple has \(\|q(S)\|=3\). Take unit vectors \(\xi,\eta\) for which \(\langle q(S)\xi,\eta\rangle=3\). Equality in (1) gives all \(\|u_i\|=\|v_i\|=1\), \((A\otimes I)u=u\), and \(u=v\). In particular \(\sum_i S_i\xi=0\). Also
\[
 S_i^2\xi=S_i u_i=S_i S_i^*\eta=\eta, \tag{2}
\]
since \(\|S_i^*\eta\|=1\) and \(I-S_iS_i^*\) is positive semidefinite. Applying each \(S_i\) to the zero sum and using (2) and commutation gives three linear equations for \(S_1S_2\xi,S_1S_3\xi,S_2S_3\xi\); each pairwise sum is \(-\eta\). Hence
\[
 S_iS_j\xi=-\eta/2\qquad (i\ne j). \tag{3}
\]
For distinct \(i,j\), commutation gives
\[
 S_i\eta=S_i S_j^2\xi=S_j(S_iS_j\xi)=-S_j\eta/2.
\]
Exchanging \(i,j\) forces \(S_i\eta=0\). Therefore every finite-dimensional norm-attainer has a unit vector with
\[
 S_i^2\xi=\eta\ne0,\qquad S_i^3\xi=0 \quad (i=1,2,3). \tag{4}
\]

## 2. Inflate the degree without inflating the norm

Set \(p_M(z)=q(z_1^M,z_2^M,z_3^M)\) and ignore the other variables if \(d>3\). For any commuting contraction tuple \(T\), its powers \(T_i^M\) commute and are contractions. Thus \(\|p_M(T)\|\le3\).

For equality we record an elementary simultaneous-root construction. If \(S_1,S_2,S_3\) is any commuting contraction triple on \(H\), form the orthogonal direct sum of copies of \(H\) indexed by \(a\in(\mathbb Z/M\mathbb Z)^3\). On the summand with index \(a\), let \(R_i\) move to the summand with index \(a+e_i\). It applies \(S_i\) to the vector on the transition \(a_i=M-1\) to \(0\), and applies the identity otherwise. Each \(R_i\) is a contraction because it bijectively permutes the summands with contractive weights. The \(R_i\) commute because the two moves change disjoint index coordinates, and their possible weights \(S_i,S_j\) commute. Finally \(R_i^M=\bigoplus_a S_i\), since a complete cycle in direction \(i\) wraps once. Apply this to the four-dimensional triple of §1. On \(4M^3\) dimensions \(p_M(R)=\bigoplus_a q(S)\) has norm \(3\). This establishes the full norm, and in particular shows that some finite matrix size still suffices for this particular polynomial.

## 3. Exact attainment forces a long nilpotent orbit

If a finite tuple \(T\) attains \(\|p_M(T)\|=3\), then \(S_i=T_i^M\) attains the norm of \(q\). By (4), for a nonzero vector \(\xi\),
\[
 T_1^{2M}\xi\ne0,\qquad T_1^{3M}\xi=0.
\]
Let \(L\) be the smallest integer with \(T_1^L\xi=0\). Then \(L\ge2M+1\), and \(\xi,T_1\xi,\ldots,T_1^{L-1}\xi\) are linearly independent: from a supposed nonzero relation take its earliest nonzero coefficient at index \(j\), and apply \(T_1^{L-1-j}\) to isolate that coefficient times \(T_1^{L-1}\xi\). Thus the dimension is at least \(2M+1\).

The set of commuting \(d\)-tuples of \(m\)-by-\(m\) contraction matrices is compact for a fixed \(m\): boundedness is immediate, and the contraction and commutation conditions are closed. The evaluation norm is continuous on it. If \(m\le2M\), its maximum is therefore strictly less than \(3\), not merely unattained. Equivalently, on the finite union of dimensions \(m\le2M\) the common maximum \(b_M<3\). Taking a positive scalar \(a\) with \(3a>1\) and \(a b_M<1\) gives a polynomial \(a p_M\) contractive under all those finite tests, but not in the Schur–Agler unit ball. The latter remains true for a strictly contractive witnessing tuple by scaling the \(R_i\) toward the origin by a factor sufficiently near one. Given any proposed finite universal dimension \(m\), choose \(2M\ge m\).

## 4. Identification with the 2019 question and scope

In J. Agler, J. E. McCarthy and N. J. Young, [*Calcular algebras*](https://www.math.wustl.edu/~mccarthy/public_papers/Einheitsstellensatz.pdf), 2019, Example 1.8, the class \(\mathcal H(\mathcal S(\mathcal C))\) on a fixed carrier is exactly the commuting contraction tuples on that carrier with Taylor spectrum in the open polydisk. The example asks for the least carrier dimension giving \(\mathcal S(\mathcal H(\mathcal S(\mathcal C)))=\mathcal S(\mathcal C)\), including whether it must be infinite when \(d\ge3\). The polynomial separators above are already contractive on the larger closed contraction sets of that finite size and so refute equality on every finite carrier. The separable infinite carrier suffices by their Theorem 1.3; its proof specifically reduces to separable carriers. Their same example records the known scalar sufficiency for \(d=1,2\) by von Neumann and Andô. We do not decide whether the full Schur–Agler class coincides with \(H^\infty\) as a set for any \(d\ge3\).

The classical three-variable finite-matrix gap originates with Kaijser–Varopoulos and Holbrook. The equilateral block is Holbrook's, as recorded with details in M. Hartz and Y. Wang, [*On the Schur–Agler Norm*](https://arxiv.org/abs/2602.14047), 2026, Example 9.3. The quadratic projection polynomial used here is an elementary symmetric member of their Example 6.4 family (after normalization). [Clouâtre–Dor-On, Corollary 5.15](https://arxiv.org/abs/2101.09776) proves residual finite-dimensionality for the maximal C*-cover, which also does not give a uniform size bound. Hartz–Wang Proposition 4.2 shows that finite nilpotent or finite diagonalizable matrices of **unrestricted** size suffice for the norm; that is fully consistent with this theorem. The new argument forces long nilpotent cyclic strings in **every exact attaining tuple** and uses compactness to separate every proposed universal size. Targeted searches for Example 1.8, finite universal test size, and simultaneous powers in this setting found those inputs but did not find the full infinite-dimension result. This is a screened novelty assessment, not an exhaustive priority claim.