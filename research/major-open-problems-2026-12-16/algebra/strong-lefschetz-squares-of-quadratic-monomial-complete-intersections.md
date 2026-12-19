# Strong Lefschetz for the square of a quadratic monomial complete intersection

Research proof, 19 December 2026.

Let \(A_n=K[x_1,\ldots,x_n]/(x_1^2,\ldots,x_n^2)^2\), for \(n\ge1\). The strong Lefschetz property means that there is a linear form \(L\) such that every map \(L^t:(A_n)_i\to(A_n)_{i+t}\) has maximal rank.

**Theorem.** For \(n=1\) the property holds over every field. For \(n\ge2\) it holds exactly in the following cases:
\[
 \operatorname{char}K=0,\qquad
 \operatorname{char}K>n+2,\qquad
 \operatorname{char}K=3\ \text{and }n\in\{2,3\}.
\]
In each positive case \(L=\sum_i x_i\) is a strong Lefschetz element, also over finite fields.

[Boij–Fröberg–Lundqvist, Theorem 22 and its preceding paragraph (2018)](https://arxiv.org/pdf/1612.00411#page=11) prove the weak property for odd \(n\) in characteristic zero and expect it for even \(n\). [Gasanova–Lundqvist–Nicklasson, end of §2 (2022)](https://arxiv.org/pdf/2006.14453#page=4) explicitly leave the strong property open and repeat the even-\(n\) weak expectation. The theorem settles this family in [Fröberg–Lundqvist, Problem H, as reported in the 2018 survey §2.3](https://link.springer.com/article/10.1007/s40598-018-0088-z), without classifying other pairs of exponents or the weak property in the smaller characteristics. Targeted searches on the exact square-of-squares family found no subsequent strong-property theorem.

## 1. Boolean blocks and primitives

Let \(B=K[x_1,\ldots,x_n]/(x_1^2,\ldots,x_n^2)\), with basis the squarefree monomials. On this basis define \(E_q\) to adjoin \(x_q\), giving zero if it is already present, and \(D_q\) to delete \(x_q\), giving zero if absent. Put \(E=\sum_q E_q,\ D=\sum_q D_q,\ H_q=[D_q,E_q]\). The local \(H_q\) is \(1\) on monomials omitting \(x_q\) and \(-1\) on monomials containing it. We have
\[
 [D,E]|_{B_s}=(n-2s)I,\quad [D,H_q]=-2D_q,\quad
 [D_q,E]=H_q,\quad [H_q,E]=-2E_q.
 \tag{1}
\]
Every surviving monomial of \(A_n\) is uniquely either squarefree or \(x_q^2\) times a squarefree monomial for a single \(q\). Thus as a graded vector space \(A_n=B\oplus B(-2)^n\), with the second summand a stable subspace for \(L\). Multiplication by \(L\) acts by
\[
 L(v,(w_q)_q)=(Ev,(Ew_q+D_q v)_q).
 \tag{2}
\]
In particular the new off-diagonal term is the deletion of the variable just raised to its square.

We first work in characteristic zero or \(p>n+2\), extending scalars to an algebraically closed field without changing ranks. For \(0\le s\le\lfloor n/2\rfloor\) let \(P_s=B_s\cap\ker D\). The usual Boolean Lefschetz decomposition is a direct sum of strings
\[
       B=\bigoplus_s\bigoplus_{a=0}^{n-2s} E^a P_s.
 \tag{3}
\]
For a self-contained verification, tensor one coordinate at a time. If an old primitive \(v\) has string length \(r+1\), the two new primitives are \(v\otimes1\) and, when \(r\ge1\), \(r v\otimes x-Ev\otimes1\), with lengths \(r+2\) and \(r\) respectively. Here \(D Ev=rv\) by (1). At each overlapping weight \(t=1,\ldots,r\) the two string vectors in the basis \(E^t v\otimes1,E^{t-1}v\otimes x\) have coordinates \((1,t)\) and \((-1,r-t+1)\), of determinant \(r+1\). The endpoints follow from the same formulas. Every such determinant and the nonzero lowering coefficients \(a(n-2s-a+1)\) are invertible in the claimed characteristics. This proves (3) and \(\dim P_s=\binom ns-\binom n{s-1}\), using the convention that \(\binom n{-1}=0\).

As \(S_n\)-modules the \(P_s\)'s are irreducible and pairwise nonisomorphic. One elementary verification uses the decomposition \(B_s=EB_{s-1}\oplus P_s\). In the permutation basis of \(s\)-subsets, the endomorphism algebra commuting with \(S_n\) has dimension \(s+1\), since pairs of \(s\)-subsets have \(s+1\) intersection-size orbits for \(2s\le n\). Maschke applies, and induction from \(B_0\) shows that the new nonzero summand \(P_s\) must be exactly one new simple module: a repeated old simple would increase the endomorphism dimension by at least three, and two new ones by at least two.

## 2. Three nonzero primitive couplings

Fix \(v\in P_s\) and \(\ell=n-2s+1\), so its Boolean string has length \(\ell\). Define \(T_q v\) as the primitive component of \(H_qv\) in \(P_s\), and \(U_qv\) as that of \(E_qv\) in \(P_{s+1}\) when this latter primitive space exists. For \(\ell\ge2\), and respectively \(\ell\ge3\), (1) gives
\[
 H_qv=T_qv-\frac{2}{\ell+1}E D_qv,\qquad
 E_qv=U_qv+\frac{1}{\ell-1}E T_qv-
                    \frac{1}{\ell(\ell+1)}E^2D_qv .
 \tag{4}
\]
Indeed \(D_qv\in P_{s-1}\), \(D H_qv=-2D_qv\), and \(DE_qv=H_qv\). In (3) the corresponding lowering constants are \(D E D_qv=(\ell+1)D_qv,\ DET_qv=(\ell-1)T_qv,\ DE^2D_qv=2\ell E D_qv\). These identities verify the primitive remainders in (4).

The \(q\)-th shifted-layer component of \(L^t(v,0)\) is
\[
 \sum_{a=0}^{t-1}E^{t-1-a}D_qE^a v
   =t E^{t-1}D_qv+\binom{t}{2}E^{t-2}H_qv
                     -2\binom{t}{3}E^{t-3}E_qv ,
\]
where terms with zero binomial coefficient are omitted. This is obtained by commuting \(D_q\) past powers of \(E\) using (1). At \(t=\ell\) the Boolean component is zero; substitution of (4) gives the layer relation
\[
  \bigl(L^\ell(v,0)\bigr)_q=
    \frac{\ell+2}{3}E^{\ell-1}D_qv
    +\frac{\ell(\ell+1)}6 E^{\ell-2}T_qv
    -\frac{\ell(\ell-1)(\ell-2)}3 E^{\ell-3}U_qv .
 \tag{5}
\]
The three terms respectively lie in strings starting in primitive degrees \(s-1,s,s+1\) of \(B\). For \(\ell=2\) the last term is absent; the first two follow directly from the first identity (4). For \(\ell=1\) only the first term \(D_qv\) occurs by (2).

The \(n\)-tuples of primitive maps \(D_q,T_q,U_q\) are equivariant under permutation of coordinates, and each map to its tuple is nonzero whenever needed:
* For \(s\ge1\), delete a coordinate from \(v=\prod_{a=1}^s(x_{2a-1}-x_{2a})\in P_s\) to see \(D_q\ne0\).
* For \(2s<n\) use the same \(v\) and a coordinate \(q\) omitted from it: \(H_qv=v\), so \(T_qv=v\).
* For \(2s+2\le n\) choose two omitted coordinates \(q,q'\). The primitive \(g=v(x_q-x_{q'})\) has standard monomial dot product \(\langle E_qv,g\rangle=2^s\ne0\). Since \(D\) is the transpose of \(E\) for this pairing, \(g\) annihilates \(E B_s\), so the projection \(U_qv\) is nonzero.

## 3. Every multiplication power has maximal rank

Let \(i<j\) and \(t=j-i\). If \(i+j\le n\), both diagonal maps in (2) are injective by their centered Boolean strings. If \(i+j\ge n+4\), both are surjective: the layer is shifted by two, hence its center is \((n+4)/2\). The full block maps then have the same respective property. We can assume \(0\le i<j\le n+2\). For \(i=0\) the map is injective, since at each degree \(j\le n+2\) a submonomial of \(x_1^3 x_2\cdots x_n\) has nonzero multinomial coefficient in \(L^j\).

For the remaining cases \(i\ge1\) and \(c=i+j-n\in\{1,2,3\}\), the Boolean diagonal map is surjective, the shifted layer map injective. It therefore suffices to show injectivity of the induced off-diagonal map from the Boolean kernel to the layer cokernel. A kernel summand in (3) has vectors \(E^a v\) with \(v\in P_s\), \(a=i-s\), such that \(i\le n-s<j\). In particular \(0\le a\le c-1\le2\). The layer cokernel includes the primitive strings of \(P_{i-1}\): their source degree \(i-2\) is below the primitive start, whereas their target degree \(j-2\) is in the string since
\[
 i-1\le j-2\le n-(i-1),\qquad i-1\le\lfloor n/2\rfloor .
\]
The first inequalities use \(j>i\) and \(c\le3\), the last uses \(2i+1\le i+j\le n+3\).

The lift of \(E^a v\) to \(A_n\) differs from \(L^a(v,0)\) only by a layer vector in degree \(i\), irrelevant modulo the layer image under \(L^t\). Hence its induced layer image is read from \(E^{j-s-\ell}\) times (5), since \(j-s\ge\ell\). Project onto the strings with primitive index \(i-1\). The offset \((i-1)-s=a-1\) selects respectively \(D_q,T_q,U_q\) for \(a=0,1,2\). This selected string exists in the target degree by the preceding inequalities. For \(a=0\) we have \(s=i\ge1\); for \(a=1,2\), the condition \(i\le n-s\) gives \(n-2s\ge a\), exactly the required condition for the primitive witnesses above. Each displayed rational multiplier is nonzero in the allowed characteristics; in the only factor \(\ell+2\) that could reach \(n+3\), we have \(s\ge1\) so \(\ell+2\le n+1\). Thus on every source \(P_s\) the projected map is nonzero. Its target is \(S_n\)-equivariant, and the source summands are distinct simple modules, so the sum of these maps is injective. This is stronger than needed for maximal rank in the only mixed cases and proves the strong property.

## 4. Small characteristics and the exceptions

For \(n=1\) the algebra is \(K[x]/(x^4)\). For \(n\ge2\) the top degree of \(A_n\) is \(n+2\), with basis \(x_q^3\prod_{r\ne q}x_r\). In the \((n+2)\)-nd power of any linear form the coefficient of each such monomial is the corresponding product of linear coefficients times \((n+2)!/6\). This is zero in every characteristic \(0<p\le n+2\) except \(p=3,n=2,3\). All those other characteristics therefore fail the top injectivity map for every linear form.

In characteristic three, \(L^3=\sum_q x_q^3\). For \(n=2\), \(L^3:(A_2)_1\to(A_2)_4\) exchanges the two top basis directions (up to ordering), and \(L^4(1)\ne0\). Below the top degree there are no relations, and maps into degree four from positive degrees inherit surjectivity from this isomorphism. This proves SLP.

For \(n=3\), \(L^4:(A_3)_1\to(A_3)_5\) has matrix \({\bf1}{\bf1}^T-I_3\) in the top basis indexed by the cubed variable, so it is invertible. This gives all maps to degree five from positive degrees up to degree five by factorization, and \(L^5(1)\ne0\). Below degree four, multiplication is the unrestricted polynomial map. The remaining targets are in degree four. \(L^4(1)\ne0\) and \(L^3:(A_3)_1\to(A_3)_4\) is injective since its basis images have disjoint nonempty supports. For \(L:(A_3)_3\to(A_3)_4\), with distinct \(q,r,s\), the three monomials \(x_q^3,x_q^2 x_r,x_q^2 x_s\) map onto the block \(x_q^3x_r,x_q^3x_s,x_q^2x_r x_s\) with determinant \(-2\). Finally if \(L^2(\sum_q a_q x_q^2+\sum_{q<r}b_{qr}x_q x_r)=0\), the coefficients of \(x_q^3 x_r\) give \(b_{qr}=-2a_q=-2a_r\), so all \(a_q=a\). The coefficients of \(x_q^2 x_r x_s\) then give \(-8a=0\); thus the map from degree two to four is injective. This completes the characteristic classification.
