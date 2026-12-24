# Complete determinantal coupling already fails for the cyclic group of order nine

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

**Named target.** Russell Lyons, [*Determinantal probability measures*, Publ. Math. IHÉS 98 (2003), §11, pp. 205–206](https://www.numdam.org/item/10.1007/s10240-003-0016-0.pdf#page=39), asks whether the determinantal laws from the isotypic summands of a finite group's regular representation admit a simultaneous coupling with the right determinantal law for every partial union. He asks this explicitly for cyclic groups, reporting computer evidence for \(n\le7\); the question is also in [his slides, p. 21](https://rdlyons.pages.iu.edu/pdf/DetPrMsrs.pdf#page=21). His §11 already gives a complete-coupling counterexample for four **non-invariant** lines. That example does not answer the invariant or cyclic question.

**Theorem.** There is no complete coupling for \(\mathbb Z/9\mathbb Z\), even if the required partial-union identities are restricted to singletons and pairs of characters. More generally, there is none for any finite group with a quotient \(\mathbb Z/9\mathbb Z\), in particular any cyclic group of order divisible by 9. This concerns the simultaneous §11 question, not the separate two-summand §10 Question 10.1. It is not a classification of all cyclic orders.

## 1. What the pair laws require

Write \(E=\mathbb Z/9\mathbb Z\) and \(\zeta=e^{2\pi i/9}\). All Fourier characters give one-dimensional isotypic subspaces. The singleton random sets must therefore be \(\{\pi(j)\}\) for \(j\in E\), and the pair laws force disjointness, so \(\pi\) is a random permutation.

For distinct labels \(i,j\) and sites \(x,y\), the Fourier projection DPP on the two columns \(i,j\) gives
\[
 \mathbb P\big(\{\pi(i),\pi(j)\}=\{x,y\}\big)
 =\left|\det \frac13
       \begin{pmatrix}\zeta^{ix}&\zeta^{jx}\\
                       \zeta^{iy}&\zeta^{jy}\end{pmatrix}\right|^2
 =\frac{2}{81}\left(1-\cos\frac{2\pi(i-j)(x-y)}9\right).
 \tag{1}
\]
The first equality is the determinant of the principal minor of the orthogonal projection, written as the squared minor of its orthonormal basis matrix.

In particular, the image of every residue class modulo 3 must be a transversal of the three residue classes: two different labels with the same residue cannot have images with the same residue, by (1). Call a permutation with this property admissible. If \(c\in\{1,2,4\}\), define \(N_c(\pi)\) to be the number of unordered label pairs \(\{i,j\}\) for which
\[
 (i-j)(\pi(i)-\pi(j))\equiv \pm c\pmod 9 .
\]
Thus only pairs with both differences units enter these counts. There are 27 label pairs of unit difference (nine for each unoriented class), and for each such pair exactly nine possible unordered image pairs of the required product class. Taking expectations in (1) yields
\[
 \mathbb E N_c=6(1-\cos(2\pi c/9)).
 \tag{2}
\]
Consequently the proposed coupling has
\[
 \mathbb E(N_4-N_2)=6\sqrt3\sin(2\pi/9)>6.
 \tag{3}
\]
Indeed \(\sin(2\pi/9)>\sin(\pi/5)=\sqrt{(5-\sqrt5)/8}>1/\sqrt3\), the last comparison being \(7>3\sqrt5\). We show that (3) is incompatible with admissibility.

## 2. The signed pair inequality

**Lemma.** Every admissible permutation has \(N_4-N_2\le6\).

Use \(a,c\in\{0,1,2\}\) for its input and output residues. There is exactly one arrow in each cell \((a,c)\), from \(a+3b_{ac}\) to \(c+3d_{ac}\). In each row the \(b\)'s permute \(\mathbb F_3\); in each column the \(d\)'s permute \(\mathbb F_3\). Every permutation of \(\mathbb F_3\) is affine, so write
\[
 b_{ac}=s_a c+u_a,\qquad d_{ac}=t_c a+v_c,\qquad s_a,t_c\in\{1,-1\}.
\]
All digit arithmetic and subscripts in this section are modulo 3 unless taking a difference of the representatives \(0,1,2\). Write \(r_0=r_1=0,\ r_2=-1\) for the integer carry in going from \(a\) to \(a+1\): the representative difference is \(1+3r_a\). Put
\[
 U_a=r_a+u_{a+1}-u_a,\quad V_c=r_c+v_{c+1}-v_c,
 \quad L_{ac}=U_a+V_c+(s_{a+1}-s_a)c+(t_{c+1}-t_c)a.
\]
Both \(\sum_a U_a\) and \(\sum_c V_c\) are \(-1\) in \(\mathbb F_3\).

Up to sign, every unit modulo 9 is \(1+3j\) for a unique \(j\in\mathbb F_3\); these exponents add under multiplication. The weights of classes \(1,4,2\) are respectively \(w(0)=0,w(1)=1,w(2)=-1\). All pairs with distinct input and output residues are diagonals of the nine rectangles with rows \(a,a+1\) and columns \(c,c+1\). The two product exponents in such a rectangle are
\[
 j_+(a,c)=L_{ac}+s_{a+1}+t_{c+1},\qquad
 j_-(a,c)=L_{ac}-s_a-t_c.                         \tag{4}
\]
For the first diagonal, both differences are forward and contribute the two carries plus \(b_{a+1,c+1}-b_{ac}\) and \(d_{a+1,c+1}-d_{ac}\). For the other, orient the input difference forward and negate the output difference to make it forward, giving the same carries plus \(b_{a+1,c}-b_{a,c+1}\) and \(d_{a,c+1}-d_{a+1,c}\). This proves (4), and \(N_4-N_2=\sum_{a,c}(w(j_+)+w(j_-))\).

**A constant slope array.** By passing to the inverse permutation if necessary, take \(s_a=s\) constant. For each \(c\), the three entries \(U_a+(t_{c+1}-t_c)a\) have sum \(-1\), so they consist of a repeated value \(h\) and the exceptional value \(h-1\). Summing \(w\) over \(a\) in either term of (4) therefore gives a value of
\[
 g(z)=2w(z)+w(z-1),\qquad (g(0),g(1),g(2))=(-1,2,-1).
\]
The two offsets \(s+t_{c+1}\) and \(-s-t_c\) coincide exactly when \(t_c=t_{c+1}=-s\). For distinct offsets the column total is at most 1; for equal offsets it is at most 4. If the \(t\)'s are not all \(-s\), at most one column has equal offsets and the total is at most 6. If they are all \(-s\), the repeated value \(h\) is the same in every column and both offsets are zero. The total is \(2\sum_c g(h+V_c)\le6\), because \(\sum_cV_c=-1\) prevents all three arguments from equaling 1.

**Two mixed slope arrays.** Translating the input and output cyclically preserves the score and moves each exceptional slope to residue 0. To see the latter, an input translation rotates the row labels and adds an input carry constant on each row; on the other digit it replaces the old input residue by the new residue minus a constant. It therefore only rotates the \(s\)'s and leaves the \(t\)'s unchanged. Similarly an output translation only rotates the \(t\)'s. Write the new arrays as \(s=(-A,A,A),\ t=(-B,B,B)\) with \(A,B\in\{1,-1\}\). Then \(s_{a+1}-s_a=A(a-1)\) and \(t_{c+1}-t_c=B(c-1)\); absorb the linear terms into \(U,V\) without changing their sums. Formula (4) now has the form
\[
 j_\pm(a,c)=U^\pm_a+V^\pm_c+(A+B)ac\ \pm (A+B),
\]
where
\[
 U^+_a=U_a+A\mathbf 1_{a=2},\qquad U^-_a=U_a-A\mathbf 1_{a=0},
\]
and \(V^\pm\) are the same with \(c,B\). Their sums are \(-1\pm A\) and \(-1\pm B\), respectively.

Let \(\omega=e^{2\pi i/3}\). A phase sum \(\sum\omega^j\) contributes \(2/\sqrt3\) times its imaginary part to the score. If \(A=-B\), each of the two double phase sums factors. In each factorization one exponent triple has sum 0 (its phase sum is \(0\) or \(3\omega^z\)); the other has sum 1 (two equal exponents and an exponent one larger, giving \(\omega^z(2+\omega)\)). Each product has score at most 3, since \(2w(z)+w(z+1)\) takes values \(1,1,-2\).

If \(A=B\), one of the two double sums has both exponent triples of sum 0, the other both of sum 1. Every function on \(\mathbb F_3\) is a quadratic polynomial, and the sum of its values is \(2\) times its quadratic coefficient. Thus the sum-0 triples are affine; summing over \(a\) in their double phase sum selects one \(c\), since \(A+B=\pm1\) in \(\mathbb F_3\). This gives a phase \(3\omega^z\), of score at most 3. For the sum-1 triples both quadratic coefficients are \(-1\), and the quadratic part of the two-variable exponent is
\[
 -a^2-c^2+(A+B)ac=-(a\pm c)^2
\]
with the appropriate sign. Summing along its one-dimensional kernel gives zero unless the linear part vanishes along that kernel, in which case completing the remaining one-variable square gives \(3\omega^z(1+2\omega^{-1})\). Its score is at most 3 since \(w(z)+2w(z-1)\) takes values \(-2,1,1\). The two double sums therefore have total score at most 6. This proves the lemma in every case.

## 3. Quotient transfer

Let \(q:G\twoheadrightarrow\mathbb Z/9\mathbb Z\) be a quotient of a finite group, \(m=|\ker q|\). The nine characters \(\chi_j(g)=\zeta^{j q(g)}\) are distinct one-dimensional representations; their isotypic summands in the regular representation are their individual lines. From a purported complete coupling take the nine singleton random elements \(X_j\) of these lines. For any two such characters, sites in the same quotient coset have identical restriction rows and hence a zero two-point minor. Thus all nine \(q(X_j)\) are pairwise distinct almost surely and form a permutation of the quotient. For distinct quotient sites \(x,y\), there are \(m^2\) choices of their unordered lifts to a site pair, and each lift has probability \(m^{-2}\) times the corresponding right-hand side in (1), since the orthonormal character entries scale by \(|G|^{-1/2}\) instead of \(9^{-1/2}\). Pushing the pair law down to the quotient exactly recovers (1), contradicting the lemma.

**Scope and priority.** The argument uses invariant Fourier lines, unlike Lyons's non-invariant example in the same section. It needs no joint determinantal structure of the coupling and rules it out even with only the pair union requirements. Targeted searches for the published §11 complete-coupling question, cyclic Fourier permutations, and order-nine obstructions did not locate a previous answer of this form.

An [offline integer replay](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/lyons-fourier-complete-determinantal-coupling-replay.js) independently checks the signed-pair maximum over all 46,656 admissible permutations. It is not an input to the human proof.

## Reviewed companion from the December campaign

Exact deterministic replay supports K0581 admitted lead. Independently executed Node script: enumerated exactly 46,656 admissible permutations of Z/9, signed-pair maximum exactly 6. Preserve as supplementary finite verification; mathematical proof does not depend on exhaustive enumeration. See [lyons-fourier-complete-determinantal-coupling-replay](supporting/lyons-fourier-complete-determinantal-coupling-replay.js).
