# Generic canonical grading in every characteristic

**Theorem (Jelisiejew's Conjecture 3.21, with the exact small-characteristic scope).** Let \(k\) be any field, let \(P_{\le d}\) be the divided-power polynomials of degree at most \(d\) in \(n\ge1\) variables, and let \(f\) be general of degree \(d\). Then \(A_f=\operatorname{Apolar}(f)\) is isomorphic as a local algebra to \(\operatorname{gr} A_f\) exactly in these cases:
\[
 n=1;\qquad d\le4;\qquad d=5,\quad n\le6,\quad\operatorname{char} k\ne2;\qquad d=6,\quad n=2.
\]
“General” is a nonempty Zariski-open condition on coefficients, with geometric or function-field interpretation over a finite field; there is no assertion that the open has a rational point over a particular finite field. For \(d\ge2\) the general algebra here has embedding dimension \(n\). Degrees \(0,1\) are the field and the dual numbers, respectively. In particular the 2016 conjecture holds in its stated range, and among the primes it excluded only characteristic two changes the generic list, precisely at \(d=5,\ 2\le n\le6\).

**Sources and scope.** Joachim Jelisiejew, [*Classifying local Artinian Gorenstein algebras*](https://link.springer.com/article/10.1007/s13348-016-0183-1), published online 18 October 2016, Collect. Math. 68 (2017), 101–127, states this for characteristic different from \(2,3,5\) as Conjecture 1.2/3.21, proves the negative direction in characteristic zero (Proposition 3.20), and reports computer-checked positive cases which he notes imply the conjectured good-characteristic list by semicontinuity. He explicitly asks for a computer-free argument. The orbit and differential setup is his Theorem 2.14 and Proposition 2.18. His Example 3.17 already gives the general binary quintic in the stated good characteristic; his Corollary 3.14 gives the stronger assertion for every compressed algebra of socle degree at most four in good characteristic, credited there to Elias–Rossi, Theorem 3.1. His Example 3.15 shows that the corresponding assertion about *every* compressed cubic in characteristic two fails, and notes a similar failure for quartics in characteristic three. The theorem here is about the *generic* algebra, not every compressed algebra. The quartic interpolation input has a classical prior in Alexander–Hirschowitz, [*La méthode d'Horace éclatée*](https://doi.org/10.1007/BF01231903) (1992), Theorem 0.1; see also [Brambilla–Ottaviani](https://arxiv.org/abs/math/0701409), Theorem 1.1 in characteristic zero. Section 5 gives an independent elementary certificate for the exact point configurations used here, so no characteristic extension of that theorem is needed as an input. The contribution is the application and exact characteristic classification, not a new general quartic interpolation theorem.

## 1. Initial form and exact one-jet changes

Set \(R=k[[x_0,\ldots,x_{n-1}]]\), with maximal ideal \(\mathfrak m\); \(S_j=k[x_0,\ldots,x_{n-1}]_j\). Pair \(S_j\) with \(P_j\) by matching \(x^\alpha\) with \(X^{[\alpha]}\). The action \(\sigma\circ F\) lowers divided exponents with no factorials; \(\partial_i \sigma\) below instead denotes the ordinary derivative of the operator polynomial. Write \(F=f_d\).

For general \(F\), \(S_a\to P_{d-a},\ \sigma\mapsto\sigma\circ F\) is injective for \(a=\lfloor d/2\rfloor\). For completeness, choose \(\dim S_a\) points \(v\) in the affine chart \(x_0=1\) whose degree-\(a\) evaluations are linearly independent. Over an infinite field one can successively choose a point at which a nonzero polynomial in the current kernel does not vanish. Over a finite field make the choice geometrically, to certify a nonzero minor. Put
\[
 L_v^{[j]}=\sum_{|\alpha|=j}v^\alpha X^{[\alpha]}.
\]
Then \(\sigma\circ L_v^{[d]}=\sigma(v)L_v^{[d-a]}\) for \(\sigma\in S_a\). The vectors \(L_v^{[d-a]}\) are linearly independent because evaluations in degree \(d-a\ge a\) include the degree-\(a\) evaluations multiplied by \(x_0^{d-2a}\). Thus the sum of these divided powers gives the required witness. Injectivity follows in all degrees up to \(a\), by multiplying any nonzero lower-degree annihilator to degree \(a\). By transposing the homogeneous pairing, the Hilbert function of \(A_F\) is the compressed one, \(H_i=\min(\dim S_i,\dim S_{d-i})\).

For every \(f\) with such top \(F\), lowest-degree initial parts of elements of \(\operatorname{Ann}(f)\) annihilate \(F\), so there is a graded surjection \(\operatorname{gr} A_f\twoheadrightarrow A_F\). The vector space \(R\circ f\) has dimension \(\dim A_f\); separating operators of degree \(\le a\) from operators in \(\mathfrak m^{a+1}\) bounds this dimension by \(\dim S_{\le a}+\dim P_{\le d-a-1}\), which is precisely the compressed length of \(A_F\). Hence the displayed surjection is an isomorphism, independently of lower terms.

Let \(0\le m<d\), \(j=d-m\). Replacing a dual generator \(f\) by the functional
\[
 \sigma\longmapsto f\bigl(u\phi(\sigma)\bigr),\qquad
 u=1+u_j,\quad \phi(x_i)=x_i+v_i,\quad u_j\in S_j,\ v_i\in S_{j+1},
\]
gives an isomorphic apolar algebra; \(f\) as a functional is the coefficient-of-one perfect pairing. This substitution fixes all homogeneous parts above \(m\), and changes the \(m\)-part by the functional
\[
 \sigma\longmapsto \bigl\langle u_j\sigma+\textstyle\sum_i v_i\,\partial_i\sigma,\ F\bigr\rangle
 \quad(\sigma\in S_m).
\]
Indeed terms quadratic in the changes have degree at least \(m+2j>d\), and the linear terms have degree \(d\), so see \(F\) alone. The substitution is invertible in \(R\) because its linear part is the identity. Thus all lower parts can be removed in descending order if each map
\[
 T_{m,F}:S_m\longrightarrow P_j\oplus P_{j+1}^n,\qquad
 \sigma\longmapsto\bigl(\sigma\circ F,(\partial_i\sigma\circ F)_i\bigr)
 \tag{1}
\]
is injective. For \(m=0\) the derivative entries are zero; (1) is still injective since \(F\ne0\).

There is also a necessary first-jet condition with no characteristic restriction. When \(A_F\) has embedding dimension \(n\), an isomorphism \(A_f\simeq A_F\) lifts to an automorphism of \(R\) by taking lifts of the degree-one generators with invertible tangent map. Equal annihilators of two dual generators imply that they generate the same cyclic inverse module (the orthogonal to the common ideal), so one generator is a unit multiple of the other. It follows that \(f\) is obtained from the functional \(F\) by \(\sigma\mapsto F(u\phi(\sigma))\). If its top part is \(F\), then the constant \(u_0\) and the linear substitution \(\alpha\) of \(\phi\) alone stabilize \(F\) as a functional, by homogeneity. Replacing \(\phi\) by \(\alpha^{-1}\phi\) and \(u\) by \(u_0^{-1}\alpha^{-1}(u)\) then gives the same \(f\), and they now have identity linear part and constant one. Consequently \(f_{d-1}\) must lie in the image of the transpose of \(T_{d-1,F}\), by the exact substitution formula, not just by a tangent-space computation.

## 2. The exclusions in every characteristic

Put \(N=\dim S_2=\binom{n+1}{2}\), \(m=d-1\). If \(m\) is nonzero in \(k\), Euler's identity \(\sum_i x_i\partial_i\sigma=m\sigma\) expresses the \(P_1\) component of (1) via the \(P_2^n\) component. If \(m\) is zero in \(k\), the derivative component instead lies in the kernel of the surjective map
\[
 P_2^n\longrightarrow P_1,\qquad (G_i)\longmapsto\sum_i x_i\circ G_i.
\]
Surjectivity holds even on one \(P_2\) summand by shifting divided exponents. Thus in either case \(\operatorname{rank} T_{d-1,F}\le nN\). Outside the proposed positive list before the extra characteristic-two exclusion, \(\dim S_{d-1}>nN\): for \(d=5\) the difference has the sign of \((n-1)(n-6)\), for \(d=6,n\ge3\) the ratio is \((n+2)(n+3)(n+4)/(60n)>1\), and for \(n=2,d\ge7\) the inequality is \(d>6\); increasing \(d\) covers the other pairs.

For \(d=5\) in characteristic two, the degree-four monomials \(x^{2\alpha}\) with \(|\alpha|=2\) span an \(N\)-dimensional subspace killed by every \(\partial_i\). Its first component goes to \(P_1\), of dimension \(n<N\) if \(n\ge2\). Hence \(T_{4,F}\) is noninjective for every \(F\). In all excluded cases, take \(F\) in the open where its compressed condition and the maximal rank of this first-jet map hold. The images of its transposes are then a proper vector subbundle in the space of degree-\((d-1)\) parts. The complement yields a nonempty open set of noncanonically graded algebras by §1.

## 3. The positive degrees and the prime-specific jets

One variable gives \(A_f=k[x]/(x^{d+1})\): the top coefficient makes contraction by any nonzero operator of order at most \(d\) nonzero. We may assume \(n\ge2,d\ge2\). For compressed \(F\), (1) is already injective from its first component whenever \(m\le a\). When \(m-1\le a\), its derivative components imply that all ordinary derivatives of \(\sigma\) vanish. If the characteristic does not divide \(m>0\), this forces \(\sigma=0\). For \(d=3,m=2\) in characteristic two, \(d=4,m=3\) in characteristic three, or \(d=5,m=3\) in characteristic three, the only derivative-zero polynomials in the specified degree are the span of \(x_i^m\). They contract to linearly independent powers \(X_i^{[d-m]}\) on \(F=\sum_i X_i^{[d]}\). This certifies the additionally required nonempty open condition on \(F\); it need not be the same witness as for compression since these are nonempty opens in one irreducible coefficient space. This completes \(d\le4\).

For a quintic in odd characteristic (including characteristic zero), the remaining map is \(m=4\). Take the \(N\) points of §5 and \(F=\sum_v L_v^{[5]}\). Independent quadratic evaluations mean that the divided powers \(L_v^{[2]}\) are independent. If the derivative components of (1) vanish, then every \(\partial_i\sigma\) vanishes at every \(v\). By Euler with \(4\) invertible, these are double zeros of the quartic \(\sigma\) in projective space: its value and all first derivatives in an affine chart vanish. Section 5 implies \(\sigma=0\), proving the required nonempty open when \(2\le n\le6\).

## 4. Binary sextics

Degrees \(m\le3\) use compression. In degree \(m=4\), \(\partial_i\sigma\in S_3\) must vanish. If the characteristic is two, it remains to test the span of \(x^4,x^2y^2,y^4\). For the three points \(e_0,e_1,e_0+e_1\), evaluations on this span and on \(S_2\) are both invertible. Therefore \(\sigma\circ\sum_v L_v^{[6]}\) is injective on the required span, since the images are weighted sums of the independent \(L_v^{[2]}\). In every other characteristic \(m=4\) needs no additional condition. For \(m=5\) in characteristic different from five, use the same sum of three powers: the derivative components of (1) force all derivatives to vanish at the three points, and Euler then makes all three points double zeros of a binary quintic. It must be zero.

For \(m=5\) in characteristic five let \(f_a\) denote the coefficient of \(X^{[6-a]}Y^{[a]}\) in \(F\), take \(f_3=1,\ f_0=f_6=2\), and take all other coefficients zero. Write \(\sigma=\sum_{b=0}^5 b_b x^{5-b}y^b\) (the subscript is an index). The derivative equations have the four distinct constraints with row coefficients \(b f_{b+u}\) on \(b_b\), for \(b=1,\ldots,4\) and \(u=-1,0,1,2\), because \(5-b=-b\) in the field. Removing the invertible diagonal \(1,2,3,4\), the Hankel array has its four antidiagonal entries equal to one, with two extra corner entries equal to two. Its determinant is a unit in characteristic five, since the corner block has determinant \(2^2-1\) and the other block is an antidiagonal identity. Thus \(\sigma\) lies in \(\operatorname{span}(x^5,y^5)\). Its first component detects the two independent divided-power linear forms \(2X,2Y\), giving injectivity. All required open conditions can again be imposed simultaneously.

## 5. Elementary quartic interpolation certificate

Use indices \(0,\ldots,n-1\), \(2\le n\le6\), and write \(e_i\) for the corresponding coordinate point. In addition to all \(e_i\), take
\[
 p_{ij}=e_i+e_j+t\sum_{k\in J_{ij}} e_k,\qquad i<j,
\]
over \(k(t)\), with \(J_{ij}\) in the table below, omitting indices \(\ge n\). The points are distinct and their quadratic evaluations are independent, since at \(t=0\) the axes detect squares and then each pair detects exactly its mixed term. We prove that no nonzero quartic has zero gradient at all these points in characteristic different from two.

Suppose otherwise; multiply its coefficients by a common scalar so they are regular at \(t=0\) and at least one has nonzero constant term. At the axes the value of the gradient forces all monomials of types \(4\) and \(31\) to have zero coefficients, since \(4\) is invertible. The remaining monomials have types \(22\), \(211\), \(1111\). At \(t=0\) the in-pair gradients at \(p_{ij}\) force the \(22\) coefficients to be zero since \(2\) is invertible. For each triple, the off-pair gradient equations give all three pair sums of its three \(211\) coefficients. The \(3\times3\) system has determinant \(\pm2\), forcing their constant terms to vanish. Consequently at least one constant squarefree coefficient \(G_{ijkl}\) is nonzero.

Write \(c_{ij}^k=1_{k\in J_{ij}}\), symmetrizing in \(i,j\). The coefficient of \(t\) in the off-pair gradient in direction \(k\) at \(p_{ij}\) gives
\[
 B_i+B_j=-\sum_{\ell\notin\{i,j,k\}}c_{ij}^{\ell}G_{ijk\ell},
\]
where \(B_i,B_j\) are the \(t\)-coefficients of the \(211\) terms on that triple with squared variables \(i,j\). Terms of type \(22\) with off-pair derivative have a coefficient and an evaluation factor both divisible by \(t\), and so do not intervene. Subtract the analogous equations for pairs \(ik,jk\) to express \(B_i-B_j=-\sum_\ell(c_{ik}^\ell-c_{jk}^\ell)G_{ijk\ell}\). In the difference of the in-pair gradients \(\partial_i-\partial_j\) at \(p_{ij}\), the \(22\) term on \(ij\) cancels exactly, all other \(22\) terms are order at least \(t^3\), and the \(211\) terms contribute \(c_{ij}^k(B_i-B_j)t^2\) at lowest possible order. A squarefree term containing both \(i,j\) cancels in that difference, and a squarefree term containing just one of them is order at least \(t^3\). Thus the coefficient of \(t^2\), up to a common sign, gives the equation whose coefficient on \(G_{ijk\ell}\) is
\[
 c_{ij}^k(c_{ik}^\ell-c_{jk}^\ell)+c_{ij}^\ell(c_{i\ell}^k-c_{j\ell}^k).
 \tag{2}
\]
Indices on \(G\) are unordered. For six variables denote the squarefree constants by \(A,\ldots,O\) in the lexicographic order
\[
 0123,\ 0124,\ 0125,\ 0134,\ 0135,\ 0145,\ 0234,\ 0235,\ 0245,\ 0345,\ 1234,\ 1235,\ 1245,\ 1345,\ 2345.
\]

| Pair \(ij\) | \(J_{ij}\) | Left side of (2) summed against the squarefree coefficients |
|---|---|---|
| 01 | 4 | \(B-F\) |
| 02 | 14 | \(-G\) |
| 03 | 2 | \(A+G-H\) |
| 04 | 12 | \(-F-G\) |
| 05 | 134 | \(-C-E+2F+H\) |
| 12 | 4 | \(-K+M\) |
| 13 | 24 | \(-A-D-L\) |
| 14 | 5 | \(-F+N\) |
| 15 | 23 | \(-E+N\) |
| 23 | 05 | \(A+G-H+O\) |
| 24 | 13 | \(-M\) |
| 25 | 34 | \(-I+M+O\) |
| 34 | 025 | \(-D+G-K\) |
| 35 | 0 | \(-E+H-J\) |
| 45 | 02 | \(I-J+M\) |

All these left sides are zero. Rows \(02,24,04,01,14,15,12,34\) successively kill \(G,M,F,B,N,E,K,D\). Subtract row \(03\) from \(23\) to kill \(O\); rows \(25,45,35,03,05,13\) then kill \(I,J,H,A,C,L\). For \(n=5\), keep only pairs inside \(0,\ldots,4\) and columns \(A,B,D,G,K\); rows \(02,01,12,03,13\) kill all five. For \(n=4\), row \(03\) kills the sole remaining column \(A\). For \(n\le3\) no squarefree quartic is left to consider. This contradicts the choice of a nonzero constant term in every case. The hand-checkable table is used only for the finite interpolation claim and does not rely on a computed catalecticant rank.
