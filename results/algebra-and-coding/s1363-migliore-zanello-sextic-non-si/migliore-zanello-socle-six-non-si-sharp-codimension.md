# Migliore–Zanello's socle-six threshold: the first unimodal non-SI Gorenstein vector has codimension nine

**Theorem.** In characteristic zero or odd characteristic, a standard graded Artinian Gorenstein algebra of socle degree six with a unimodal Hilbert vector that is not a Stanley–Iarrobino sequence exists exactly in codimensions \(r\ge9\). The witness at \(r=9\),
\[
                         (1,9,11,14,11,9,1),                           \tag{1}
\]
is defined over **every** field, including characteristic two. In characteristic zero or characteristic at least seven it is the **only** unimodal non-SI Hilbert vector at \(r=9\). The lower bound in characteristic two is left open.

[**Migliore–Zanello, Question 3.8, p. 9**](https://academicweb.nd.edu/~jmiglior/MZ4.pdf#page=9) explicitly ask for the least possible codimension at \(e=6\), singling out \(r=9\) and \(r=8\). Their Theorem 3.1 first reaches \(e=6\), with the characteristic-free example \((1,10,14,20,14,10,1)\); the discussion reports a lower bound of \(6\) for the codimension. This theorem closes the indicated threshold in characteristic zero and all odd characteristics, not the entire two-parameter Question 3.8. The kernel-pencil mechanism is from [R401, §§3–4](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md). Its new use here is on a **unimodal** vector, with no numerical Hilbert drop, combined with a geometric rigidity argument and a ternary-quartic remainder. The broader [supported inverse systems](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/algebra/migliore-zanello-supported-inverse-system-matroid-rank-and-non-si-range.md) construction supplies other ranges and is not needed here.

## 1. The early multiplication obstruction and pencil cost

Write the vector \((1,r,h_2,h_3,h_2,r,1)\). Being SI here means that \((1,r-1,h_2-r,h_3-h_2)\) is an O-sequence. If some \(e:A_1\longrightarrow A_2\) is injective, then \(A/(e)\) has dimensions
\[
 1,\quad r-1,\quad h_2-r,\quad h_3-\operatorname{rank}(e:A_2\to A_3)\ \ge h_3-h_2
\]
through degree three. Apply Macaulay growth to this quotient: if the original vector is unimodal, both of its indicated positive-half gaps are nonnegative, the degree-two gap satisfies the growth bound from degree one, and the degree-three gap satisfies the bound from degree two. Thus it is SI. No injectivity of \(A_2\to A_3\) is needed.

For the lower bound we may extend scalars to an algebraic closure, preserving the Hilbert vector. Use the divided-power dual, so that a homogeneous inverse generator \(F\) of degree six gives \(A=R/\operatorname{Ann}(F)\) by contraction without factorials. In particular \(V=A_1\) injects into the quintic dual space by \(w\mapsto w\circ F\). Products into \(A_6\) give the perfect pairings. For a general \(P\in V\), put \(W=\ker(P:V\to A_2)\), \(s=\dim W\), \(Q=W\circ F\), and
\[
 d_j=\dim\{\text{span of all order-}(5-j)\text{ contractions of }Q\}.
\]
Suppose \(s>0\). The sequence \(d_0,\ldots,d_5\) is the Hilbert vector of the level algebra annihilating the whole quintic space \(Q\); in particular \(d_5=s\) and the entries are positive. Choose a general direction \(X\in V\) and put \(x_1=\dim X^4W\), \(x_0=\dim X^5W\) in \(A\). These are respectively the degree-one and degree-zero dimensions of the corresponding contractions of \(Q\). We will use the two bounds
\[
\begin{array}{ll}
 r\ge s+d_4+d_3+d_2+2(x_1+x_0),&\operatorname{char}K=0\text{ or }\ge5,\\
 r\ge s+d_4+d_3+2(x_1+x_0),&\operatorname{char}K=3.
\end{array}                                                            \tag{2}
\]
Here is a self-contained verification of the pencil argument, not assuming \(h_2<r\). Set
\(U_a=\ker(P^a:V\to A_{a+1})\), \(U_0=0\), \(R_a=P^{a-1}U_a\). The dimension of \(R_a\) is \(\dim U_a-\dim U_{a-1}\). At a general \(P\) all these kernel ranks are constant locally and any \(w\in U_a\) extends to a rational local section regular at \(P\), by elimination using a nonzero minor. Differentiating \(P^a w(P)=0\) in a direction \(Y\in V\) gives
\[
 P^a\partial_Y w(P)=-a\,Y P^{a-1}w(P),\qquad \partial_Y w(P)\in U_{a+1}.
\]
For \(a\) invertible in \(K\), this gives \(R_aV\subset R_{a+1}\). For \(a=1,2,3\) use the successive products to bound \(\dim U_4\ge s+d_4+d_3+d_2\). In characteristic three stop at \(a=2\), giving \(\dim U_4\ge\dim U_3\ge s+d_4+d_3\). The ranks \(d_j\) here are the dimensions of \(W V^{5-j}\) under the perfect pairing, exactly the indicated inverse-system derivative spaces.

The symmetric pairing \(B(u,v)=P^4uv\in A_6\simeq K\) on \(V\) has radical \(U_4\). Along the pencil \(P+zX\), consider rational sections \(w(z)\in \ker(P+zX:V\to A_2)\) regular at zero. For any two of them \(P^4 w(z)\widetilde w(y)=0\) as an identity: write
\((y-z)P=y(P+zX)-z(P+yX)\), expand the fourth power, and each summand kills one of the sections. The span \(L\) of all their Taylor coefficients is therefore totally isotropic. Its image modulo \(U_4\) has dimension \(\dim P^4L\), at most half the rank of the nondegenerate pairing there; this dimension statement needs no positivity.

For the coefficient \(w_b\) of \(z^b\) in any section,
\[
           P^b w_b=(-1)^b X^b w_0,\qquad P^{b+1}w_b=0.                  \tag{3}
\]
Indeed \(P^a w(z)=(-zX)^a w(z)\) for any \(a\), since \((P+zX)w(z)=0\). Compare the coefficient of \(z^b\) with \(a=b,b+1\). From \(b=4\), \(P^4L\) contains \(X^4W\) and this subspace is killed by \(P\). From \(b=5\), multiplication by \(P\) on \(P^4L\) has image containing \(X^5W\). Hence \(\dim P^4L\ge x_1+x_0\). Combining this with the bound on \(\dim U_4\) proves (2). The steps of this pencil paragraph, including (3), involve no division by binomial coefficients.

## 2. Small codimension forces a moving binary Perazzo part

In characteristic zero or at least five, \(x_1\ge1\) for \(Q\ne0\): fourth powers of linear forms span degree four by polarization using \(4!\), and some degree-four contraction of a nonzero quintic is nonzero. When \(x_0=1\), also \(x_1\ge1\), in any characteristic. For characteristic zero or at least five in this \(x_0=1\) case, (2) then gives \(r\ge s+7\). If \(r\le9\), one must have \(s=1,d_4=1\): \(s\ge2\) forces all of \(d_2,d_3,d_4\) to be at least two by Macaulay (once a positive entry is one it cannot grow), and \(s=1,d_4\ge2\) also forces \(d_2,d_3\ge2\), by symmetry of the apolar quotient of one quintic and Macaulay. In characteristic zero or at least seven \(x_0=1\) by polarization with \(5!\). In characteristic five, if \(x_0=0\), then \(d_4\ge2\): otherwise Macaulay gives \(s=1\) and the contraction space of that quintic has dimension one, so it is a pure divided fifth power and \(x_0=1\). This forces \(d_2,d_3\ge2\); the bound \(x_1\ge1\) already gives \(r\ge9\). Thus in characteristics zero or at least five the only possible kernel case needing examination at \(r\le8\) is \(s=d_4=1\).

In characteristic three, when \(x_0=1\), the second line of (2) again gives \(s=d_4=1\) if \(r\le8\) and \(s>0\). Indeed \(d_4\ge2\) forces \(d_3\ge2\): otherwise by Macaulay an entry one at degree three could not rise. Also \(d_4=1\) forces \(s=1\). If \(x_0=0\), every degree-five monomial containing \(x_i^3\) annihilates \(Q\): expand \(X^5=(\sum_i \xi_i^3 x_i^3)(\sum_i \xi_i x_i)^2\) for \(X=\sum_i \xi_i x_i\). A monomial with exponent at least three has a unique such cubed index, and its coefficient is one or two, nonzero. Therefore each \(x_i^3\) annihilates \(Q\) already as a differential operator to degree two, since all degree-two contractions of \(x_i^3 Q\) vanish. The ideal of all cubes of linear forms is generated by the coordinate cubes and is invariant under any invertible linear change, by the Frobenius identity. Thus the quintics have divided exponents at most two in every coordinate system; each nonzero one requires at least three essential variables, as two variables under this cap have maximum total degree four. In particular \(d_4\ge3\), and \(d_3\ge3\) follows by Macaulay.

If \(d_4=3\), choose any nonzero quintic in \(Q\). Its three essential coordinates can be taken as \(u,v,w\), since its derivative map has rank at most three and at least three; a basis of its derivative kernel eliminates all other variables. The divided quintics in these variables killed by their cubes are exactly the first contractions of \(u^{[2]}v^{[2]}w^{[2]}\). The latter spans the degree-six subspace killed by the cube ideal, an invariant line. Since \(\mathrm{GL}_3\) is transitive on nonzero linear contraction directions, the quintic is equivalent up to scalar to \(u^{[2]}v^{[2]}w\), with five independent degree-three divisors. Hence \(d_3\ge5\), giving \(r\ge s+3+5\ge9\) by (2). If \(d_4=4\) and \(s\ge2\), \(r\ge2+4+3=9\). If \(d_4=4,s=1\), the quintic apolar vector has value \(d_4=4\) in degree four and equal values \(d_2=d_3\) by symmetry; \(d_3=3\) could not grow to \(4\) in degree four by Macaulay. Thus \(d_3\ge4\) and again \(r\ge9\). If \(d_4\ge5\), \(r\ge1+5+3=9\). This rules out the \(x_0=0\) alternative at \(r\le8\) in characteristic three.

It remains to understand the case \(s=d_4=1\) in codimension \(r\le8\), as well as in codimension \(9\) in characteristic zero or at least seven. The condition \(d_4=1\) means a generator of \(Q\) depends on exactly one linear form, hence is a pure divided fifth power (choose coordinates annihilating it in the other directions). As \(P\) varies generally, write the generator projectively as \([L_P^{[5]}]\). The underlying \([L_P]\) varies: it vanishes on \(P\) because \(PW=0\), and no fixed nonzero covector vanishes on general \(P\). The kernel line is algebraic on the open set of constant rank, and the divided fifth-power map is the Veronese embedding, so the closure \(Z\) of this family of \([L_P]\) is irreducible of positive dimension.

The linear span of the Veronese image of \(Z\) is contained in the \(r\)-dimensional first derivative space of \(F\). If \(Z\) were not contained in a projective line, take three linear coordinates linearly independent on its linear span. They define a rational projection with irreducible nondegenerate image closure in \(\mathbf P^2\). This closure is the plane or a curve of degree at least two. The degree-five evaluation span on it is at least \(\binom72-\binom52=11\), since in the curve case its ideal is principal of degree at least two. Pulling back degree-five plane forms preserves this rank on \(Z\). This contradicts \(r\le9\). Thus \(Z\) is a projective line \(\mathbf P(U)\) for a fixed two-dimensional covector space \(U\).

Let \(W_0\subseteq V\) be the preimage of the full six-dimensional space of binary quintics in \(U\) under \(w\mapsto w\circ F\). It exists because the dense family of pure fifth powers spans that binary space. It annihilates \(U\): for independent \(L,M\in U\), choose \(w_L,w_M\) corresponding to \(L^{[5]},M^{[5]}\). Commutativity of the contractions gives
\[
                 M(w_L)M^{[4]}=L(w_M)L^{[4]}.
\]
The two powers are independent, so each scalar is zero. For fixed \(L\), the nonparallel \(M\)'s span \(U\); and the \(w_L\)'s span \(W_0\). Therefore \(W_0\subseteq U^\perp\). This proves \(r\ge6+2=8\). In adapted dual coordinates \(u,v\) for \(U\) and \(X_0,\ldots,X_5\) paired with a basis of \(W_0\), we have the exact form
\[
              F=\sum_{i=0}^5 X_i^{[1]} u^{[i]}v^{[5-i]} +G(u,v,z),       \tag{4}
\]
with \(z\) absent at \(r=8\) and a single \(z\) at \(r=9\). To see this, subtract the displayed terms with \(X_i\)'s; all the six independent \(X_i\)-contractions now vanish, so the remainder involves none of those dual variables.

## 3. Middle ranks of (4), and the all-field witness

For degrees \(j,6-j\) with \(1\le j\le5\), take all binary-only operators in each degree and suitable operators with one coefficient differentiation \(X_i\) and otherwise binary factors. The latter can be chosen to pair nonsingularly with *all* binary-only operators in the opposite degree: their images under contraction are precisely the available pure binary monomials, since the coefficient quintics constitute the full binary space. Any remaining linear combination of one-\(X_i\), otherwise-binary operators that pairs to zero with the pure binary ones is in the kernel of the full catalecticant: it also pairs to zero with all operators containing \(z\) or any coefficient differentiation. Operators involving two coefficient differentiations, or one such differentiation and \(z\), kill \(F\).

At \(r=8\) these paired blocks have total rank \((j+1)+(7-j)=8\) and exhaust the operator spaces up to their kernels. The term \(G(u,v)\) changes only the binary-by-binary block, not this rank. Hence the vector is \((1,8,8,8,8,8,1)\), which is SI. Together with §§1–2 this proves nonexistence of a unimodal non-SI vector for \(r\le8\) in every odd characteristic and zero.

At \(r=9\), the remaining operators are those with only \(u,v,z\) and at least one \(z\) contraction. They pair to zero with the one-\(X_i\) blocks. For clarity, take row groups (one coefficient, binary-only, containing \(z\)) and column groups (binary-only, one coefficient, containing \(z\)). After discarding the kernels described above, the block matrix has the form
\[
 \begin{pmatrix} B&0&0\\ D&C&E\\ F'&0&H'\end{pmatrix}
 \quad\text{with }B,C\text{ invertible}.
\]
Eliminating \(F'\) with the first block row and \(E\) with the second block column leaves \(H'\) unchanged. The contribution beyond rank eight is thus the rank of \(H'\), which by pulling out one \(z\) contraction from each side is the catalecticant of \(G_{zz}:=\partial_z^2\circ G\) at degree \(j-1\). Here \(\partial_z\) denotes the divided-power contraction operator. Conciseness forces \(G_{zz}\ne0\): otherwise \(G\) is at most linear in \(z\), with \(\partial_zG\) a binary quintic already in the span of the other first derivatives. Thus if \((1,c,d,c,1)\) is the apolar vector of \(G_{zz}\), the sextic vector is
\[
                      (1,9,8+c,8+d,8+c,9,1).                          \tag{5}
\]
This rank computation for (4) works over all fields.

In characteristic zero or at least seven, any non-SI case in \(r=9\) is covered by (5), since injective early multiplication already gives SI and otherwise §2 applies. Here \(1\le c\le3\), \(d\le\binom{c+1}{2}\), and the final two differences are \(c-1\) and \(d-c\). For \(c=1,2\), Macaulay from \(c-1\) in degree two allows all possibilities. For \(c=3\), the bound grows \(2\) to \(2\), so the only non-SI choice is \(d=6\), giving (1).

Over **any** field take \(G_{zz}\) to be
\[
 u^{[4]}+v^{[4]}+z^{[4]}+(u+v)^{[4]}+(u+z)^{[4]}+(v+z)^{[4]}.
\]
Here \(L^{[4]}\) denotes its Veronese divided-power evaluation vector, not a fourth power in the ordinary polynomial ring. The middle catalecticant is \(T T^T\), where the six columns of \(T\) are the degree-two divided-power evaluation vectors of the displayed linear forms. Their mixed coordinates and then their pure squares show they form a basis, with determinant \(\pm1\), even in characteristic two. Thus its rank is six in every field and the apolar quartic has vector \((1,3,6,3,1)\). Integrate twice with respect to the \(z\)-contraction by shifting each divided exponent of \(z\) up by two to obtain an explicit \(G\). Equation (4) then gives (1) by (5), and its half first difference \((1,8,2,3)\) fails Macaulay growth from \(2\) in degree two. Appending independent one-variable sextic divided powers increases each internal entry by one per variable, preserving the decisive difference and unimodality. Thus (1) supplies all larger codimensions as well.
