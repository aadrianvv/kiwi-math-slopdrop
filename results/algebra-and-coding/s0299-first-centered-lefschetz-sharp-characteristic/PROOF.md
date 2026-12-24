# The first centered Lefschetz map in ternary Gorenstein algebras: sharp characteristic

**Theorem.** Let \(A\) be a standard-graded Artinian Gorenstein algebra of embedding dimension three and socle degree \(e\). If the field \(k\) has characteristic zero or prime characteristic \(p\ge e\), then for a geometrically general \(\ell\in A_1\) the map
\[
                       \ell^{e-2}:A_1\longrightarrow A_{e-1}
\tag{1}
\]
is an isomorphism. The nonempty open set of such forms has a \(k\)-point whenever \(k\) is infinite. For every prime \(p\) there is a counterexample at \(e=p+1\), so the bound \(p\ge e\) is optimal as a uniform characteristic guarantee for this single map.

This proves [Abdallah–Altafi–Iarrobino–Seceleanu–Yaméogo, Conjecture 3.10](https://arxiv.org/pdf/2203.01258#page=14), which asks for (1) at \(p>e\) without restriction on the Hilbert function. It also includes the boundary \(p=e\). The characteristic-zero case is classical Gordan–Noether. The mixed-vanishing calculation below is the characteristic-safe form of the ker–coker argument of [Bricalli–Favale–Pirola (2023), Proposition 3.4 and Corollary 3.5](https://doi.org/10.1007/s00029-023-00882-7) (preprint Proposition 2.4 and Corollary 2.5). Their [published Lemma 3.10(a), preprint Lemma 2.10(a)](https://arxiv.org/pdf/2201.07550#page=9) also gives the unique null point on each line in characteristic zero. The additional step uses intersection of lines in the projective plane and does not assume separability or reflexivity of the polar image. We claim neither the other centered maps nor full SLP for arbitrary ternary algebras.

## Proof

It is enough to find a nonzero determinant polynomial over an algebraic closure: it then remains nonzero over \(k\), and over an infinite field its nonvanishing locus contains a \(k\)-point. Work over the algebraic closure. Socle degree \(0\) or \(1\) is incompatible with embedding dimension three by Gorenstein symmetry; if \(e=2\), (1) is the identity. Assume \(e\ge3\), and write \(V=A_1\). Since \(A\) is standard graded and \((e-1)!\ne0\) in the field, the powers \(x^r\) for \(x\in V\) span \(A_r\) whenever \(0\le r\le e-1\). Indeed any linear functional vanishing on all such powers also vanishes on all degree-\(r\) monomials, by the coefficients in the multinomial identity.

Suppose (1) is generically singular. On a nonempty open subset of the affine \(V\), the map \(x^{e-2}:V\to A_{e-1}\) has constant rank and a nonzero regular kernel section \(y=y(x)\). One can obtain such a section by solving using a fixed nonzero maximal-rank minor and taking a free coordinate to be one; the rank-zero case permits any fixed nonzero section. Shrink the open so that \(x^{e-1}\ne0\), which is possible by the span property. We show that
\[
                             x^a y^b=0
                       \quad(a+b=e-1,\ b\ge1).                 \tag{2}
\]
The case \(a=e-2,b=1\) is the choice of section. If (2) holds for \(a>0\), differentiate its identity on the open along an arbitrary \(v\in V\) and multiply by \(y\). This gives
\[
                     a\,x^{a-1}v y^{b+1}+b\,x^a y^b\,d y_x(v)=0.
\]
The second term is zero by (2). The scalar \(a\le e-2\) is invertible, so \(x^{a-1}y^{b+1}\) annihilates all \(v\in A_1\). It lies in \(A_{e-1}\), which pairs perfectly with \(A_1\) into the socle, and is therefore zero. Induction proves (2), including \(y^{e-1}=0\).

Consider the rational polar map
\[
                   \Phi:\mathbb P(V)\dashrightarrow\mathbb P(A_{e-1}),
                          \qquad [w]\longmapsto[w^{e-1}].
\]
It is nonconstant because the \((e-1)\)-st powers span the three-dimensional \(A_{e-1}\). At any \(x\) in the open, \(x,y(x)\) are independent since \(x^{e-1}\ne0\) and \(x^{e-2}y(x)=0\). In the projective plane \(\mathbb P(V)\), their line \(L_x\) has
\[
                             (\alpha x+\beta y)^{e-1}
                                       =\alpha^{e-1}x^{e-1}
\tag{3}
\]
for all \(\alpha,\beta\), by (2). Thus its only polar basepoint is \([y(x)]\), and \(\Phi\) is constant on the *entire* remainder \(L_x\setminus\{[y(x)]\}\).

Fix \(x'\) in the open. For \(x\) in the dense open subset where \(\Phi([x])\ne\Phi([x'])\), the lines \(L_x,L_{x'}\) are distinct by (3). They meet in the projective plane. The intersection must be a polar basepoint, since otherwise the two distinct polar values would be equal. It is the only basepoint on each line, giving \([y(x)]=[y(x')]\). Hence the fixed nonzero \(y_0=y(x')\) satisfies \(x^{e-2}y_0=0\) for a dense set of \(x\), and then for all \(x\) by polynomiality. Polarization gives \(A_{e-2}y_0=0\). As \(A\) is standard graded, \(A_{e-1}=A_1A_{e-2}\), so \(A_{e-1}y_0=0\), contradicting the same perfect socle pairing. This proves the theorem, without any condition on \(x^e\); in particular it applies when \(p=e\).

## Sharpness and scope

In characteristic \(p\), the complete intersection \(k[x,y,z]/(x^2,y^2,z^p)\) has embedding dimension three and socle degree \(e=p+1\). Every linear \(L\) satisfies \(L^p=0\) by Frobenius, so if \(L\ne0\) it itself belongs to the kernel of multiplication by \(L^{e-2}=L^{p-1}\) from degree one. This includes \(p=2\). It rules out a universal assertion at \(p=e-1\), without classifying the smaller-characteristic pairs. The original paper's Example 3.12(a) already shows failure at \(p=3,e=5\).

For \(p>e\), combining (1) with the other centered maps already established in the cited paper's “almost strong Lefschetz” cases gives full SLP in those cases: the remaining degree-zero map is generically nonzero by polarization at order \(e\). This consequence does not extend to arbitrary Hilbert functions or to \(p=e\) on the basis of the first centered map alone.