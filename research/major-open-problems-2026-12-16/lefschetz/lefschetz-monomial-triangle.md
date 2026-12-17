# Strong Lefschetz for the three-edge ternary monomial triangle

**Research manuscript, 17 December 2026.** Independently reviewed. Let \(K\) have characteristic zero, \(S=K[X,Y,Z]\) act by contraction on divided powers in \(x,y,z\), and \(d\ge2\). For any six positive exponents with equal edge totals \(a+b=c+e=f+g=d\) and any \(\lambda_1,\lambda_2,\lambda_3\ne0\), the apolar algebra of
\[
 F=\lambda_1 x^{[a]}y^{[b]}+\lambda_2 y^{[c]}z^{[e]}
                    +\lambda_3 z^{[f]}x^{[g]}
\]
has the strong Lefschetz property. This is a theorem for one monomial on each binary edge, **not** arbitrary binary edge polynomials or all algebras with \(XYZ\) in the annihilator.

## 1. Central pairings and exact apolar rank

Work temporarily over the rational function field in the three edge weights and use the single form \(\ell=X+Y+Z\). For \(1\le i<d/2\), test the symmetric pairing \(H_i(u,v)=(uv\ell^{d-2i})F\) on \(S_i\); its rank should equal \(\dim(A_F)_i=\operatorname{rank}(u\mapsto uF)\). This is the central isomorphism criterion for Gorenstein SLP. Degree \(i=0\) gives the nonzero generic scalar \(\ell^dF\); an even middle degree has multiplication by the identity.

Discard monomials using all three variables, which kill \(F\). The rest are the three axis vectors \(X^i,Y^i,Z^i\) and edge-interior monomials, those using both variables of a single edge. For an edge \(uv\) with exponents \(A,B\), an interior monomial \(U^jV^{i-j}\) is one of:
- a private monomial \(P_e\), when \(1\le j<A\) and \(1\le i-j<B\), producing a distinct **mixed** derivative output on that edge;
- an exceptional monomial \(N_e\), when exactly one exponent is reached and the derivative is nonzero. It produces a pure output at the other endpoint. This occurs precisely when an endpoint is strictly short (exponent \(<i\)); the other endpoint then has exponent \(>i\). There is at most one such exceptional monomial per edge since \(2i<d\);
- a killed monomial, otherwise.

Let \(R\) be the set of **long endpoints receiving an exceptional pure output**, and let \(U\) be the complement in the three axes. Multiple exceptional monomials can have the same output coordinate. On \(U\), a strong axis \(u\) has exponent \(>i\) on some incident edge. A weak axis has no such edge but has exponent \(i\) on at least one; an inactive axis has neither property. Let \(T,W\) be the sets of strong and weak free axes. Thus a weak axis has no valid mixed derivative; its nonzero derivative outputs are pure at neighboring long endpoints along edges where it has exponent exactly \(i\). Long neighbors not in \(R\) belong to \(T\).

The mixed private derivatives of \(P=\bigsqcup P_e\) are independent. Each axis in \(R\) or \(T\) has a mixed derivative output not hit by any other axis or any private monomial (take an incident edge on which its exponent is \(>i\)); thus these axes add independent directions modulo \(P\) and modulo pure outputs. The exceptional images span the \(|R|\) pure axes in \(R\). Once they are removed from the pure coordinates, the weak axes give precisely a matrix \(B\) from \(W\) to pure coordinates \(T\), with entry \(\lambda_e\) on a weak-short-to-long edge and zero elsewhere. Inactive axes vanish. Consequently, generically,
\[
 \dim(A_F)_i=|P|+2|R|+|T|+\operatorname{rank} B.                 \tag{1}
\]
Here one \(|R|\) comes from **pure source axis operators** with independent mixed outputs, the other from **exceptional interior operators** with pure outputs. This distinction also covers the case of two exceptional monomials hitting the same axis.

## 2. Schur reductions, including all length endpoints

Different-edge interiors never pair. In each private block, factor out \(UV\) from both operators. At \(\ell\) restricted to the edge, the remaining matrix is the entire central pairing of the binary monomial inverse system \(u^{[A-2]}v^{[B-2]}\) in degree \(i-2\), on precisely its surviving monomial basis. If an exponent shift is negative or there is no basis vector, the private block is empty, with determinant 1. Such blocks are invertible by monomial complete-intersection SLP, with \(U+V\) Lefschetz, and remain so after multiplication by their nonzero weights. The convention also treats \(i=1\), when all private blocks are empty. Eliminate these blocks. Each exceptional row now couples only to the single axis of its pure output, with entry exactly \(\lambda_e\) at \(\ell=(1,1,1)\), and pairs with no private/other exceptional vector. This follows directly by contracting the pure output of degree \(d-i\). Thus the exceptional-axes block has rank contribution \(2|R|\), and the residual form is the Schur form restricted to free axes (not a Schur subtraction from such axes).

For clarity, in basis order exceptional/removed/free, first discard exceptional row combinations with no axis coupling, leaving a block
\[
 \begin{pmatrix}0&J&0\\J^{\mathsf T}&A_0&E\\0&E^{\mathsf T}&D_0\end{pmatrix},
\]
where \(J\) is invertible of size \(|R|\). The lower-right \(A_0\)-slot of the inverse of the first \(2|R|\) block is zero; eliminating it leaves \(D_0\) unchanged. Rank after the two reductions is \(|P|+2|R|+\operatorname{rank}D_0\).

Every strictly-short edge contributes zero on free axes: its short endpoint operator kills that edge, and its long endpoint is in \(R\). For any other edge (\(A,B\ge i\)), the edge private block \(K_e\) has all \(i-1\) interior monomials; temporarily use unit edge weight. Let \(S_e\) denote the resulting \(2\times2\) Schur matrix on its endpoints (retain only free endpoint entries in \(D_0\)). The full binary pairing \(H_i^e\) is invertible by binary monomial CI Lefschetz, hence
\[
 \det S_e=\det H_i^e/\det K_e\ne0.
\]
Its \(u\)-diagonal is
\[
 (S_e)_{uu}=\det H_i^e\big|_{\langle P_e,U^i\rangle}/\det K_e .
\]
The numerator is the degree-\((i-1)\) pairing after factoring \(U\) on both sides, i.e. the binary monomial \(u^{[A-2]}v^{[B]}\). Therefore this diagonal is nonzero if \(A>i\), and zero if \(A=i\): in that case the degree-\((i-1)\) pairing has smaller rank on the full \(i\)-dimensional domain. At \(i=1,A=1\) the twice-contracted inverse system is simply zero. These determinant identities check all endpoints. In a boundary-short-to-long edge \(A=i,\ B>i\), the off-diagonal of \(S_e\) is nonzero because the weak-end diagonal is zero and \(\det S_e\ne0\). Multiplying the entire original edge form by \(\lambda_e\) multiplies its Schur matrix by \(\lambda_e\), so the residual form is the sum of these polynomial weight multiples on the free axes. This means we may specialize some weights to zero **only to prove a residual polynomial nonzero**, not to assume the original private blocks remain invertible at that specialization.

## 3. Residual rank for at most three axes

After omitting inactive axes, the residual matrix on \(T\sqcup W\) is
\[
 D_0=\begin{pmatrix}D&C\\C^{\mathsf T}&0\end{pmatrix}.
\]
Its weak–weak block is zero because an edge with exponents \(\ge i\) must have at least one strictly-long endpoint. Each strong axis has a nonzero diagonal polynomial in \(D\) from an incident long edge (even if its opposite endpoint has been removed). The weighted incidence \(C\) has the same support as \(B\), now with nonzero constants multiplying each distinct edge variable. Both matrices have the same generic rank \(r\): a minor has distinct edge-variable monomials for distinct transversal matchings, and conversely any nonzero term uses a matching.

We need rank \(|T|+r\). In general the rank is \(2r+\operatorname{rank}(D|_{\ker C^{\mathsf T}})\), by the same zero inverse-slot calculation. The following exhaust at most three axes:

- If \(r=0\), use \(D\). For one strong vertex its diagonal suffices. With two strong vertices, if their edge contributes a block then that block alone is invertible; if not, the matrix is diagonal with each diagonal nonzero. With three strong vertices there is an active edge between a pair, and its \(2\times2\) block is invertible. Choose an incident edge at the third vertex with nonzero diagonal there. In a two-edge specialization the coefficient linear in the second edge weight of the full determinant is the nonzero product of that diagonal and the first block determinant. (Three strong vertices means all three axes are free.)
- If \(r>0\) and \(|T|=1\), then \(\ker C^{\mathsf T}=0\), so the rank is correct.
- The only other case is two strong vertices and one weak, \(r=1\). Write \(C=(c_1,c_2)^\top\), so the relevant scalar is \(c_2^2D_{11}-2c_1c_2D_{12}+c_1^2D_{22}\). If only \(c_1\) is nonzero (or only \(c_2\)), the other strong diagonal suffices. If both are nonzero, set the strong–strong edge weight to zero. The \(c_j\)'s are nonzero multiples of the two different weak-edge weights \(w_j\), and \(D_{jj}\) are nonzero multiples of \(w_j\). The scalar then is a sum of two distinct monomials \(w_1w_2^2,w_1^2w_2\) with nonzero coefficients, hence not identically zero.

Thus the pairing rank equals (1) in every tested degree at \(\ell=X+Y+Z\) for generic weights.

## 4. Arbitrary weights, descent, prior and strict scope

Extend scalars to an algebraic closure. The exponent matrix with rows \((a,b,0),(0,c,e),(g,0,f)\) has determinant \(acf+beg>0\). Hence diagonal coordinate changes act transitively on all triples of nonzero edge weights: the monomial map of the three-dimensional multiplicative torus is surjective (Smith normal form and existence of all roots in the algebraic closure). Thus each original weight triple is equivalent to one in the nonempty open set where a common \(\ell\) works at every degree (finitely many open conditions). For weights over any characteristic-zero \(K\), the required maximal minors, or determinants in bases of the apolar quotient, are consequently nonzero polynomials over \(K\) in the coordinates of \(\ell\). As \(K\) is infinite their product has a nonzero value over \(K\). This descends SLP without a real-positivity condition.

For strict scope take \(F=x^{[t]}y^{[t]}+y^{[t]}z^{[t]}+z^{[t]}x^{[t]}\), \(t\ge4\), \(d=2t\). In each \(1\le i<t\) all \(3i\) non-\(XYZ\) degree-\(i\) monomials have independent images by (1) (no exceptional, all axes strong). At \(i=t\), interiors still have distinct mixed outputs, while the three pure axes map to the sums of the other two pure axes, with determinant 2. Thus \(h_t=3t\) is unbounded. Also \(I_2=0,\ I_3=K XYZ\), and \(I_j=(XYZ)_j\) through \(j=t\), so there is neither a quadratic nor a linear-form power of degree at most four in \(I\), nor two independent cubic annihilators.

This fixture is not even linearly equivalent to a binomial dual form. In coordinates in which a homogeneous binomial has exponent difference \(\delta\ne0\), the identity-component diagonal torus preserving its projective class acts on its unique cubic annihilator. Its three independent linear factors must each be eigenlines since a connected torus cannot permute a finite set nontrivially. The three coordinate characters on that torus are different unless \(\delta\) is rationally proportional to a coordinate difference. With distinct characters the factors are coordinate variables; the binomial is then a sum of at most two monomials each using at most two variables, since the product of the variables annihilates it. Some coordinate pair is absent from both supports and gives a quadratic annihilator. In the exceptional equal-character case \(\delta\) changes only two exponents, so the binomial factors as a binary form times a power of the third variable. Its apolar ideal is the sum of the binary apolar ideal and the third-variable pure power ideal. With no quadratic and with unique cubic, its cubic generator is either binary or a pure cube, not a product of three independent linear factors. Both cases contradict the fixture invariants.

Prior: Altafi–Dinu–Faridi–Masuti–Miró-Roig–Seceleanu–Villamizar, arXiv:2502.18149, Theorem 5.3, handle **all binomial** ternary inverse systems, not this genuinely trinomial witness. Abdallah–Altafi–Iarrobino–Seceleanu–Yaméogo, J. Algebra 625 (2023), 28–45, https://doi.org/10.1016/j.jalgebra.2023.03.005, handle Sperner number at most six. Monomial-CI Lefschetz (Stanley–Watanabe) is an input for the private and endpoint-shifted binary pairings; monomial ideal/connected-sum results do not apply directly to the full nonmonomial apolar ideal here. The earlier reduced (3,3) and quadratic/small pure-power results do not cover the displayed witness. Targeted primary searches for trinomial Macaulay dual generators and the three coordinate-edge family found no exact prior theorem; flag priority as provisional. General ternary SLP retains the nonmonomial private-block/residual problem, and even split-cubic annihilation alone does not satisfy the weighted constant-block hypotheses used here.
