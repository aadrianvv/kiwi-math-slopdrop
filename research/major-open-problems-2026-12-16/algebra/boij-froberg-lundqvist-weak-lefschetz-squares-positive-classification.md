# Weak Lefschetz for all ternary squares and all cubic squares

Research proof, 19 December 2026.

Over any field \(K\) of characteristic zero, multiplication by \(L=\sum_i x_i\) has maximal rank in every consecutive degree of
\[
  A_{n,d}=K[x_1,\ldots,x_n]/(x_1^d,\ldots,x_n^d)^2
\]
if \(n=3\) or \(d=3\). Thus every ternary square has the weak Lefschetz property (WLP), and every square of a cubic monomial complete intersection has WLP, in arbitrary codimension.

The ternary assertion is the \(k=2\) part of [Boij–Fröberg–Lundqvist, Conj. 3(2), §3.1 (2018)](https://arxiv.org/pdf/1612.00411#page=8); Remark 20 verified the unresolved part computationally for \(d,k\le30\). Their Table 1 lists the cubic-square WLP through \(n=10\) and separately speculates about the higher-dimensional candidates; Theorem 21 includes the \(n=4\) cubic square. Both statements here address the WLP side of [Fröberg–Lundqvist–Oneto–Shapiro, Problem H, §2.3 (2018)](https://amj.math.stonybrook.edu/pdf-Springer-final/018-0088.pdf#page=12). Searches for the exact conjectured ternary square and the cubic-square family did not find a general prior proof. The broader WLP conjecture for powers other than squares is not claimed.

## 1. Mixed-degree maps and local irreducible components

All actual matrices have integral entries, so it suffices to work over \(\mathbb C\). Put \(m=d-1,\ D=nm\), and \(B=\mathbb C[x_1,\ldots,x_n]/(x_1^d,\ldots,x_n^d)\). As a graded vector space, \(A=B\oplus B(-d)^n\), where the \(q\)-th shifted copy is \(x_q^d B\). The latter is a submodule for \(L\) and the matrix of \(L\) is
\[
 (v,(w_q)_q)\longmapsto(Ev,(Ew_q+Q_qv)_q),
 \tag{1}
\]
where \(E=\sum x_i\) on \(B\) and \(Q_q\) takes the coefficient of \(x_q^m\) in the \(q\)-th factor, replacing that factor with \(1\).

Write \(V_h=\operatorname{Sym}^h\mathbb C^2\), with weights \(h,h-2,\ldots,-h\). Put the usual \(\mathfrak{sl}_2\) structure on each degree \(0,\ldots,m\) string by taking \(E x^a=x^{a+1}\) and \(F x^a=a(m-a+1)x^{a-1}\), with outside entries zero. The tensor \(B=V_m^{\otimes n}\) has weight \(2i-D\) in degree \(i\). Take the tensor-product invariant Hermitian product for the compact form with \(E^*=F\). On each string \(E:B_i\to B_{i+1}\) is injective when \(2i+1\le D\), and surjective when \(2i+1\ge D\). For the shifted copies the same assertions use \(D+2d\) instead. When the two diagonal blocks are both injective or both surjective, (1) has the same property.

In the remaining region, \(\ell=2i-D\) satisfies \(0\le\ell\le2m\); the Boolean diagonal is surjective, the shifted one injective. The full rank is the sum of the diagonal ranks and the rank of the induced transfer
\[
      T:\ \ker(E:B_i\to B_{i+1})\longrightarrow
           \bigoplus_q \operatorname{coker}(E:B_{i-d}\to B_{i+1-d}).
 \tag{2}
\]
This follows by splitting the source into the kernel of the top block and a complement, then reducing the lower image modulo the lower diagonal range. In particular (1) has maximal rank if and only if (2) does. In (2) the source is the highest-weight space of the copies of \(V_\ell\); the \(q\)-th target is represented orthogonally by the lowest-weight space of the copies of \(V_{\ell'}\), where \(\ell'=2m-\ell\).

For a fixed \(q\), split the other \(n-1\) factors orthogonally into irreducibles \(V_h\), including multiplicities. On \(V_m\otimes V_h\) the \(q\)-th component of (2) is nonzero exactly when both \(V_\ell\) and \(V_{\ell'}\) occur. Indeed Clebsch–Gordan gives one copy of each admissible weight. If \(V_\ell\) occurs with \(\ell=m+h-2a\), \(0\le a\le\min(m,h)\), the highest vector has nonzero coefficient at local top weight and rest weight \(\ell-m\). To see this, its expansion in \(F^j u\otimes F^{a-j}v\), \(0\le j\le a\), for highest vectors \(u,v\) of the factors, has coefficients given successively by the \(E\)-annihilation recurrence; each step has two nonzero raising multipliers, so every coefficient is nonzero. Likewise the lowest vector of \(V_{\ell'}\) has a nonzero coefficient at the local bottom weight and the same rest weight \(\ell-m\), by interchanging top and bottom. \(Q_q\) transfers the former weight coordinate to the latter, and its orthogonal projection to the target is therefore nonzero. There is no mixing between the different rest-factor irreducibles.

In particular, for \(0\le\ell\le m\), every rest highest weight supporting the source also supports the target: the source needs \(m-\ell\le h\le m+\ell\), while the target needs \(m-\ell\le h\le3m-\ell\), with the same parity. Thus even a single component of (2) is injective in this region. For \(m\le\ell\le2m\), let \(M_\ell=\operatorname{Hom}_{SL_2}(V_\ell,B)\), identified with invariants in binary spinors \(u_0,\ldots,u_n\) of respective degrees \((\ell,m,\ldots,m)\); \(u_0\) denotes the external slot. With \([ab]=\det(u_a,u_b)\), the \(q\)-th component of the adjoint of (2) has image
\[
       M_\ell\cap [0q]^{\ell-m}\,\mathbb C[u_0,\ldots,u_n].
 \tag{3}
\]
Indeed the source-compatible rest weights satisfy \(\ell-m\le h\le\ell+m\), and the target cuts this down to \(h\le3m-\ell\). Pairing the external and \(q\)-th slots as \(V_\ell\otimes V_m\), the subspace divisible by \([0q]^b\) has irreducibles exactly \(V_h\) with \(h\le\ell+m-2b\): multiplication by that invariant bracket power embeds \(V_{\ell-b}\otimes V_{m-b}\), and both Clebsch–Gordan decompositions are multiplicity free. For \(b=\ell-m\) this is precisely the cutoff. The identification with invariant polynomials uses the usual self-dualities of the two-dimensional \(SL_2\) representation and its symmetric powers.

## 2. Three variables, every \(d\)

By the early-region result it remains to consider \(\ell\ge m\), with \(\ell\equiv3m\pmod2\). Put \(a=(\ell-m)/2,\ c=m-a\). Invariant polynomials in the four spinors are spanned by bracket monomials, by the [first fundamental theorem for \(SL_2\), Dolgachev, Theorem 2.1](https://www.math.ens.psl.eu/~benoist/refs/Dolgachev.pdf#page=30). For a bracket monomial, the three internal exponents \(b_1,b_2,b_3\) on \([23],[31],[12]\) sum to \(c=(3m-\ell)/2\); the exponent on \([0i]\) must then be \(m-c+b_i=a+b_i\). All such internal exponents occur. Thus \(M_\ell\) is the common factor \(\prod_i[0i]^a\) times the space of degree-\(c\) polynomials in
\[
 X_1=[01][23],\qquad X_2=[02][31],\qquad X_3=[03][12].
\]
The only relation is \(X_1+X_2+X_3=0\): this is Plücker, and \(X_1,X_2\) are independent since, fixing \(u_0,u_1,u_2\) with \(u_1,u_2\) independent and \([01][02]\ne0\), they are independent linear functions of \(u_3\).

In these coordinates the \(i\)-th adjoint image (3) is the common factor times \(X_i^a\mathbb C[X_1,X_2]_{c-a}\). Inclusion follows from the factor \([0i]^{2a}\); dimensions agree because the other two slots decompose multiplicity free with rest weights \(h=2m,2m-2,\ldots,0\), and the admissible weights \(\ell-m\le h\le3m-\ell\) are \(2m-2b_i\) for \(a\le b_i\le c\). This also gives \(c-a+1\) for each target in (2), and \(\dim M_\ell=c+1\).

Finally the degree-\(c\) span of \(X_1^a,X_2^a,(-X_1-X_2)^a\) as ideal generators has rank \(\min(c+1,3(c-a+1))\). For \(a=0\) this is immediate. For \(c\ge2a-1\) the first two already span, since two exponents both below \(a\) cannot add to \(c\). Otherwise the first two span disjoint subspaces, and the third contributes maximal rank in the quotient by the first two, by the classical binary monomial complete intersection strong Lefschetz theorem [Harima–Migliore–Nagel–Watanabe, Proposition 4.4](https://arxiv.org/pdf/math/0208201#page=22) and diagonal scaling. Its source is the full degree-\((c-a)\) space because \(c-a<a\). Thus (2) has maximal rank in every mixed degree.

## 3. Cubic squares, every \(n\)

Here \(m=2\) and the only remaining mixed weight is \(\ell=4\), \(\ell'=0\). The local representation \(V=V_2\) is the standard three-dimensional representation of \(SO_3(\mathbb C)\) under the double cover \(SL_2\to SO_3\). In \(\operatorname{End}(V)\) the trace-free symmetric endomorphisms are the irreducible \(V_4\); \(Q_q^*\) in its local factor is a nonzero highest vector \(A_0\) of this module (it is the bottom-to-top entry of weight \(4\)). Its application to the \(q\)-th factor of any invariant tensor \(b\in (V^{\otimes n})^{SO_3}\) is already a highest vector of weight \(4\). Consequently the \(q\)-th adjoint image in (2) is precisely the collection of these vectors.

We show that every equivariant map from the trace-free symmetric endomorphisms to \(V^{\otimes n}\) is a linear combination of the maps \(A\mapsto A_q b\) just described, before evaluation at \(A_0\). Identify \(V\) with its dual through its invariant symmetric form, and write such maps as invariants multilinear in \(n\) inputs and two external slots contracted against \(A\). The [first fundamental theorem for \(SO_3\), Weyl, as in Kraft–Procesi §10](https://dmi.unibas.ch/fileadmin/user_upload/dmi/Personen/Kraft_Hanspeter/Classical_Invariant_Theory.pdf#page=117) writes them as linear combinations of products of pairings and volume determinants. Two determinants may be replaced by the determinant of their pairings, so there is at most one determinant in each product. Taking the multilinear part, each slot occurs once.
 
* If the external slots pair with one another, contraction gives \(\operatorname{tr}A=0\). If both occur in the determinant, contraction vanishes by symmetry of \(A\).
* If both are paired with internal inputs \(x_i,x_j\), their contraction is \(\langle Ax_i,x_j\rangle\). It is obtained from the scalar invariant with factor \(\langle x_i,x_j\rangle\) by applying \(A\) in the \(i\)-th slot.
* Otherwise exactly one external slot is in the determinant and the other paired with internal input \(x_i\). Contraction gives the determinant of \(Ax_i\) and the two other determinant inputs, up to sign. It comes from the scalar invariant with \(x_i\) instead of \(Ax_i\) by acting only in the \(i\)-th slot.

The operation on tensors and the action on their inputs agree here because \(A\) is symmetric for the invariant bilinear form. Evaluating these maps at \(A_0\) spans the whole highest-weight source of (2), since each equivariant copy of \(V_4\) is determined by the image of its highest vector. The adjoint of (2) is thus surjective and (2) injective. This completes the proof for all \(n\).
