# Strong Lefschetz for every ternary graded Gorenstein algebra with a quadratic relation

**Theorem.** Let \(A=k[x,y,z]/I\) be a standard-graded Artinian Gorenstein algebra of embedding dimension three and socle degree \(e\), where \(k\) has characteristic zero. If \(I_2\ne0\), then \(A\) has the strong Lefschetz property. Thus, for arbitrary generator degrees \(a,b\), every ternary complete intersection of degrees \((2,a,b)\) is strong Lefschetz. The theorem concerns every algebra in the indicated stratum, not only its general members.

Over an infinite field of positive characteristic, the same proof gives the full strong Lefschetz property if \(p>e\) and a quadric in \(I_2\) has rank at most two, or if \(p>2e+1\) for any nonzero quadric in \(I_2\). Ranks may be checked over an algebraic closure. The [companion Veronese theorem](veronese-binary-artinian-strong-lefschetz-sharp-characteristic.md) sharpens the smooth-conic bound to the same threshold \(p>e\). Over finite fields the positive-characteristic assertions concern the geometric generic linear form, not the existence of a rational point in its Lefschetz open set.

**Scope and priority.** [Harima–Migliore–Nagel–Watanabe (2003), §2, immediately before Remark 2.9](https://uniwersalizm.uken.krakow.pl/wp-content/uploads/sites/122/2024/05/Lefschetz-Preparatory-School-Notes-by-Migliore-and-Favacchio-v2.pdf#page=125) prove ternary complete-intersection WLP but conjecture SLP there; this settles their full quadratic-generator slice. For the larger question on arbitrary ternary graded Gorenstein algebras, see [Seceleanu (2019), Question 6.1](https://aseceleanu.github.io/files/918-Lefschetz-Notes.pdf#page=45). WLP for order two is already known, for instance [Migliore–Zanello (2008), Corollary 3.2](https://arxiv.org/pdf/0803.3413#page=6). The [2023 Abdallah–Altafi–Iarrobino–Seceleanu–Yaméogo Main Theorem and Tables 1–2](https://arxiv.org/pdf/2203.01258#page=3) give SLP for Sperner number at most six and for additional order-two Hilbert functions; they explicitly omit the order-two profiles starting \((1,3,5,6,7,\ldots)\) or \((1,3,5,7,\ldots)\) outside that range. The present theorem includes both omitted classes with no Sperner bound. [Marangone, Corollary 4.2](https://arxiv.org/pdf/2404.16238#page=13) proves maximal rank for the power two in every ternary complete intersection, not the higher powers here. [Altafi, Theorems 4.3 and 4.5](https://arxiv.org/pdf/2007.10684#page=8) treat characteristic-zero Gorenstein quotients coming from reduced finite point sets on rational normal curves or plane conics with specified coefficients and a socle-degree bound, not arbitrary ternary Artinian Gorenstein quotients. The [binomial dual-generator theorem, Theorem 5.3](https://arxiv.org/pdf/2502.18149#page=15) is a different sufficient condition: in the two-line and double-line cases below the two binary pieces of the dual generator may be arbitrary, not just monomials. Nothing here proves SLP when there is no quadratic relation.

## 1. Binary input and the centered tests

We use the classical binary strong Lefschetz theorem for every graded Artinian quotient of a two-variable polynomial ring over an infinite field, in characteristic zero or characteristic larger than the largest nonzero degree. See [Harima–Migliore–Nagel–Watanabe (2003), Proposition 4.4](https://uniwersalizm.uken.krakow.pl/wp-content/uploads/sites/122/2024/05/Lefschetz-Preparatory-School-Notes-by-Migliore-and-Favacchio-v2.pdf#page=139) in characteristic zero, and the [2023 paper's introduction and §3](https://arxiv.org/pdf/2203.01258#page=2) for the stated general binary scope and the Briançon reference. Its strong Lefschetz elements form a nonempty Zariski open set. A nonzero binary graded Gorenstein algebra is a complete intersection, including a degree-one generator if its embedding dimension is less than two.

Let \(\tau:A_e\to k\) be a nonzero socle functional, extended by zero to other degrees. The associative product pairing of \(A\) is perfect. For \(0\le i<e/2\) and \(s=e-2i>0\), the map \(L^s:A_i\to A_{e-i}\) is an isomorphism exactly when
\[
                        \beta_L(u,v)=\tau(L^suv),\qquad u,v\in A_i,
\]
is nondegenerate. In the middle degree when \(e\) is even the zero-th power is the identity. The centered tests together imply SLP: below the center, all maps \(\times L^t:A_i\to A_{i+t}\) with \(i+(i+t)\le e\) factor an injective centered map and are injective, and the others follow by duality. It suffices to show each centered determinant is a nonzero polynomial in \(L\), since their product is then nonzero. We may check after algebraic closure and put a nonzero quadric into a standard form; polynomial nonvanishing then descends, and an infinite base field supplies a point in the simultaneous nonvanishing open set.

For any nonzero homogeneous \(w\in A_j\), \(A/(0:w)\) is Gorenstein of socle degree \(e-j\) with pairing \(\tau_w([u][v])=\tau(wuv)\): the radical before quotienting is exactly \((0:w)\), by the perfect pairing of \(A\). Use the zero quotient if \(w=0\); negative graded pieces are zero. We also use the following binary primitive-line observation. If \(B\) is binary Gorenstein of socle degree \(e-1\), \(\ell\) is strong Lefschetz, and \(s=e-2i>0\), then the pairing \(\tau_B(\ell^{s-1}uv)\) is perfect on \(B_i\). Its restriction to the subspace \(\ell B_{i-1}\) is perfect because the resulting pairing on \(B_{i-1}\) is the centered one of exponent \(s+1\), with injection by \(\ell\). Its orthogonal complement is
\[
                         P=\ker(\ell^s:B_i\to B_{e-i}).
\]
Thus \(P\) has a perfect restricted pairing and dimension at most one, since \(B_i/\ell B_{i-1}\) is a degree of a univariate quotient. This includes \(i=0\) with \(B_{-1}=0\).

## 2. A smooth conic

Over the algebraic closure, a rank-three quadric gives the standard identification
\[
                 k[x,y,z]/(q)=k[u,v]^{(2)}
\]
with the second Veronese, using \(u^2,uv,v^2\) as degree-one generators. Let \(J\) be the remaining ideal in this Veronese subring, and extend \(J\) to \(k[u,v]\). The even part of the extension is exactly \(J\), because the generators have even degree and their even-degree multiples use only even-degree polynomials. Consequently \(A\) is the even Veronese part of the binary quotient \(B=k[u,v]/Jk[u,v]\). The latter is Artinian, with zero degree \(2e+2\) and above, because its even degree \(2e+2\) is zero and it is standard graded. A strong Lefschetz element \(\ell\) of \(B\) gives the strong Lefschetz element \(\ell^2\) on the Veronese: the map \(A_i\to A_{i+t}\) of exponent \(t\) is exactly the binary map \(B_{2i}\to B_{2i+2t}\) of exponent \(2t\). This argument does not even need \(A\) to be Gorenstein.

## 3. Two lines: the relation \(xy=0\)

Put \(U_x=(x)_i,\ U_y=(y)_i,\ W=U_x+U_y\) inside \(A_i\). Let \(J=(0:(x,y))\) and \(A/(x,y)=k[z]/(z^u)\), where \(u\ge1\). Under the graded socle pairing \(J\) is the graded dual of \(A/(x,y)\), reflected in degree \(e\). Set \(v=e-u+1\). Thus \(J_i=0\) if \(i<v\), and otherwise \(J_i\) is one-dimensional and pairs perfectly with the class of \(z^{e-i}\). Also \(W\) has codimension one for \(i<u\) and equals \(A_i\) for \(i\ge u\).

Write \(L=z+\alpha x+\eta y\). Cross pairings between \(U_x,U_y\) are identically zero. On \(U_x\) the form is pulled back from the centered pairing on \(C_x=A/(0:x^2)\), of socle degree \(e-2\), through the surjection \(xu\mapsto[u]\in(C_x)_{i-1}\). This is well defined since multiplication by \(x\) takes any ambiguity into zero. Indeed
\[
                \beta_L(xu,xw)=\tau\bigl(x^2(z+\alpha x)^suw\bigr),
\]
and \(C_x\) is binary because \(y\in(0:x^2)\). The kernel of the displayed surjection is exactly \(U_x\cap J_i\): a multiple of \(x\) already kills \(y\) and belongs to the kernel precisely when it also kills \(x\). If \(x^2=0\), this says the whole restriction is zero and its radical is all of \(U_x\). The same holds for \(y\). Choose \(\alpha,\eta\) so both binary centered pairings are perfect, where nonzero; the affine condition that the coefficient of \(z\) be one meets any nonempty homogeneous binary Lefschetz open set. By testing separately against \(U_x,U_y\), the radical on \(W\) is then exactly \(W\cap J_i\), irrespective of whether the two summands' intersection is zero.

If \(i\ge v\), then \(i<u\) because \(2i\le e=u+v-1\), so \(z^i\) gives a complement to \(W\). For any generator \(j\) of \(J_i\),
\[
                             \beta_L(j,z^i)=\tau(jz^{e-i})\ne0.
\]
If \(j\in W\), the restriction to any complement of \(kj\) in \(W\) is nondegenerate, and the remaining two-by-two form on the radical and a corrected complement has a zero diagonal entry and nonzero off-diagonal entry. If \(j\notin W\), then \(j\) itself is a complement, is orthogonal to \(W\), and \(\beta_L(j,j)\ne0\) since \(j\equiv c z^i\bmod W\) with \(c\ne0\). This proves the test in both cases. If \(u\le i<v\), the form on \(W=A_i\) is already perfect.

It remains that \(i<\min(u,v)\). Now \(W=U_x\oplus U_y\) with perfect restrictions (the intersection lies in \(J_i=0\)), and \(z^i\) is the third, one-dimensional summand. Work with generic \(\alpha,\eta\). Let
\(\Psi=z^i+xu+yw\) be the unique correction of \(z^i\) by \(W\) that is orthogonal to \(W\), and let \(Q(\alpha,\eta)=\beta_L(\Psi,\Psi)\) be its Schur scalar. Derivatives of \(\Psi\) belong to \(W\), so
\[
            \partial_\alpha Q
              =s\,\tau_x\bigl((z+\alpha x)^{s-1}\psi_x^2\bigr),
 \qquad B_x=A/(0:x),\quad \psi_x=[z^i+xu]\in (B_x)_i.       \tag{1}
\]
Here \(B_x\) is binary because \(y\) kills \(x\); its trace is \(\tau_x([b])=\tau(xb)\). Orthogonality to \(U_x\), tested on all \(x a\) in degree \(i\), says \((z+\alpha x)^s\psi_x=0\) in \(B_x\), by binary socle duality. The corresponding statements apply to \(B_y\).

At least one branch, say \(x\), has \([z^i]\notin x(B_x)_{i-1}\). Otherwise choose \(u',w'\) with \(z^i+xu'\) killing \(x\) and \(z^i+yw'\) killing \(y\); their combined \(z^i+xu'+yw'\) lies in \(J_i=0\) but has nonzero class modulo \(W\). For that \(x\) branch \(\psi_x\ne0\). Take \(z+\alpha x\) strong Lefschetz on \(B_x\), in addition to the prior binary tests. The primitive-line observation makes the right of (1) nonzero. Since \(s\) is nonzero in the field, \(Q\) cannot be identically zero. This proves nondegeneracy generically and completes the two-line case.

## 4. A double line: the relation \(x^2=0\)

Use \(S=k[y,z]\), \(U=(x)\) and \(J=(0:x)\), so \(U\subset J\), and \(J=U^\perp\) for the full associative pairing of \(A\). Write
\[
                         C=A/U,\quad B=A/J,\quad K=J/U\subset C .
\]
The product pairing descends on \(K\), with a perfect pairing between \(K_i\) and \(K_{e-i}\): indeed \(J^\perp=U\). Also \(B\) is a binary Gorenstein quotient of \(S\) of socle degree \(e-1\), since the trace is \(\tau_x\). Write \(B=S/(f,g)\) with generator degrees \(a\le b\). The degree sum is \(a+b=e+1\). Since \(C\) is a quotient of \(S\) and maps onto \(B\), the two generators \(f,g\) generate \(K\) as an \(S\)-module.

First, the pairing \(\beta_L\) on \(K_i\) using lifts in \(J_i\) is generically perfect, and independent of the coefficient of \(x\) in \(L\). If \(i<a\), \(K_i=0\). If \(i\ge a\), then \(i\le e-i\le b-1\), so in **both** degrees \(i,e-i\) the classes \(f\) times binary polynomials span \(K\). For \(t=i,e-i\), the surjection \(S_{t-a}\to K_t,\ u\mapsto[fu]\), identifies this space with the degree \(t-a\) piece of the binary quotient \(D=A/(0:f^2)\): by the perfect pairing with \(K_{e-t}\), a class \(fu\) is zero in \(K_t\) exactly when \(\tau(f^2uw)=0\) for every \(w\in S_{e-t-a}\). This is precisely the degree-\((t-a)\) kernel of the map onto \(D\), since \(x f=0\) in \(A\), so \(D\) is binary. If \(f^2=0\) the indicated \(K_t\)'s are zero. Otherwise \(D\) has socle degree \(e-2a\) and the pairing on \(K_i\) for \(L=\ell+\alpha x\) is its centered pairing for the binary form \(\ell\). It is therefore perfect for \(\ell\) generic by the binary theorem, as asserted.

Choose a binary \(\ell\) also strong Lefschetz on \(B\), and vary \(L=\ell+\alpha x\). The subspace \(U_i\) is isotropic for \(\beta_L\). Via \(x u\leftrightarrow[u]\in B_{i-1}\), its pairing against \(A_i\) is
\[
                         \beta_L(xu,w)=\tau_x(\ell^s[u]\bar w),
\]
where \(\bar w\) is the image in \(B_i\). This pairing has full row rank, because \(\ell^s:B_{i-1}\to B_{e-i-1}\) is injective by binary SLP and \(\dim B_{e-i-1}=\dim B_i\ge\dim B_{i-1}\). For \(i=0\) the row space is zero. It suffices for nondegeneracy on \(A_i\) to check the induced form on \(U_i^{\perp_{\beta_L}}/U_i\): the orthogonal complement has codimension \(\dim U_i\), so a perfect form on this residual quotient makes the original form perfect. The complement and quotient space are independent of \(\alpha\), since the pairing against \(U_i\) is. In \(C_i=A_i/U_i\), this residual is the preimage of
\[
                          P=\ker(\ell^s:B_i\to B_{e-i})
\]
under \(C_i\to B_i\). In particular the residual modulo \(K_i\) is the binary primitive space \(P\), of dimension zero or one.

By the first part of this section the residual form on \(K_i\) is perfect. Its pairing with the whole residual is independent of \(\alpha\), since representatives in \(J_i\) annihilate \(x\). If \(P=0\) we are done. Otherwise choose a lift \(w\) of \(0\ne\psi\in P\), and subtract the unique correction by \(K_i\) to be orthogonal to \(K_i\), using the same correction for all \(\alpha\). Its self-pairing as a function of \(\alpha\) has derivative
\[
                              s\,\tau_x(\ell^{s-1}\psi^2)\ne0
\]
by the primitive-line observation. The residual is therefore nondegenerate for generic \(\alpha\). This proves the remaining test and the theorem.

In §§3–4 all auxiliary binary socle degrees are at most \(e-1\); the only needed nonvanishing integer is the positive \(s\le e\). These proofs thus work when \(p>e\), with no separability issue after imposing the polynomial nonzero derivative. In §2 the largest possible binary degree is \(2e+1\), giving the larger uniform characteristic bound stated above.