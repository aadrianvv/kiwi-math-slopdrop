# Greatest Betti diagrams of cubic Artinian Gorenstein algebras

Let \(K\) be any field of characteristic zero. In the class of standard graded Artinian Gorenstein algebras of fixed Hilbert function \((1,r,r,1)\), there is a **greatest graded Betti diagram**, in the entrywise order, for every \(r\ge1\). This is the entire socle-three slice of the Geramita–Harima–Shin question, without a Lefschetz assumption. It does not answer the question for arbitrary Hilbert functions.

The question is attributed to [Geramita–Harima–Shin, Adv. Math. 152 (2000), 78–119](https://doi.org/10.1006/aima.1998.1889) in [Peeva–Stillman (2009), Problem 6.1, p. 168](https://projecteuclid.org/journals/journal-of-commutative-algebra/volume-1/issue-1/Open-Problems-on-Syzygies-and-Hilbert-Functions/10.1216/JCA-2009-1-1-159.pdf#page=10). [Migliore–Nagel](https://arxiv.org/abs/math/0103197) and [Richert](https://doi.org/10.1080/00927872.2023.2301515) find the greatest diagram in the class having the weak Lefschetz property. [Miró-Roig–Pérez, Theorem 4.8](https://arxiv.org/pdf/2501.12303#page=12) compute the Betti tables of full Perazzo algebras, but not their unrestricted extremality or the diagrams of the partial family below; their Problem 5.1 asks about arbitrary Perazzo resolutions, which we do not claim to compute. The argument here couples the exact Hessian minimum in the [same-package companion](geramita-harima-shin-cubic-gorenstein-all-codimensions.md) with an exterior-rank inequality and its exact attainment.

For \(r\ge2\) take the unique \(m\ge1\) and \(0\le t\le m+1\) such that
\[
 r=m+\binom{m+1}{2}+t,\qquad k=2m+\min(t,2),\qquad L=r-1,\qquad s=r-k.
\]
Write \(G_{a,b}(p)\) for
\[
 \sum_{u}\binom{\max(u)-1}{p-1},
\]
where \(u\) ranges over the lexicographically **smallest** \(b\) degree-two monomials in \(x_1>\cdots>x_a\), and \(\max(u)\) is the largest index occurring in \(u\). A binomial is zero outside its usual range. The greatest diagram has
\[
 \boxed{\quad\beta_{p,p+1}^{\max}
 =r\binom rp-\binom r{p+1}
  -k\binom{r-1}{p-1}
  -G_{L,s}(p)-G_{L,s}(r-p+1),\qquad 1\le p\le r-1.\quad}               \tag{1}
\]
The remaining intermediate row is \(\beta_{p,p+2}^{\max}=\beta_{r-p,r-p+1}^{\max}\), and the endpoints are \(\beta_{0,0}=\beta_{r,r+3}=1\); all other entries vanish. At \(r=1\) there are just the two endpoints. We use Betti numbers of the quotient over the polynomial ring in \(r\) variables; the corresponding ideal diagram is the positive part shifted by one homological degree.

Explicit simultaneous maximizers, with disjoint \(X\) and \(u,z\) variables, are apolar to:
* \(t=0\): the full Perazzo cubic \(\sum_{1\le i\le j\le m}X_{ij}u_i u_j\);
* \(t=1\): the same cubic plus an independent cube \(z^3\);
* \(t\ge2\): \(\sum_{1\le i\le j\le m}X_{ij}u_i u_j+\sum_{i=m-t+2}^m X'_i z u_i\) (exactly \(t-1\) marked indices).

The interchange of the marked indices is immaterial up to renaming variables. The forms are concise: the \(X,X'\) derivatives are independent, and the common directional derivative kernel of their coefficient quadrics on the base variables is zero. For \(t=1\) the extra pure cube also keeps conciseness. In particular these are defined over the ground field itself. The companion's uniqueness theorem for the \(\beta_{1,3}\) maximum at \(t=0,m\ge3\) also gives uniqueness, up to linear change over an algebraic closure, of the greatest-table algebra in those strata.

## 1. A Koszul rank bound with two complementary pivots

Write \(V=A_1\) and identify \(A_2\) with \(V^*\) using \(A_3=K\) and the perfect pairing. Multiplication in degrees \(1,1\) is the polarization \(T(v,w,-)\) of the inverse-system cubic. Put
\[
 D_p:\bigwedge^p V\otimes V\longrightarrow\bigwedge^{p-1}V\otimes V^*,
 \qquad
 D_p(v_1\wedge\cdots\wedge v_p\otimes w)
 =\sum_i(-1)^{i-1}(v_1\wedge\cdots\widehat v_i\cdots\wedge v_p)\otimes T(v_i,w,-).
\]
In Koszul total degree \(p+1\), the incoming map from \(\bigwedge^{p+1}V\otimes A_0\) is injective (on basis wedges its images have disjoint tensor supports). Consequently \(\beta_{p,p+1}=r\binom rp-\binom r{p+1}-\operatorname{rank}D_p\). Minimality and absence of linear ideal generators give \(j\ge p+1\) for any intermediate \(\beta_{p,j}\ne0\); Gorenstein self-duality with shift \(r+3\) gives \(j\le p+2\) and the stated symmetry. It suffices to minimize \(\operatorname{rank}D_p\) simultaneously.

For a quadratic system \(Q\subseteq \operatorname{Sym}^2 U^*\), write \(g_Q^U(a)\) for the rank of the analogous wedge map \(\bigwedge^a U\otimes U\to\bigwedge^{a-1}U\otimes Q^*\), where a product \(uv\) evaluates on \(q\) as its symmetric bilinear form at \(u,v\). Set \(g_Q^U(a)=0\) outside \(1\le a\le\dim U\). Wedge pairing to \(\bigwedge^{\dim U}U\) shows that the map \(\bigwedge^b U\otimes Q\to\bigwedge^{b-1}U\otimes U^*\) defined by the same products has rank \(g_Q^U(\dim U-b+1)\): this is the transpose up to the overall Koszul sign after identifying complementary wedge powers.

Take \(e\in V\) with \(H_e=T(e,-,-)\) of generic rank \(k'\) and \(T(e,e,e)\ne0\). Such \(e\) exists over this infinite field by two nonempty open conditions. Put \(W=\ker H_e\), \(s'=r-k'\). The resulting quadrics \(Q=(T(w,-,-))_{w\in W}\) are linearly independent as a system parameterized by \(W\) because the cubic is concise. They descend to \(U=V/Ke\) because \(T(w,e,v)=0\) for all \(v\). In particular \(Q\) is an \(s'\)-dimensional space of quadrics in the **ambient** space \(U\) of dimension \(L=r-1\), even if its quadrics depend on fewer variables.

Identify \(U\) with a chosen complement to \(e\) for wedge factors, and choose a complement \(R\) to \(W\) for the last tensor factor. On the domain \(e\wedge\bigwedge^{p-1}U\otimes R\), the component of the output without \(e\) is the isomorphism \(1\otimes H_e|_R\) onto \(\bigwedge^{p-1}U\otimes W^\circ\), where \(W^\circ\subseteq V^*\) is the annihilator of \(W\). This is a pivot of rank \(k'\binom{L}{p-1}\), regardless of that domain's other output component. On \(\bigwedge^p U\otimes U\) the output has no \(e\), and its quotient modulo \(W^\circ\) has rank \(g_Q^U(p)\) by evaluation on \(W\). Finally on \(e\wedge\bigwedge^{p-1}U\otimes W\) the no-\(e\) component vanishes, and the remaining component, in \(e\wedge\bigwedge^{p-2}U\otimes (Ke)^\circ\), has rank \(g_Q^U(r-p+1)\) by exterior duality. There is no overlap between these chosen pivots: first reduce a relation modulo \(W^\circ\) on the no-\(e\) output, then apply the isomorphism onto the no-\(e\) part in \(W^\circ\), then use the remaining with-\(e\) rank. In particular, at \(p=1\) the last component is zero on both sides. Thus
\[
 \operatorname{rank}D_p\ge k'\binom{L}{p-1}+g_Q^U(p)+g_Q^U(r-p+1).      \tag{2}
\]

## 2. Lex minimization and the Hessian minimum

For any \(b\)-dimensional quadratic system on an \(a\)-dimensional space \(U\), \(g_Q^U(p)\ge G_{a,b}(p)\). Indeed, take the auxiliary algebra \(B\) whose degree-two relations are the annihilator of \(Q\), with all cubic and higher forms killed. Its Hilbert function is \(1,a,b\), even if \(B\) has a degree-one socle. Its linear-strand entry is \(a\binom ap-\binom a{p+1}-g_Q^U(p)\). The [Bigatti–Hulett–Pardue lex Betti theorem](https://arxiv.org/abs/alg-geom/9205006) maximizes this entry on the lex ideal of the same Hilbert function in those same \(a\) variables. By the [Eliahou–Kervaire formula](https://doi.org/10.1016/0021-8693(90)90237-I) that entry for lex is \(\sum_{u\text{ forbidden},\, |u|=2}\binom{\max(u)-1}{p-1}\). The sum over all degree-two monomials is \(a\binom ap-\binom a{p+1}\) (equivalently, set \(B_2=0\) in the same calculation). Thus the least possible rank in this auxiliary problem is exactly \(G_{a,b}(p)\), attained when the allowed quadrics are the lex suffix. The argument uses the correct full ambient \(a\), not the essential number of variables.

The right side of (2) with the two lex bounds substituted is nondecreasing as \(k'\) increases, with \(s'=r-k'\). Removing one allowed monomial with maximum index \(j\le L\) decreases the paired sum by
\[
 \binom{j-1}{p-1}+\binom{j-1}{r-p}
 \le\binom{L-1}{p-1}+\binom{L-1}{p-2}=\binom L{p-1},
\]
which the increase in the first term compensates. This works also at \(p=1\) and \(p=r\) with the binomial convention. By the companion's Hessian theorem (its §§1–3, not its separate cubic-generator calculation), \(k'\ge k=2m+\min(t,2)\). We obtain the universal lower rank in (1).

## 3. Exact ranks for the proposed witnesses

We first show a convenient general attainment identity for a tensor of the form \(F=\sum_\alpha X_\alpha q_\alpha(Y)\) on \(V=X\oplus Y\), with \(Q=\operatorname{span}(q_\alpha)\) of dimension \(\dim X\). Here and below a variable symbol also labels its dual basis direction when used in a wedge. Projection of the map on last-factor \(Y\) to the \(X^*\) output has rank \(g_Q^V(p)\) by viewing \(Q\) as padded by zero in the \(X\) directions. The map on last-factor \(X\) has only \(Y^*\) output, of rank \(g_Q^V(r-p+1)\) by exterior duality (the full \(V^*\) action is supported on \(Y^*\)). These are independent lower bounds without any assumption beyond independence of the quadrics.

If the quadrics have a basis \(q_\alpha=\ell_\alpha^2\), their sum is the exact rank. To see it, split an input \(u\) with last factor in \(Y\), in the kernel of the projection to \(X^*\), by the subset \(J\) of \(X\) wedge labels. For a fixed \(J\) write its remaining tensors as \(\sum_i\omega_i\otimes y_i\), with \(\omega_i\in\bigwedge^{p-|J|}Y\). Vanishing of the projected component, separately for \(J\) and \(\alpha\), means
\[
 \iota_{\ell_\alpha}\Omega_{J,\alpha}=0,\qquad
 \Omega_{J,\alpha}=\sum_i\ell_\alpha(y_i)\omega_i .
\]
An \(\ell_\alpha\)-contraction has kernel equal to its image in adjacent exterior degrees: choose a vector \(v\) with \(\ell_\alpha(v)=1\) and use \(\iota_{\ell_\alpha}(v\wedge\Omega)=\Omega-v\wedge\iota_{\ell_\alpha}\Omega\). The only possible output of this input in the \(Y^*\) block comes by removing a wedge label \(X_\alpha\in J\); it is, up to sign, \(X_{J\setminus\{\alpha\}}\wedge\Omega_{J,\alpha}\otimes\ell_\alpha\). This is already in the image of the last-factor \(X_\alpha\) map: use the same \(X\)-subset \(J\setminus\{\alpha\}\) and a \(Y\) wedge contracting to \(\Omega_{J,\alpha}\). This fills exactly the desired output because \(T(X,X,-)=0\). Thus every residual vector of a projected-kernel input belongs to the existing pure image, so
\[
 \operatorname{rank}D_p=g_Q^V(p)+g_Q^V(r-p+1).                         \tag{3}
\]

The full Perazzo system on \(m\) base variables has a square basis: use \(u_i^2\) and \((u_i+u_j)^2\) for \(i<j\). To apply (3) also to our partial system, write \(a=t-1\ge1\) and deform its marked quadrics to \(z u_i+\epsilon z^2/2\), keeping all \(u_i u_j\). For \(\epsilon\ne0\) the quadrics have a square basis, adding \((u_i+\epsilon z)^2\) for each mark to the preceding full basis. All ranks \(g_{Q_\epsilon}^Y(j)\) are constant even at \(\epsilon=0\). In fact, a quadratic differential annihilating the full \(u\)-system is divisible by the differentiator \(\zeta\) of \(z\). Its remaining degree-one factor \(\lambda\) obeys \(\lambda_i+\epsilon\lambda_z=0\) for the \(a\) marked indices, hence the quadratic annihilator of \(Q_\epsilon\) is \(\zeta M_\epsilon\) with \(M_\epsilon\) an \((m+1-a)\)-dimensional linear space of linear forms. The ideal generated by those quadrics is isomorphic as a graded module to the ideal generated by \(M_\epsilon\), shifted by one, by multiplication by \(\zeta\). Its graded Betti numbers are independent of \(\epsilon\), since a basis of \(M_\epsilon\) is part of a coordinate basis. The quotient's linear strand and the same Koszul expression as in §2 depend only on degrees \(0,1,2\), which proves the assertion about the ranks. Padding by \(X\) contributes \(\binom{\dim X}{p-j}\) copies of the \(j\)-th rank for each \(j\); thus \(g_{Q_\epsilon}^V\) is constant too. Specialization to \(\epsilon=0\) cannot increase \(\operatorname{rank}D_p\), and the two independent lower ranks before (3) still hold. This gives (3) at \(\epsilon=0\) in the partial case.

Order \(X\) derivatives first, then (if present) \(z\), then \(u_1,\ldots,u_m\). In both the full and partial non-cube cases the allowed monomials in degree two are the lex suffix in \(r\) variables: all last-\(m\) quadrics plus, in the partial case, the last \(a\) marks \(z u_i\). Put \(q=\dim Q\). Deleting the last variable removes exactly \(m\) allowed monomials in the full case and \(m+1\) in the partial case, all with maximum index \(r\); the remainder is precisely the lex suffix of length \(s=r-k\) on the first \(L\) variables. Thus in either case, with \(n=\dim Y\),
\[
 g_Q^V(p)=G_{r,q}(p)=G_{L,s}(p)+n\binom L{p-1}.
\]
The complementary term in (3) adds \(n\binom L{r-p}=n\binom L{p-1}\). Since \(2n=k\) in these cases, (3) attains (2) with the lex replacements.

For \(t=1\), write \(r_0=r-1\) for the full Perazzo dimension, and \(R_p\) for its ranks. The direct sum with a cubic on one variable has ranks \(R_p+R_{p-1}+\binom{r_0}{p-1}\): the old rank contributes with the new variable absent or present in the wedge, and the rank from the cube lives in its new covector coordinate. Use \(R_0=0\); the full rank formula has already been proved for \(1\le p\le r_0\). Increasing the ambient lex variable count by one with \(s\) unchanged shifts each allowed maximum index up by one, so \(G_{r_0,s}(p)=G_{r_0-1,s}(p)+G_{r_0-1,s}(p-1)\) by Pascal, and the analogous identity applies to the complementary index. The two old binomials and the cube contribution combine into \((2m+1)\binom{r_0}{p-1}\). Thus the proposed rank is attained in this case as well. This completes the proof of (1). For comparison, its \(\beta_{1,3}\) equals \(\binom{m+2}3+\max(t,\binom t2)\), recovering the previous single-entry theorem.

## 4. Independent finite replay

The optional source [greatest-Betti replay](geramita-harima-shin-cubic-gorenstein-greatest-betti-replay.js) constructs the raw Koszul matrices directly from the indicated symmetric tensor triples, with tensor entries normalized to 1 (rescaling each separate \(X\) coefficient or pure cube achieves this). Exact BigInt elimination on sparse integer columns finds a unit pivot at every step for \(2\le r\le13\), and agrees with the three rank terms in (1) at every intermediate \(p\). For example the rank vectors for \(r=9\) and \(11\), in increasing \(p\), are respectively
\[
 (9,70,240,474,590,474,240,70),\qquad
 (11,108,479,1264,2198,2632,2198,1264,479,108).
\]
The finite replay is not used in the theorem.
