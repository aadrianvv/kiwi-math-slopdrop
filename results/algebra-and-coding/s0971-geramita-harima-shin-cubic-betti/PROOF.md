# Greatest cubic Gorenstein Betti diagrams in every characteristic-two codimension

**Theorem.** Over every field of characteristic two and for every \(r\ge1\), the class of standard graded Artinian Gorenstein algebras with Hilbert function \((1,r,r,1)\) has a greatest graded Betti diagram in the entrywise order. Its formula and its explicit simultaneous maximizers are the same as in the [characteristic-zero theorem](geramita-harima-shin-cubic-gorenstein-greatest-betti-diagrams.md) and the [odd-characteristic extension](geramita-harima-shin-cubic-gorenstein-betti-odd-characteristic.md). The [earlier characteristic-two companion](geramita-harima-shin-cubic-gorenstein-betti-characteristic-two.md) proves the result on \(r=r_m,r_m+1\), where \(r_m=m+\binom{m+1}{2}\); here we cover all remaining strata. Thus the cubic slice of [Geramita–Harima–Shin's question, as stated by Peeva–Stillman (2009), Problem 6.1, p. 168](https://projecteuclid.org/journals/journal-of-commutative-algebra/volume-1/issue-1/Open-Problems-on-Syzygies-and-Hilbert-Functions/10.1216/JCA-2009-1-1-159.pdf#page=10) is complete in all characteristics. No higher socle-degree claim is made. The earlier theorem discusses the prior greatest diagrams under the weak Lefschetz property and the full Perazzo Betti tables.

For \(r\ge2\), write uniquely \(r=r_m+t\) with \(m\ge1\) and \(0\le t\le m+1\). The minimum generic multiplication rank from degree one to degree two in characteristic two is
\[
  k_{\min}=2m+
  \begin{cases}
     0,&t=0,1,\\
     1,&t=2,\\
     2,&3\le t\le m+1.
  \end{cases}                                                            \tag{1}
\]
In particular it is one below the odd-characteristic minimum on both \(t=1\) and \(t=2\). The Betti extremum is nevertheless unchanged. To state it, set \(k_0=2m+\min(t,2)\), \(L=r-1\), \(s_0=r-k_0\), and let \(G_{L,b}(p)\) be the sum of \(\binom{\max(u)-1}{p-1}\) over the lexicographically smallest \(b\) degree-two monomials in \(L\) variables, with outside-range binomials zero. Then
\[
 \beta_{p,p+1}^{\max}
 =r\binom rp-\binom r{p+1}
       -k_0\binom L{p-1}-G_{L,s_0}(p)-G_{L,s_0}(r-p+1),
 \qquad 1\le p\le r-1.                                                   \tag{2}
\]
The remaining intermediate strand follows by Gorenstein self-duality; the endpoint entries are \(\beta_{0,0}=\beta_{r,r+3}=1\). At \(r=1\) only the endpoint entries occur and the generic multiplication rank is one.

## 1. Two linear algebra facts in characteristic two

Work over an algebraic closure for rank lower bounds. A linear system of symmetric bilinear forms \(Q\) of generic evaluation rank \(a\) has \(\dim Q\le\binom{a+1}{2}\), as in the earlier characteristic-two companion. Here is the argument including its alternating case. For generic \(x\), let \(E=Qx\subset V^*\). If \(B\in Q\) kills \(x\), take evaluations of a basis of \(E\) at \(x+\lambda y\), wedge with \(\lambda By\), and use the rank bound. The coefficient linear in \(\lambda\) forces \(By\in E\) for all \(y\); hence \(B\) vanishes against the annihilator of \(E\) in each slot. If some form is nonalternating, take \(x\notin E^\perp\) and an \(a\)-dimensional complement to \(E^\perp\) containing \(x\). Restriction to this complement is injective: vanishing upon restriction first implies \(Bx=0\) because \(Bx\in E\), then the support property applies. If all forms are alternating, \(x\in E^\perp\), so use instead an \(a\)-dimensional complement plus \(Kx\) (for \(x\ne0\)). The same injectivity holds and the alternating dimension on \(a+1\) variables is \(\binom{a+1}{2}\). The zero-rank family is zero.

We will need bounds on intertwiners \(Q=Q^{\mathsf T}\) on an \(n\)-dimensional space, with \(P Q=Q P^{\mathsf T}\) and \(PQ\) alternating. If \(P\ne0\), their dimension is at most \(\binom n2\). If the intertwiners \(Q\) themselves must also be alternating and \(P\) is **nonscalar**, the bound improves to \(\binom{n-1}{2}\).
To see this, put \(P\) in Jordan form, transforming \(Q\) by congruence. Blocks from different eigenvalues vanish, and the block between Jordan chains of lengths \(b,b'\) of the same eigenvalue has at most \(\min(b,b')\) parameters. Indeed the entry recurrence is constancy along anti-diagonals, with the vanishing boundary imposed by the two chain lengths. In particular a diagonal block of size \(b\) has at most \(b\) parameters, on anti-diagonals \(2,\dots,b+1\) when the largest permitted index is counted as the sum of the two indices (both starting at one). Write \(c_{\lambda,j}\) for the number of blocks of eigenvalue \(\lambda\) of length at least \(j\). The symmetric dimension bound without the alternating-product condition is \(\sum_{\lambda,j}\binom{c_{\lambda,j}+1}{2}\), at most \(\binom n2+1\) for nonscalar \(P\), since the counts sum to \(n\) and at least two are positive. If \(P\ne0\), the product condition imposes at least one genuine diagonal equation: for a nonzero eigenvalue use \(Q=e_1e_1^{\mathsf T}\) in that block, and for a nonzero nilpotent block use \(Q=e_1e_2^{\mathsf T}+e_2e_1^{\mathsf T}\) there. Both are symmetric intertwiners, with nonzero diagonal in their product. A nonzero scalar \(P\) simply requires \(Q\) alternating. For the improved bound, on every diagonal Jordan block an alternating \(Q\) already kills the even anti-diagonals; the diagonal of \(PQ\) kills the odd anti-diagonals via \(Q_{i+1,i}\). Thus the dimension bound only counts distinct pairs of chains, giving \(\sum_{\lambda,j}\binom{c_{\lambda,j}}2\le\binom{n-1}{2}\) for nonscalar \(P\).

## 2. A large-family lemma with alternating products

Let \(B\) be a nondegenerate symmetric bilinear form on a space of dimension \(2m\) in characteristic two, and let \(\mathcal A\) be a linear space of \(B\)-self-adjoint operators such that
\[
 B(Ax,A'x)=0\quad\text{for all }A,A'\in\mathcal A,\ x\in V.               \tag{3}
\]
If \(\dim\mathcal A>\binom m2+1\), all the images lie in a fixed totally isotropic \(m\)-plane. In the case in which all forms \(B(A\,\cdot,\cdot)\) are alternating, this dimension inequality is itself impossible.

In fact (3) means the bilinear form belonging to \(AA'\) is alternating. It is therefore symmetric in this characteristic, so \(AA'=A'A\). The evaluation space \(\mathcal A x\) is totally isotropic and has generic dimension at most \(m\); by §1 its dimension is exactly \(m\) under the strict hypothesis. In particular \(m=1\) is excluded already by the dimension bound. For generic \(x\) put \(U=\mathcal A x=U^\perp\). The kernel \(\mathcal K\) of evaluation at \(x\) annihilates \(U\) by commutation, so self-adjointness puts its image in \(U\). Its dimension satisfies
\[
                   \dim\mathcal K>\binom{m-1}{2}.
\]
The span \(J\) of these images is preserved by every \(A\). The operators in \(\mathcal K\), since they are self-adjoint and supported in \(J\), correspond to matrices \(Q:J^*\to J\) symmetric in paired coordinates. For \(P=A|_J\), commutation gives \(PQ=QP^{\mathsf T}\), and (3) gives that \(PQ\) is alternating.

If all the forms belonging to \(\mathcal A\) are alternating, then \(x\in U^\perp=U\). Here \(\mathcal K\) consists of alternating matrices on \(J\), so its dimension forces \(J=U\). The stronger intertwiner bound in §1 implies every \(P\) is scalar. But then evaluations on \(x\in U\) have rank at most one, a contradiction.

Otherwise choose \(x\) also with \(B(Ax,x)\ne0\) for some \(A\), so \(U_0=U\cap x^\perp\) is an \((m-1)\)-plane. The kernel images lie in \(U_0\) because they annihilate \(x\), and \(J=U_0\) since symmetric forms supported on at most \(m-2\) dimensions have dimension at most \(\binom{m-1}{2}\). Now the first intertwiner bound in §1 implies every \(P=0\). Thus every \(A\) annihilates \(J\).

Choose a splitting \(V=J\oplus L_2\oplus J'\) where \(L_2\) represents the nondegenerate form on \(J^\perp/J\) of dimension two, and \(J'\) is dual to \(J\) and orthogonal to \(L_2\) (it need not be isotropic). Every operator has block form
\[
 A=\begin{pmatrix}0&C_A&D_A\\0&G_A&C_A^*\\0&0&0\end{pmatrix},
\]
where \(D_A\) is symmetric and \(G_A\) self-adjoint on \(L_2\); the star indicates the adjoint under these pairings. In particular commutation gives \(C_A G_{A'}=C_{A'}G_A\), and the \(J^*\to J\) block \(C_A C_{A'}^*\) of \(AA'\) is alternating.

If \(B\) is nonalternating, write \(B(x,x)=B(c,x)^2\) for the unique characteristic vector \(c\), by linearity of the square root over the algebraic closure. All images are in \(c^\perp\) by (3), and hence all operators kill \(c\). Choose \(x\) generically with \(B(c,x)\ne0\) as well. Then \(c\in U=U^\perp\), and \(c\notin J\); choose \(L_2\) containing \(c\). It follows that \(C_A\) and \(G_A\) kill \(c\), so the images of their adjoints are in the line \(Kc=U/J\) inside \(L_2\). Thus all original images lie in \(U\).

If \(B\) is alternating, \(L_2\) is symplectic. An alternating bilinear form on \(L_2\) is a scalar times its symplectic form, so every \(G_A G_{A'}\) is scalar. If some \(G_A\) is invertible, the family of \(G\)'s has dimension one, and commutation forces \(C_{A'}=0\) for every \(A'\) in the kernel of \(G\). This gives \(\dim\mathcal A\le1+\dim\operatorname{Sym}^2J=1+\binom m2\), a contradiction. Otherwise all products of the \(G\)'s are zero. Some \(G\) is nonzero, since \(x\in J^\perp\) and evaluation on \(x\) projects onto \(U/J\). A nonzero \(G\) has rank one, with image equal to kernel and common to all nonzero \(G\)'s by their zero products; this line is \(U/J\). The family of \(G\)'s is at most one-dimensional. There must be an \(A'\) in the kernel of \(G\) with \(C_{A'}\ne0\), or else the preceding dimension bound still holds. Commutation puts the image of \(C_{A'}^*\) in \(U/J\), and that image is nonzero. For every \(A\), the product \(C_A C_{A'}^*\) is alternating and has rank at most one, so it is zero (alternating forms have even rank in any characteristic). This forces every \(C_A\) to kill \(U/J\), hence every \(C_A^*\) has image in \(U/J\). Again all original images lie in \(U\). This proves the lemma.

## 3. Application to the minimum generic multiplication rank

A divided-power inverse-system cubic is a symmetric trilinear tensor \(T\), with no division by a factorial. Conciseness is injectivity of \(v\mapsto T(v,-,-)\). Let \(e\) give the maximal rank \(k\) of \(H_e=T(e,-,-)\), and let \(W=\ker H_e\). On a complement to \(W\) its block \(B\) is invertible. Expand the Schur complement of \(H_e+\lambda H_x\): the \(WW\)-block of \(H_x\) vanishes, and if \(B_x\) is the corresponding cross block, \(B_x^{\mathsf T}B^{-1}B_x=0\). Thus the independent \(r-k\) forms \(Q_w=T(w,-,-)\) for \(w\in W\) descend to the complement, and the operators \(B^{-1}Q_w\) satisfy (3). Their evaluation rank is at most \(\lfloor k/2\rfloor\), so §1 gives \(r-k\le\binom{\lfloor k/2\rfloor+1}{2}\). In particular \(k\ge2m\).

If \(T\) is alternating, every \(H_e\) has even rank. At rank \(2m\) all the forms \(Q_w\) are alternating, so §2 gives \(r-k\le\binom m2+1\), hence \(t\le1\).

If \(T\) is nonalternating, take \(e\) generically also with \(T(e,e,e)\ne0\): the coefficient on a repeated-index basis monomial in that cubic polynomial is either the tensor entry or three times the entry, both nonzero whenever the entry is nonzero, and some such entry exists. Use a complement containing \(e\). Each operator \(B^{-1}Q_w\) kills \(e\) by symmetry, so restrict them injectively to the nondegenerate \(e^\perp\). At \(k=2m\) its odd dimension \(2m-1\) bounds their evaluation rank by \(m-1\), hence \(t=0\).

It remains to exclude \(k=2m+1\) for \(t\ge3\). Now \(e^\perp\) has dimension \(2m\) and the family has dimension \(\binom m2+t-1>\binom m2+1\). By §2 their images lie in a common \(m\)-plane, so the kernel quadrics use only \(m\) linear coordinates \(u\). They have generic evaluation rank \(m\) by §1. Write \(T\) as the tensor of \(\sum_i X_i Q_i(u)+G(u,z)\), where the \(X_i\)'s correspond to \(W\), and there are \(m+1\) residual \(z\)-coordinates. There are no terms with two factors from the \(X_i\)'s, because \(T(W,W,-)=0\). On choosing \(m\) independent \(X,u\)-pivots, the Hessian rank is \(2m+\operatorname{rank}G_{zz}\): the \(X,z\)-block is zero, so the coupling to the paired \(u\)-pivots changes no \(zz\)-entry in the Schur complement. Thus the linear system \(G_{zz}\) has rank at most one, and its symmetric matrices are supported on one fixed coordinate (two rank-one matrices with different image lines have rank-two sum). In the other \(m\) residual directions the contractions are quadrics in \(u\) alone. By conciseness their classes are independent modulo the \(r-k\) kernel quadrics, but the available dimension \(\binom{m+1}2-(r-k)=m-t+1\) is too small. This excludes the alleged rank.

Full Perazzo and the previous alternating example give equality in (1) at \(t=0,1\). The latter is the tensor \(\sum_{i<j}X_{ij}u_i u_j\) on \(m+1\) base variables, with all coefficients specified as symmetric tensor entries. Its full system of alternating quadrics evaluates at a generic base vector with rank \(m\), and the remaining one-dimensional base restriction of its alternating Hessian vanishes. Thus its generic rank is \(2m\). The alternating full-system tensor is classical, see [Draisma–Shaw, §4 and Theorem 4.1](https://arxiv.org/pdf/0909.5676#page=7); their singular-line and large singular-subspace results concern alternating forms and not this extremal Betti problem. For \(t=2\) append a disjoint divided-power cube to this example, giving generic rank \(2m+1\). For \(t\ge3\) the earlier marked partial Perazzo form has generic rank \(2m+2\): its coefficient quadrics on \(m+1\) base variables evaluate with full rank, by the full system on the first \(m\) variables and a single nonzero last-coordinate derivative from a marked mixed quadric. All witnesses are concise over the ground field itself. This proves (1).

## 4. The diagram does not change

The [earlier characteristic-two companion, §§2–3](geramita-harima-shin-cubic-gorenstein-betti-characteristic-two.md) shows that the exterior pivot bound is valid for any maximal-rank \(e\), including \(e\in W\), by choosing the complement to \(Ke\) in the exterior factors independently of the complement to \(W\) in the last factor. Combined with the characteristic-free lex Betti comparison, at a Hessian rank \(k\) that bound for the outgoing Koszul rank is
\[
       B_p(k)=k\binom L{p-1}+G_{L,r-k}(p)+G_{L,r-k}(r-p+1).
\]
It is nondecreasing in \(k\): deleting one lex-suffix monomial of maximum index \(i\le L\) decreases the paired sum by at most
\(\binom{L-1}{p-1}+\binom{L-1}{p-2}=\binom L{p-1}\).
Likewise the equality calculation from the characteristic-zero theorem is valid over characteristic two for all its witnesses, as detailed in that companion: square tensors still span the symmetric forms by subtraction of rank-one squares, and the marked perturbations use
\[
  (u_i+\epsilon z)^{\otimes2}-u_i^{\otimes2}
  =\epsilon(u_i\otimes z+z\otimes u_i+\epsilon z^{\otimes2}).
\]
Thus the same candidates attain \(B_p(k_0)\) simultaneously. The newly needed case \(t=2\) has \(r-k_0=\binom m2\), the full quadratic lex suffix on the last \(m-1\) variables. Replacing \(k_0\) by \(k_{\min}=k_0-1\) adds exactly one allowed monomial, with maximum index \(L\), to that suffix, so Pascal gives \(B_p(k_{\min})=B_p(k_0)\). This was already checked for \(t=1\); the other strata have \(k_{\min}=k_0\). Subtracting these minimum ranks from \(r\binom rp-\binom r{p+1}\) in the Koszul complex proves (2). The arguments can use the algebraic closure for genericity since graded Betti numbers are invariant under field extension.
## Reviewed companion from the December campaign

# F01: PASS; existing-entry support only  Source: pinned campaign 3354ebe, algebra/geramita-harima-shin-cubic-characteristic-two-alternating-rank-rigidity.md. Target: K1054.  ## Scope Unique concise alternating cubic orbit over every characteristic-two field at r=(m+1)+binom(m+1,2), generic rank 2m, m≥3. Not all maximal Betti diagrams.  ## Proof audit Schur complement coefficients 1–3 force W 2-singular, commuting evaluation isotropic, dimension forces maximal evaluation space Lagrangian. Third coefficient proves invariance. Radical argument and alternating product classification force full alternating quotient; 2-singular extension using pivot restriction and alpha wedge identity; unique maximal 2-singular subspace descends finite fields. m=2 counterexample direct volume sum.  ## Literature audit Draisma–Shaw https://arxiv.org/abs/0909.5676 Theorem 4.1 old orbit given maximal 2-singular subspace, new necessity from generic rank. No fresh exact match. Link K1054 lead, already audited, no new rank.  Targeted current solved-conjectures, AI catalogue, primary source searches did not locate an exact equivalent; independent audit not external refereeing. See [geramita-harima-shin-cubic-characteristic-two-alternating-rank-rigidity](supporting/geramita-harima-shin-cubic-characteristic-two-alternating-rank-rigidity.md).
