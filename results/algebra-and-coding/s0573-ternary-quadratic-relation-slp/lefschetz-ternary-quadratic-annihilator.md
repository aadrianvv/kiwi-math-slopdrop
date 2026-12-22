# Strong Lefschetz for ternary Artinian Gorenstein algebras with a quadratic annihilator

17 December 2026. Proof-checked exact all-degree class, not the general codimension-three conjecture. Priority remains provisional.

**Theorem.** Let \(A=K[x,y,z]/I\) be standard graded Artinian Gorenstein, of arbitrary socle degree \(d\), over a field of characteristic zero. If \(I_2\ne0\), then \(A\) has the strong Lefschetz property. This includes every three-variable Artinian complete intersection of type \((2,b,c)\), with arbitrary \(b,c\). The generators of \(I\) need not be a regular sequence. We may work over the algebraic closure and descend the nonvanishing conditions (the field \(K\) is infinite).

Use a degree-\(d\) inverse-system functional \(\Phi\) on the polynomial ring, with
\[
 C_i(u,v)=\Phi(uv),\quad u\in S_i,\ v\in S_{d-i},\qquad
 H_i(\ell)(u,u')=\Phi(uu'\ell^{d-2i}).
\]
Then \(I_i=\ker C_i\), and \(\operatorname{rank}H_i(\ell)\le\operatorname{rank}C_i=h_i(A)\). It suffices in every stage \(0\le i\le d/2\) to exhibit equality for some \(\ell\). Each is a nonempty open condition, hence all can be realized simultaneously (by the standard centered Gorenstein Lefschetz criterion, equivalently [Maeno–Watanabe](https://doi.org/10.1215/ijm/1266934795)). Degree zero follows because \(\Phi\ne0\) and pure powers span \(S_d\); \(d-2i=0\) is tautological. We can work on \(S/(Q)\) for any nonzero quadratic \(Q\in I\), using its homogeneous pieces in both pairing matrices. We will repeatedly use the classical [two-variable SLP theorem, Harima–Migliore–Nagel–Watanabe](https://arxiv.org/abs/math/0208201). For a binary functional, this says in particular that every generic centered Hessian has rank the corresponding catalecticant rank, and every generic mixed multiplication has maximal rank on its binary apolar algebra. The zero functional has rank zero in all occurrences below.

## 1. Smooth conic

If \(Q\) has rank three, then \(S/(Q)\cong K[s,t]^{(2)}\), the binary even Veronese ring with degrees halved. The functional \(\Phi\) becomes an arbitrary binary functional of degree \(2d\); write \(B\) for its binary apolar quotient. For each \(i\), the degree-\(i\) apolar kernel inside the Veronese is exactly the ordinary binary apolar kernel in degree \(2i\), because the test pieces on both sides are the full binary degree \(2d-2i\). Hence \(A\cong B^{(2)}\). A binary strong Lefschetz element \(L\in B_1\) gives the strong Lefschetz element \(L^2\in A_1\) by restricting the usual powers to even degrees.

## 2. Two distinct lines

If \(Q\) has rank two, take \(Q=xy\). Each positive-degree piece of \(S/(xy)\) is the sum of the shared line \(Kz^j\) and the two private blocks \(xK[x,z]_{j-1}\), \(yK[y,z]_{j-1}\). Split \(\Phi=\Phi_x+\Phi_y\) into the two binary functionals of degree \(d\) on the respective branches, extending either by zero across the other branch's private block. Distribute the \(z^d\) value arbitrarily between them. Put \(m=d-2i>0\) and use \(\ell=z+\lambda x+\mu y\).

In the \(x\)-private block of degree \(i\), the restricted form is the centered binary Hessian for the degree-\(d-2\) functional \(a\mapsto\Phi_x(x^2a)\), at stage \(i-1\) and parameter \(z+\lambda x\). Thus for generic \(\lambda\) it has rank \(r_x\), equal to that functional's apolar rank in degree \(i-1\). Its kernel is the static subspace \(R_x\) of degree-\(i\) private vectors \(u\) such that \(\Phi_x(uxv)=0\) for all \(v\in K[x,z]_{d-i-1}\). Define \(r_y,R_y\) similarly. The private cross block is zero because \(xy=0\). The same static ranks \(r_x,r_y\) occur in the private/private block of \(C_i\) (left and right degrees \(i,d-i\)), since they are the same shifted binary catalecticants. Adding the one shared row and one shared column gives the absolute upper bound \(r_x+r_y+2\) for \(C_i\).

For \(u\in R_x\), its coupling to the shared vector \(z^i\) in \(H_i(\ell)\) is the constant \(\Phi_x(uz^{d-i})\): all terms involving \(x\) in \(\ell^m\) vanish because \(u\in R_x\), and all terms involving \(y\) vanish by \(xy=0\). The analogous fact holds for \(R_y\). If either constant functional on its radical is nonzero, the shared row/column adds exactly two to \(r_x+r_y\). This is the elementary symmetric bordered-matrix observation: after eliminating a nonsingular private block, a nonzero coupling of the remaining boundary vector to some radical direction gives a nonsingular 2-by-2 block and no larger increase is possible. This reaches the absolute catalecticant bound.

Otherwise every vector in \(R_x,R_y\) annihilates \(\Phi\) (it now pairs trivially also with the shared complementary monomial \(z^{d-i}\)); it also annihilates the corresponding binary branch functional. Quotient each private block by this static radical. On the chart \(\ell=z+\lambda x+\mu y\), each private block is generically nonsingular and their couplings to \(z^i\) depend on its own parameter alone. The remaining Schur scalar is
\[
 s_x(\lambda)+s_y(\mu),
\]
where \(s_x\) is the Schur scalar of the degree-\(i\) binary Hessian of \(\Phi_x\) after factoring its private radical, and similarly for \(y\). If this is not identically zero, \(H_i\) reaches rank \(r_x+r_y+1\), the maximum after factoring the known apolar radicals.

If the sum is identically zero, independence of the two variables forces constants \(s_x=C_x,\ s_y=C_y\) with \(C_x+C_y=0\). Let \(\epsilon_z\) be the degree-\(d\) binary functional that takes value one on \(z^d\) and zero on the other monomials. Modify each branch functional to \(\widetilde\Phi_x=\Phi_x-C_x\epsilon_z\) and \(\widetilde\Phi_y=\Phi_y-C_y\epsilon_z\). This leaves its private matrix and couplings unchanged and subtracts its constant from its shared diagonal entry (on the chart in question). Thus the generic binary \(i\)-Hessian of \(\widetilde\Phi_x\) has rank exactly \(r_x\); because the private radical was factored and no scalar remains, there is no other rank. Binary SLP implies that the degree-\(i\) catalecticant of \(\widetilde\Phi_x\) has rank \(r_x\). Its private input vectors already give rank \(r_x\) by restricting the targets to the complementary private block. Consequently the shared \(z^i\) input has image in the span of private images for that modified binary catalecticant. The same reasoning applies on the other branch. The modified private images are the original ones, and the two modifications in the shared input cancel since \(C_x+C_y=0\). Thus the original \(C_i\) has no independent shared input image and has rank at most \(r_x+r_y\). The original Hessian already achieves \(r_x+r_y\) on its private blocks. This finishes the rank-two case, including zero binary branch functionals.

## 3. A double line

Take \(Q=x^2\), and put \(T=K[y,z]\). The degree-\(j\) piece is \(T_j\oplus xT_{j-1}\). Define binary functionals \(\alpha(u)=\Phi(u)\) in degree \(d\), \(\beta(v)=\Phi(xv)\) in degree \(d-1\). If \(\beta=0\) this is the binary theorem. Otherwise let \(J=\operatorname{Ann}(\beta)=(g,h)\) be the binary complete intersection of generator degrees \(p\le q\), so \(p+q=d+1\).

Write \(\ell=L+t x\) for \(L\in T_1\) and \(m=d-2i>0\). The centered matrix consists of
\[
 \begin{pmatrix}
 [\alpha(uu' L^m)+mt\,\beta(uu'L^{m-1})] &
 [\beta(uv L^m)]\\
 [\beta(u'v' L^m)] & 0
 \end{pmatrix},\tag{1}
\]
where the top blocks use inputs \(u,u'\in T_i\) and the private \(x\)-inputs correspond to \(v,v'\in T_{i-1}\) (the below-diagonal block is the transpose of the above-diagonal block). By binary SLP, the cross block has generic rank \(h_\beta(i-1)\): it is the mixed Lefschetz pairing from \(\beta\)'s apolar degree \(i-1\) to the dual of its degree \(i\), and its Hilbert function is nondecreasing between these two degrees since \(i\le d/2\). Its radical on the \(T_i\) side contains \(J_i\).

For the rectangular catalecticant of \(\Phi\), the top-left pairing is \(\alpha(u v)\), the two off-diagonal blocks are complementary-degree \(\beta\)-pairings of ranks \(h_\beta(i)\), \(h_\beta(i-1)\), and the bottom-right block is zero. Their corresponding radicals on the non-\(x\) sides are \(J_i,J_{d-i}\). Gaussian elimination therefore gives
\[
 \operatorname{rank} C_i=
 h_\beta(i)+h_\beta(i-1)+
 \operatorname{rank}\left(C_\alpha\big|_{J_i\times J_{d-i}}\right).
 \tag{2}
\]
For clarity, this block elimination chooses complements paired perfectly across each of the two \(\beta\)-blocks, leaving their kernels. The top-left entries involving such complements can be eliminated using the off-diagonal pivots. The residual top-left pairing on the two kernels is exactly its original restriction, since the cross pairings vanish on those kernels. The same argument for (1) gives twice its cross-block rank plus the rank of its upper-left restriction to the cross-block radical on \(T_i\).

- If \(i\ge p\), then \(i<q\) and \(d-i\le d-p=q-1\). Hence \(h_\beta(i)=h_\beta(i-1)=p\); also \(J_i=gT_{i-p}\), \(J_{d-i}=gT_{d-i-p}\). The generic cross-block radical on \(T_i\) in (1) is exactly \(J_i\), by equal dimensions. The \(t\beta\) term vanishes on it. The remaining centered form on that radical is the binary Hessian of the functional \(a\mapsto\alpha(g^2a)\), of degree \(d-2p\), at stage \(i-p\) with parameter \(L\). Its generic rank, by binary SLP, equals the last term of (2). Choose \(L\) in the intersection of the relevant binary opens. Thus (1) reaches (2).
- If \(i<p\), then \(J_i=0\), \(h_\beta(i)=i+1\), \(h_\beta(i-1)=i\), and \(C_i\) has full rank \(2i+1\). The cross block in (1) has rank \(i\) and its radical on \(T_i\) is the line orthogonal to \(L T_{i-1}\) in the form \((u,u')\mapsto\beta(uu'L^{m-1})\). This form is nondegenerate for generic \(L\) by binary SLP at stage \(i\) (here \(m>0\), so \(2i\le d-1\), and no degree-\(i\) ann). Its restriction to \(L T_{i-1}\) is the binary centered form at stage \(i-1\) with exponent \(m+1\), also nondegenerate for generic \(L\). The orthogonal complement line is therefore nonisotropic. On this line, the upper-left block in (1) varies affinely with \(t\) with nonzero linear coefficient \(m\beta(uuL^{m-1})\) for any nonzero generator \(u\), since the characteristic is zero. Choose \(t\) avoiding its one vanishing value. This adds the final one rank to \(2i\) and reaches \(C_i\).

These cases establish the theorem for all possible ranks of \(Q\).

## Priority and scope

[Migliore–Zanello, The strength of the Weak Lefschetz Property, arXiv:0803.3413](https://arxiv.org/abs/0803.3413) already prove the **weak** Lefschetz property for all codimension-three Gorenstein ideals of initial degree two, i.e. the same algebra class in embedding dimension three. [Harima–Migliore–Nagel–Watanabe](https://arxiv.org/abs/math/0208201) give binary SLP and height-three complete-intersection WLP, and prior strong Lefschetz results cover split/special complete intersections, general examples and Sperner number at most six. The claim here is all powers for arbitrary members of the quadratic-annihilator class, including singular quadrics and arbitrary additional generators. A targeted first search found no identical SLP assertion, but this is not a certified novelty claim. The result makes no assertion if \(I_2=0\).