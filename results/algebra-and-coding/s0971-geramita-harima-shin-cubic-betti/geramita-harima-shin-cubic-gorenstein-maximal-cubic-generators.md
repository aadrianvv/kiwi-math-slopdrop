# Maximal cubic generators in a cubic Gorenstein Hilbert stratum

Let \(M_r\) be the largest possible number \(\beta_{1,3}\) of minimal cubic generators of an Artinian Gorenstein ideal of Hilbert function \((1,r,r,1)\) over a field of characteristic zero; Betti indexing is for the quotient. Write
\[
r_m=m+\binom{m+1}{2},\qquad B_m=\binom{m+2}{3}.
\]
**Theorem.** For every \(m\ge2\), \(M_{r_m}=B_m\). For \(m\ge3\), equality holds only for the full Perazzo cubic, up to a change of variables over an algebraic closure. At these codimensions the smallest generic Hessian rank of a concise cubic is \(2m\), attained exactly by the full Perazzo class (also at \(m=2\)). More generally, if \(r=r_m+t\) with \(1\le t\le m+1\), then
\[
B_m+\binom t2\ \le M_r\ \le B_m+\binom t2+m+t-1.              \tag{1}
\]
In particular, with \(\theta=t/m\) and \(0\le t\le m+1\), this determines the second-order term uniformly:
\[
 M_r=\frac{\sqrt2}{3}r^{3/2}
          -\left(\frac12+\theta-\theta^2\right)r+O(\sqrt r).
\]
The full Perazzo cubic on \(r_m\) variables is \(F=\sum_{1\le i\le j\le m}X_{ij}u_i u_j\).

**Scope and priority.** [Peeva–Stillman (2009), Problem 6.1, p. 168](https://projecteuclid.org/journals/journal-of-commutative-algebra/volume-1/issue-1/Open-Problems-on-Syzygies-and-Hilbert-Functions/10.1216/JCA-2009-1-1-159.pdf#page=10) records Geramita–Harima–Shin's question whether each Gorenstein Artinian Hilbert stratum has a greatest graded Betti diagram; the WLP-qualified problem is treated by [Migliore–Nagel](https://arxiv.org/abs/math/0103197) and, for the precise Artinian statement, [Richert (2024)](https://doi.org/10.1080/00927872.2023.2301515). We determine one global Betti entry and its unique maximizer for infinitely many strata, without WLP, not the greatest-element problem itself. In particular any greatest diagram at \(r_m\), \(m\ge3\), must be that of full Perazzo. The full Perazzo examples are classical and their entire Betti diagrams are already computed by [Miró-Roig–Pérez, Theorem 4.8](https://arxiv.org/pdf/2501.12303#page=12). The \(m=2\) Hessian equality class is part of the classical classification of concise cubic threefolds with zero Hessian determinant; see [Gondim–Russo](https://arxiv.org/abs/1312.1618) and [the account in §6 of *A theorem of Gordan and Noether via Gorenstein rings*](https://doi.org/10.1007/s00029-023-00882-7). The new assertions are the universal bound and equality classification at the infinite sequence of codimensions, and the uniform interval estimate (1). A targeted search did not find these exact assertions. The higher-dimensional classification here concerns extremal generic Hessian rank, not all forms with zero Hessian determinant.

## 1. Bounding generic Hessian rank

All claims may be proved after base extension to an algebraic closure: Hilbert function, generic ranks, and Betti numbers are unchanged. Write \(V\) for the \(r\)-dimensional space of directional derivatives, let \(F\) be a concise cubic (no nonzero first derivative vanishes), and write \(T\) for its symmetric third-derivative tensor. The Hessian at \(x\in V\) is the bilinear form \(H_x=T(x,\cdot,\cdot)\). Choose \(e\) generically so that \(H_e\) has maximal rank \(k\) and \(T(e,e,e)=6F(e)\ne0\). Put \(W=\ker H_e\) and choose a complement \(V_0\) containing \(e\). Relative to these spaces write
\[
H_e=\begin{pmatrix}A&0\\0&0\end{pmatrix},
\qquad H_x=\begin{pmatrix}A_x&B_x\\B_x^{\mathsf T}&C_x\end{pmatrix}.
\]
The Schur complement of \(A+tA_x\) in \(H_e+tH_x\) vanishes identically since the rank cannot exceed \(k\). The coefficients of \(t\) and \(t^2\) give \(C_x=0\) and \(B_x^{\mathsf T}A^{-1}B_x=0\) for every \(x\). By symmetry of \(T\), \(B_x^{\mathsf T}e=0\), since \(W=\ker H_e\). Thus the columns of \(A^{-1}B_x\) span a totally isotropic subspace of the nondegenerate \((k-1)\)-dimensional space \(e^{\perp_A}\): the loss of this one dimension uses \(H_e(e,e)\ne0\). It follows that
\[
\operatorname{rank} B_x\le d:=\left\lfloor(k-1)/2\right\rfloor.
\]
The derivatives \(Q_w=\partial_w F\), \(w\in W\), are linearly independent as a system of dimension \(r-k\) by conciseness, and depend only on the \(V_0\)-coordinates since \(C_x=0\) for all \(x\). The associated quadratic map has Jacobian of generic rank at most \(d\), by the bound on \(B_x\).

For clarity, a linearly independent quadratic system of generic Jacobian rank \(s\) has dimension at most \(\binom{s+1}{2}\). In characteristic zero the image closure has dimension \(s\). Choose a generic point \(v\) with nonzero image and maximal derivative rank. Its radial derivative is twice its nonzero image, so one can complete \(v\) to \(s\) vectors whose derivatives are independent; their span is a linear \(s\)-plane through \(v\). The restricted image has dimension \(s\) and is dense in the same irreducible image closure. Hence the restrictions of the quadrics to that plane remain independent. Apply this to \(Q_w\) to obtain the universal inequality
\[
 r-k\ \le\ \binom{\lfloor(k-1)/2\rfloor+1}{2}.                 \tag{2}
\]
At \(r=r_m\), the right-hand side plus \(k\) at \(k=2m-1\) equals \(r_m-1\), and is monotone in \(k\), so \(k\ge2m\). For \(r>r_m\), \(k\ge2m+1\).

## 2. Equality in the Hessian bound at \(r_m\)

Suppose \(r=r_m\) and \(k=2m\). Then \(d=m-1\) and all the inequalities in the quadratic-map argument are equalities: \(\dim Q=\binom{d+1}{2}\), the image dimension is \(d\), and on the chosen \(d\)-plane its restriction is the full quadratic system. In fact \(Q\) consists of all quadrics in \(d\) independent linear forms on \(V_0\). For \(d\ge2\), normalize a basis to \(Q_{ij}|_{V'}=u_i u_j\) on the chosen plane \(V'\). The image closure of \((Q_{ij})\) is exactly the symmetric rank-one cone (its restriction to \(V'\) already has this image, up to closure, of dimension \(d\)). The nonzero polynomials \(Q_{ij}\) have no nonconstant common factor: any homogeneous factor would restrict to a nonzero common factor of all \(u_i u_j\). Therefore the identities \(Q_{ij}^2=Q_{ii}Q_{jj}\) force every \(Q_{ii}\) to be a square of a linear form times a constant. Indeed for any irreducible factor, all diagonal valuations have the same parity; if odd, every matrix entry would have that factor. Normalize the resulting linear forms \(\ell_i\) so \(\ell_i|_{V'}=u_i\). The same identities and restriction give \(Q_{ij}=\ell_i\ell_j\). If \(d=1\), \(W\) has one dimension. The gradient of its single quadric has linear image totally isotropic in \(e^{\perp_A}\) of dimension three (each image vector is isotropic, and linearity gives pairwise orthogonality by polarization). Thus the quadric has rank one and is a square. This proves the assertion also in that case.

Use \(u=(u_1,\ldots,u_{m-1})\) for these independent forms, \(z\) for the remaining \(m+1\) coordinates of \(V_0\), and \(X\) for the \(W\)-coordinates. With a linear change of \(X\), we have
\[
 F=\sum_{|\alpha|=2} X_\alpha u^\alpha+G(u,z).
\]
At generic \(u\) the Hessian block between \(X\) and \(u\) has full column rank \(m-1\), since it is the derivative of all \(u\)-quadrics. There are zero blocks between \(X\) and \(z\) and within \(X\). Eliminate the paired \(X,u\) blocks (the remaining \(X\)-directions are zero): the rank is \(2(m-1)+\operatorname{rank} G_{zz}\). More explicitly one can use \(m-1\) independent \(X\)-rows to make the mixed block an identity, eliminate the entire \(u\)-block and \(u,z\)-coupling using these rows and their transposed columns, leaving the \(z,z\)-block unchanged. Consequently the linear family \(G_{zz}(u,z)\) consists of symmetric forms of rank at most two.

An elementary fact about such a family of quadratic forms: either all forms are supported on two fixed linear coordinates or they have a common linear factor. If there is no rank-two member, two independent squares would already give one; so the first case holds. Otherwise choose a rank-two member \(2xy\) and write another member as \(ax^2+2bxy+cy^2+2x\,U^{\mathsf T}v+2y\,D^{\mathsf T}v+v^{\mathsf T}Cv\). The first two Schur coefficients, using the \(x,y\) block of \(2xy\), give \(C=0\) and \(UD^{\mathsf T}+DU^{\mathsf T}=0\). The latter implies \(U=0\) or \(D=0\). Since the family is linear it lies entirely in one of these two subspaces. If all cross terms vanish, the first case holds. Otherwise, say \(D=0\) always and \(U\ne0\) on a dense subset, the \((1,1)\)-entry of the inverse \(x,y\) block of \(2xy+tq\) is \(tc/\det\). Vanishing of the Schur complement forces \(c=0\) on that subset and hence everywhere, so all members are divisible by \(x\).

Apply this fact in the \(z\)-coordinates. The first case would make \(G\) linear in the other \(m-1\) \(z\)-variables, with coefficients depending quadratically on \(u\) only; this follows from zero second derivatives involving those variables and any \(z\)-variable. Absorb those coefficients into the \(X_\alpha\), contradicting conciseness. In the second case write \(z=(t,Y_1,\ldots,Y_m)\) with the common factor \(t\), and obtain
\[
 G(u,t,Y)=\sum_{j=1}^m Y_jh_j(u,t)+g(u,t).
\]
The \(h_j\) are independent modulo quadrics in \(u\), since a relation there would give a direction in \(X,Y\) whose derivative of \(F\) is zero. The quotient has dimension \(m\) with basis \(t^2,tu_1,\ldots,tu_{m-1}\), so all those quadrics occur after a coordinate change, together with all \(u\)-quadrics. Finally absorb \(g\) by linear shifts of the \(X,Y\) by forms in \(u,t\) (their coefficient quadrics form the full quadratic space). This is exactly full Perazzo. Conversely its mixed Hessian block has rank \(m\) at generic \(u,t\), giving generic Hessian rank \(2m\).

## 3. The global Betti bound and the maximizers

Let \(S=\operatorname{Sym}(V)\) act by differentiation, \(I=\operatorname{Ann}(F)\), \(P=I_2^\perp=\{\partial_vF:v\in V\}\), and \(D=(S_1I_2)^\perp\). Then \(D\) is exactly the space of cubics whose first derivatives all lie in \(P\), and
\[
 \beta_{1,3}(S/I)=\dim D-1
\]
since \(I_3^\perp\) is the line of \(F\). For \(e\) with Hessian rank \(k\), the kernel of \(\partial_e\) on \(P\) has dimension \(r-k\); its elements are quadrics in the hyperplane of forms annihilated by \(\partial_e\). All derivatives of \(G\in D\cap\ker\partial_e\) lie in this subspace. By Macaulay's growth theorem its first prolongation has dimension at most \((r-k)^{\langle2\rangle}\): take the quotient by the degree-two annihilator of that subspace in the polynomial algebra on the hyperplane. Therefore
\[
 \beta_{1,3}\le (r-k)^{\langle2\rangle}+\dim(\partial_e D)-1
              \le (r-k)^{\langle2\rangle}+r-1.                \tag{3}
\]
If \(k<r\) the second bound is strict. Indeed each \(G\in D\) defines a unique linear map \(A_G\) with \(\partial_v G=\partial_{A_Gv}F\) by conciseness. Symmetry of third derivatives gives \(T(A_Gv,w,z)=T(v,A_Gw,z)=T(v,w,A_Gz)\). If \(\partial_e D=P\), every vector is \(A_G e\) for some \(G\). A vector \(v\in\ker H_e\) would then satisfy \(T(v,A_Ge,w)=T(v,e,A_Gw)=0\) for all \(G,w\), contradicting conciseness unless \(v=0\).

For \(r=r_m\) and \(k\ge2m+1\), \(r-k\le\binom m2-1\), and
\[
\left(\binom m2-1\right)^{\langle2\rangle}
     =\binom{m+1}{3}-(m-1).
\]
This follows from the degree-two binomial expansion \(\binom{m-1}{2}+(m-2)\), with value zero for \(m=2\). Thus (3) gives exactly \(\beta_{1,3}\le B_m\), strictly for \(m\ge3\): use the strictness just proved if \(k<r\), and \(\beta_{1,3}\le r-1<B_m\) if \(k=r\). If \(k=2m\) we are in §2's full Perazzo class.

For this class, \(P\) is the direct sum of all \(u\)-quadrics and the span of the \(m\) mixed derivatives \(\partial_{u_i}F\). Any cubic in \(D\) has no monomial of \(X\)-degree two or three, by taking first derivatives (the corresponding \(X\)-quadratic components are not in \(P\)). Write it as \(G_0(u)+\sum X_\alpha g_\alpha(u)\). The derivatives in \(u\) give
\(\partial_i g_\alpha=\sum_j A_{ij}\partial_j u^\alpha\) for a single matrix \(A\). Equality of mixed differentiation means \(A B\) is symmetric for every symmetric Hessian matrix \(B\) of a quadratic. Taking \(B\) the identity and then arbitrary diagonal and symmetric matrices shows \(A\) is scalar. Thus \(D=\Bbbk F\oplus \Bbbk[u]_3\) and \(\beta_{1,3}=B_m\). Together with (3) this proves the exact maximum and its asserted equality class. In particular for \(m\ge3\) the maximal possible cubic-generator count is strictly larger than it can be with WLP (which has \(k=r\)).

## 4. The intermediate codimensions

For \(r=r_m+t\), \(1\le t\le m+1\), equation (2) forces \(k\ge2m+1\). Hence \(r-k\le\binom m2+t-1\) and its Macaulay growth is at most \(\binom{m+1}{3}+\binom t2\); at \(t=m+1\) this is the single-binomial case with the same value. Inserting in (3) gives the upper bound in (1).

For \(2\le t\le m+1\) use the partial Perazzo cubic with \(m+1\) base variables \(u,z\), one \(X\)-variable for each \(u\)-quadric and one \(Y_i\) for each monomial \(zu_i,\ 1\le i\le t-1\):
\[
 F=\sum_{|\alpha|=2}X_\alpha u^\alpha +\sum_{i=1}^{t-1}Y_i z u_i .
\]
It is concise: the \(X,Y\) derivatives are independent base quadrics, while in a vanishing directional derivative involving \(u,z\), the terms containing the \(X\)'s first force all \(u\)-directions to vanish, then the \(Y\)-terms force the \(z\)-direction to vanish. Consequently its Hilbert vector is \((1,r,r,1)\). The prolongation includes all cubics in \(u\) and all \(z u_i u_j\) with \(1\le i\le j\le t-1\), as well as \(F\) itself independent of them. This gives the lower bound. For \(t=1\), append an independent pure cube \(z^3\) to full Perazzo, which retains at least the claimed bound. Expanding \(m=\sqrt{2r}-3/2-\theta+O(r^{-1/2})\) gives the stated uniform second term.
