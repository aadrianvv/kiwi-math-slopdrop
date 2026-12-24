# Exact cubic generator maxima and minimum generic Hessian ranks in every cubic Gorenstein stratum

Work over a field of characteristic zero. Let \(M_r\) be the largest possible number \(\beta_{1,3}\) of minimal cubic generators of a graded Artinian Gorenstein ideal of Hilbert function \((1,r,r,1)\). Let \(K_r\) be the least possible generic Hessian rank of a concise cubic in \(r\) variables, equivalently the smallest generic rank of its apolar algebra's multiplication from degree 1 to 2. For \(r\ge2\) write uniquely
\[
 r=r_m+t,\qquad r_m=m+\binom{m+1}{2},\qquad 0\le t\le m+1,
 \qquad B_m=\binom{m+2}{3}.
\]
**Theorem.** In every such codimension,
\[
 M_r=B_m+\max\left\{t,\binom t2\right\},
 \qquad
 K_r=2m+
 \begin{cases}
 0,&t=0,\\
 1,&t=1,\\
 2,&t\ge2.
 \end{cases}
\]
For \(r=1\) the corresponding values are \(0,1\). The [companion](geramita-harima-shin-cubic-gorenstein-maximal-cubic-generators.md) proves in addition that for \(m\ge3,t=0\) the only \(M_r\)-maximizer over an algebraic closure is full Perazzo. Thus for infinitely many strata the candidate for a greatest **whole** Betti diagram is forced, but the existence of that greatest diagram (the full Geramita–Harima–Shin question) is not asserted.

**Scope and priority.** This is an exact all-codimension upgrade of the cubic-generator companion, extending its triangular-codimension result and replacing its intermediate estimates. The older source is [Peeva–Stillman (2009), Problem 6.1, p. 168](https://projecteuclid.org/journals/journal-of-commutative-algebra/volume-1/issue-1/Open-Problems-on-Syzygies-and-Hilbert-Functions/10.1216/JCA-2009-1-1-159.pdf#page=10). [Migliore–Nagel](https://arxiv.org/abs/math/0103197) and [Richert](https://doi.org/10.1080/00927872.2023.2301515) handle greatest diagrams under WLP. The full Perazzo Betti tables are already in [Miró-Roig–Pérez, Theorem 4.8](https://arxiv.org/pdf/2501.12303#page=12). The square-zero family lemma below is different from the general nilpotent-space maximal-dimension problem of [de Seguins Pazzis](https://doi.org/10.1016/j.laa.2018.11.033) and from the geometry of the individual square-zero symmetric matrix locus in [Devriendt–Friedman–Reinke–Sturmfels, §5](https://arxiv.org/abs/2401.03684). No exact literature match was found for the all-codimension extrema or the needed large-family lemma. This argument concerns ordinary commutative-algebra invariants of homogeneous cubics.

## 1. Two preliminary reductions

Work over an algebraic closure, which does not change the generic ranks or Betti numbers. Let \(T\) be the symmetric third-derivative form of a concise cubic \(F\), and choose a generic \(e\) such that \(H_e=T(e,\cdot,\cdot)\) has rank \(k\) and \(H_e(e,e)\ne0\). Put \(W=\ker H_e\). The companion's Schur-complement argument can be recalled as follows. On a complement to \(W\) containing \(e\), \(H_e\) has an invertible block \(A\). Write \(H_x\) in corresponding blocks \((A_x,B_x,B_x^{\mathsf T},C_x)\). Because \(H_e+tH_x\) has rank at most \(k\), its Schur coefficients give \(C_x=0\) and \(B_x^{\mathsf T}A^{-1}B_x=0\). Also \(B_x^{\mathsf T}e=0\) by symmetry of \(T\). The independent quadrics \(Q_w=\partial_wF,\ w\in W\), consequently depend only on coordinates in \(V_0=V/W\); their generic derivative rank is at most \(\lfloor(k-1)/2\rfloor\) because their derivative vectors, after multiplying by \(A^{-1}\), span a totally isotropic space orthogonal to the anisotropic vector \(e\). A quadratic system of generic derivative rank \(a\) has at most \(\binom{a+1}{2}\) independent members: restrict to an \(a\)-plane with dominant image, obtained by using the radial derivative and completing it to maximal derivative rank at a generic point with nonzero image. Thus
\[
 r-k\le \binom{\lfloor(k-1)/2\rfloor+1}{2}.                    \tag{2}
\]
In particular \(k\ge2m\) at \(r_m\), and \(k\ge2m+1\) above it until the next \(r_m\).

Second, put \(P=I_2^\perp=\{\partial_vF:v\in V\}\) and \(D=(S_1I_2)^\perp\). Then \(D\) consists of all cubics whose first derivatives lie in \(P\), and \(\beta_{1,3}=\dim D-1\). For \(G\in D\) write \(\partial_vG=\partial_{A_Gv}F\), where \(A_G\) is uniquely determined by conciseness. Symmetry gives
\[
 T(A_Gv,u,w)=T(v,A_Gu,w)=T(v,u,A_Gw).
\]
Put \(E=\{A_Ge:G\in D\}\) and \(c=r-\dim E\). For \(v\in W\), \(u=A_Ge\in E\) and all \(w\), \(T(v,u,w)=T(v,e,A_Gw)=0\). Thus the \(s=r-k\) independent quadrics \(Q_v\) depend on at most \(c\) variables, so \(s\le\binom{c+1}{2}\). Define \(c(s)=\min\{j\ge0:s\le\binom{j+1}{2}\}\). On the other hand, \(\ker(\partial_e:P\to V^*)\) has dimension \(s\), and the derivatives of every cubic in \(D\cap\ker\partial_e\) lie in that space. Macaulay's theorem bounds this kernel by \(s^{\langle2\rangle}\), the degree-two growth bound, while \(\dim\partial_eD=\dim E\). Therefore
\[
 \beta_{1,3}\le s^{\langle2\rangle}+r-c(s)-1.                  \tag{3}
\]
The right-hand side is nondecreasing in \(s\): the binomial-expansion growth bound increases by at least one with each unit increase, whereas \(c(s)\) increases by at most one.

## 2. A large square-zero family has common isotropic image

Let \(L\) carry a nondegenerate symmetric form and have dimension \(2h\) or \(2h+1\). Suppose \(\mathcal A\) is a linear space of self-adjoint operators with every operator squaring to zero. If \(\dim\mathcal A>\binom h2\), then the images of all operators lie in a fixed maximal isotropic \(h\)-plane.

Indeed any two operators anticommute. For every \(x\), \(\mathcal A x\) is totally isotropic, and the space of quadrics \(x\mapsto\langle Ax,x\rangle\) for \(A\in\mathcal A\) has derivative rank \(\dim\mathcal A x\). The preceding quadratic bound forces this rank to be \(h\) generically. Choose such an \(x\) with \(\langle x,x\rangle\ne0\) and with at least one \(\langle Ax,x\rangle\ne0\), and put \(U=\mathcal A x\), \(U_0=U\cap x^\perp\) of dimension \(h-1\). The kernel \(\mathcal K\) of evaluation at \(x\) has dimension at least \(\binom{h-1}{2}\); it annihilates \(U\) by anticommutation. Its images are inside \(U^\perp\) by self-adjointness, and are totally isotropic since the operators square to zero. In even dimension \(U^\perp=U\), and in odd dimension \(U^\perp/U\) is an anisotropic line; either way the images lie in \(U\). Since the operators annihilate \(x\), their images in fact lie in \(U_0\).

Let \(J\) be the span of their images. Then \(\mathcal K\) embeds in \(\operatorname{Sym}^2 J\) using the form, and every member of \(\mathcal A\) preserves \(J\) by anticommutation. The lower bound on \(\dim\mathcal K\) implies either \(J=U_0\), or \(\dim J=h-2\) and \(\mathcal K=\operatorname{Sym}^2 J\). (When \(h=1\), only \(J=U_0=0\) is used.) In the latter case every \(A\in\mathcal A\) annihilates \(J\), by anticommuting with the operators corresponding to all rank-one squares in \(\operatorname{Sym}^2J\). In the former, let \(P_A=A|_J\). It squares to zero and satisfies \(P_A Q+Q P_A^{\mathsf T}=0\) for all symmetric matrices \(Q\) representing \(\mathcal K\) on \(J\). If its rank is one, writing \(P_A=u\varphi\) shows \(\varphi Q=0\) for all \(Q\), impossible because their images span \(J\). If its rank is \(p\ge2\), choose ordinary Jordan coordinates \(J=\operatorname{im}P_A\oplus L'\oplus L''\) with \(P_A:L''\to\operatorname{im}P_A\) the identity. The equation imposes zero last-last and last-middle blocks of \(Q\), and skew-symmetry of its first-last block. The independent constraints number
\[
 p(p+1)+p(\dim J-2p)=p(\dim J-p+1)>\dim J .
\]
This violates \(\dim\mathcal K\ge\binom{h-1}{2}=\binom{\dim J+1}{2}-\dim J\). Hence \(P_A=0\) and all \(A\) annihilate \(J\) in both cases.

On \(J^\perp/J\) the induced family has ambient dimension two or three if \(\dim J=h-1\), and four or five if \(\dim J=h-2\). In dimensions two and three any square-zero self-adjoint family has common isotropic image, as each rank is at most one and two independent rank-one symmetric forms have a rank-two linear combination. In dimensions four and five, if some member has rank two, let its image be the first isotropic two-plane in a Witt splitting, so its only nonzero block from the last two-plane is the identity. Anticommuting with it makes every other member block-upper-triangular, with a square-zero skew \(2\times2\) block on the first plane, hence zero. Its middle block (of dimension zero or one) also vanishes by squaring; the square's first-last block then forces the remaining first-middle block to vanish (a nonzero single column times its adjoint is nonzero). Therefore every image is in the first two-plane. If there is no rank-two member the preceding rank-one argument suffices.

The induced images span the maximal isotropic \(U/J\) in this low-dimensional quotient: \(x\in J^\perp\), so their images on \(x+J\) already span \(U/J\), and all images are in one common isotropic subspace. Moreover a generic quotient operator \(G\) has image \(U/J\), since a symmetric family on a space of dimension one or two whose images span that space has a full-rank member. Lift to a Witt splitting with first block \(J\), middle \(J^\perp/J\), and last block dual to \(J\). An operator annihilating \(J\) has form
\[
 \begin{pmatrix}0&C&D_0\\0&G&C^\ast\\0&0&0\end{pmatrix}.
\]
Its square gives \(CG=0\), so \(\operatorname{im}C^\ast\subseteq(U/J)^\perp\), and \(CC^\ast=0\), so \(\operatorname{im}C^\ast\) is isotropic. It is consequently contained in \(U/J\) also in the odd case, because the residual quotient there is anisotropic one-dimensional. Thus the original operator has image inside \(U\) on a dense set of the family, and therefore on all of it. This proves the lemma.

## 3. Exact generic Hessian minimum

For the kernel quadrics of §1, the matrices \(A^{-1}\partial^2Q_w\) are self-adjoint and square-zero on \(V_0\) with form \(A\); they kill \(e\) and restrict to the nondegenerate \(e^\perp\) of dimension \(k-1\). To check the square-zero assertion directly, the gradient of \(Q_w\) at \(x\) is the corresponding column \(B_xw\) up to a common nonzero convention factor; its associated \(A^{-1}\)-vector is isotropic at every \(x\) by the Schur identity. The linear map \(A^{-1}\partial^2Q_w\) therefore has totally isotropic image by polarization, and self-adjointness makes its square zero. This also applies to every linear combination, because it again comes from a \(w\in W\). Restriction to \(e^\perp\) is injective on the family, since each operator kills \(e\).

For \(t\ge2\), suppose \(k=2m+1\). Then \(e^\perp\) has dimension \(2m\), and this family has dimension \(r-k=\binom m2+t-1>\binom m2\). Its common isotropic range proves that all the kernel quadrics depend on \(m\) linear forms \(u\); their derivatives have rank exactly \(m\), by their dimension and the quadratic bound. Write the cubic as \(\sum X_i Q_i(u)+G(u,z)\) where \(z\) has \(m+1\) coordinates. Eliminating the paired \(X,u\)-blocks, as in the companion, gives Hessian rank \(2m+\operatorname{rank}G_{zz}\). Thus the linear family \(G_{zz}\) has rank at most one, so it is supported on one fixed \(z\)-coordinate \(v\). In the remaining \(m\) \(z\)-coordinates \(Y\), \(G\) is linear with coefficients quadratic in \(u\) alone. Conciseness forces those \(m\) quadrics to be independent modulo \(\operatorname{span}(Q_i)\); but this quotient has dimension \(\binom{m+1}2-(r-k)=m-t+1<m\). The contradiction proves \(k\ge2m+2\).

Full Perazzo attains \(2m\) at \(t=0\). Appending one independent cube attains \(2m+1\) at \(t=1\). For \(t\ge2\), the partial Perazzo form with all coefficient quadrics \(u_i u_j\) on \(m\) base variables \(u\), plus \(zu_i\) for \(1\le i\le t-1\), attains \(2m+2\): these quadrics have generic derivative rank \(m+1\), because the \(u\)-quadrics give rank \(m\) and one marked \(zu_i\) gives a nonzero \(z\)-derivative. The form is concise for the same reason. The paired Hessian block therefore contributes exactly \(2(m+1)\).

## 4. All Betti maxima

At \(t=0\) the companion establishes the result and the stronger uniqueness statement. For \(t=1,2\), the Hessian minimum gives \(s=r-k\le\binom m2\). By monotonicity in (3) and \(c(\binom m2)=m-1\),
\[
 \beta_{1,3}\le \binom{m+1}{3}+r-(m-1)-1=B_m+t .
\]
Append \(t\) independent pure cubes to full Perazzo to attain this: the prolongation contains all the old base-variable cubics and those \(t\) pure cubes, as well as a copy of the full Perazzo form itself. This also gives \(M_r=r-1\) for \(r=2,3,4\) (use \(m=1\), for which the full Perazzo form \(Xu^2\) has prolongation \(\operatorname{span}(Xu^2,u^3)\)).

Let \(t\ge3\). If \(k\ge2m+3\), then \(s\le\binom m2+t-3\). The degree-two Macaulay growth at that endpoint is \(\binom{m+1}{3}+\binom{t-2}{2}\), and \(c(s)\) there is \(m-1\) for \(t=3\) and \(m\) otherwise. Inserting in (3) gives an upper bound at most \(B_m+\binom t2\) (strict if \(t\ge4\)).

It remains to treat \(k=2m+2,t\ge3\). The same square-zero lemma now applies on the \((2m+1)\)-dimensional \(e^\perp\) because \(r-k=\binom m2+t-2>\binom m2\). As in §3 the kernel quadrics depend on \(m\) variables \(u\) and give generic derivative rank \(m\), and \(F=\sum X_iQ_i(u)+G(u,z)\). The \(m+2\) complementary variables \(z\) have a linear Hessian family \(G_{zz}\) of rank at most two. The elementary rank-two symmetric-family lemma from the companion shows either support in two fixed variables or a common linear factor. The supported case is impossible: in the \(m\) unused \(z\)-variables, \(G\) is linear with coefficient quadrics in \(u\) whose classes would have to be independent modulo the \(Q_i\), and the quotient dimension \(m-t+2\) is smaller than \(m\). Thus, writing the common factor as one extra base variable, \(F\) is a partial Perazzo form
\[
 F=\sum_{\alpha=1}^q X_\alpha q_\alpha(y)+g(y),
 \qquad n=|y|=m+1,\qquad q=r-n=\binom n2+t-1,
\]
with independent coefficient quadrics \(Q=\operatorname{span}(q_\alpha)\). Their derivative system in the \(y\)-variables has no common annihilating direction: the original \(Q_i(u)\) have none on the \(u\)-coordinates. Among the \(m+1\) linear coefficients introduced by the common-factor form, some must depend on the new base variable; otherwise their classes would have to be independent in the \((m-t+2)\)-dimensional space of \(u\)-quadrics modulo the original \(Q_i\), by conciseness. Such a partial Perazzo form has \(\beta_{1,3}=\dim Q^{(1)}\), where \(Q^{(1)}\) denotes the space of base cubics with all first derivatives in \(Q\). Here is an explicit verification of the only possible obstruction to that identity.

Every cubic in \(D\) is linear in \(X\) plus a base cubic (a term of \(X\)-degree at least two would create an \(X\)-quadratic component in some first derivative, whereas \(P\) has none). For its mixed part \(\sum X_\alpha p_\alpha(y)\), the derivatives satisfy \(\nabla p_\alpha=A\nabla q_\alpha\) for one matrix \(A\), because the mixed parts of the \(n\) \(y\)-derivatives of \(F\) are independent. Symmetry of second derivatives gives \(A H=H A^{\mathsf T}\) for the Hessian \(H\) of every form in \(Q\). For a nonscalar \(A\), the space of symmetric solutions \(H\) to this equation has dimension at most \(\binom n2+1\): in Jordan coordinates different eigenvalues give zero off-diagonal blocks, same-eigenvalue blocks of lengths \(p,p'\) contribute at most \(\min(p,p')\) parameters, and a symmetric diagonal block of size \(p\) contributes at most \(p\). These bounds are the usual intertwining equation for two Jordan blocks (upper-shift recurrence makes entries constant on anti-diagonals and fixes the vanishing boundary). Summing within eigenvalue classes gives \(\sum_{\lambda,j}\binom{c_{\lambda,j}+1}{2}\), with \(c_{\lambda,j}\) the number of blocks of length at least \(j\); their sum is \(n\) and at least two are positive unless \(A\) is scalar. The displayed sum is then at most \(\binom n2+1\). Since \(q>\binom n2+1\), \(A\) must be scalar. Subtracting the same multiple of \(F\) leaves a base cubic with all derivatives in \(Q=P\cap k[y]_2\). This proves \(D=kF\oplus Q^{(1)}\), as claimed.

Macaulay now gives
\[
 \beta_{1,3}=\dim Q^{(1)}\le q^{\langle2\rangle}
   =\binom{m+2}{3}+\binom t2.
\]
Use the monomial partial Perazzo form of §3 to attain it: the base-variable prolongation contains all cubics in \(u\) and all \(zu_i u_j\) with \(1\le i\le j\le t-1\), an independent family of exactly that size. This completes the exact computation for every \(r\).
