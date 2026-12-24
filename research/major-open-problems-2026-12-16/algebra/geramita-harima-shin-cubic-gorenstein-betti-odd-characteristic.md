# Greatest cubic Gorenstein Betti diagrams in every odd characteristic

The greatest graded Betti diagram of Hilbert function \((1,r,r,1)\) in the [socle-three Geramita–Harima–Shin theorem](geramita-harima-shin-cubic-gorenstein-greatest-betti-diagrams.md) has precisely the same formula, and the same tensor-support witnesses, over **every field of odd characteristic**, including characteristic \(3\). This only concerns socle three. There is no claim in characteristic \(2\), and no extension of the separate uniqueness classification is needed.

## 1. Divided-power and restriction conventions

Work with a divided-power inverse-system cubic \(F=\sum_{|\alpha|=3} f_\alpha X^{[\alpha]}\), so \((x_i\circ X^{[\alpha]})=X^{[\alpha-e_i]}\) if \(\alpha_i>0\), and zero otherwise. Equivalently, use the symmetric trilinear tensor \(T(v,w,z)=(vwz)\circ F\). The coefficients \(f_\alpha\) are the values of \(T\) on the corresponding basis triples, without factorials. The algebra is concise exactly when \(v\mapsto T(v,-,-)\) is injective. For a witness \(\sum X_\alpha q_\alpha(Y)\), specify \(T(X_\alpha,u,v)=q_\alpha(u,v)\) for \(u,v\) in the base directions, symmetric in its slots, with all other triples zero. Independent coefficient quadrics can be normalized by scaling their individual \(X_\alpha\). For the independent cube in the \(t=1\) case use \(z^{[3]}\), i.e. \(T(z,z,z)=1\) and zero mixed values. In particular that rank-one summand does **not** disappear in characteristic \(3\).

All generic rank arguments can be made over an algebraic closure without changing ranks or Betti numbers. The following purely linear quadratic-system bound avoids any positive-characteristic separability issue. Let \(\mathcal Q\) be a space of symmetric bilinear forms on \(V\), and let \(a\) be the generic rank of evaluation \(A\mapsto A x\in V^*\). If \(\mathcal Q\ne0\), choose a generic \(x\) with \(E=\mathcal Qx\) of dimension \(a\) and \(x\notin E^\perp\); the latter is possible because some \(A(x,x)\) is not identically zero when \(2\ne0\). Choose \(A_1x,\dots,A_ax\) a basis of \(E\). If \(Bx=0\) for \(B\in\mathcal Q\), the rank bound gives
\[
  (A_1x+uA_1y)\wedge\cdots\wedge(A_ax+uA_ay)\wedge uBy=0
\]
for every \(y\) as a polynomial in \(u\). Its linear coefficient gives \(By\in E\); by symmetry such \(B\) vanishes on \(E^\perp\) in both slots. Choose an \(a\)-plane \(U\) containing \(x\) and complementary to \(E^\perp\). If \(A|_{U\times U}=0\), then \(Ax\in E\) annihilates \(U\), hence \(Ax=0\); the preceding support property now forces \(A=0\). Therefore restriction to \(U\) is injective and
\[
   \dim\mathcal Q\le \binom{a+1}{2}.                                      \tag{A}
\]
The empty system is trivial. Here \(E^\perp\) denotes the annihilator of \(E\) in \(V\), with no choice of form on \(V\).

## 2. Hessian minimum, including the isotropic case

In characteristic \(3\) one cannot demand \(T(e,e,e)\ne0\). Instead take \(e\) generic with \(H_e=T(e,-,-)\) of generic rank \(k'\) and \(T(e,e,-)\ne0\); the latter holds generically by polarization since \(2\ne0\) and \(T\ne0\). Put \(W=\ker H_e\). The Schur expansion in a complement \(V_0\) to \(W\) has exactly the same two initial coefficients as in §§1–3 of the [Hessian companion](geramita-harima-shin-cubic-gorenstein-all-codimensions.md): if its invertible symmetric block is \(A\) and \(H_x\) has cross block \(B_x\) and \(WW\) block \(C_x\), they give \(C_x=0\) and \(B_x^{\mathsf T}A^{-1}B_x=0\). Thus the \(s'=r-k'\) independent forms \(Q_w=T(w,-,-)\), \(w\in W\), live on \(V_0\). Their evaluations at any \(x\) are totally isotropic for \(A^{-1}\), so (A) gives
\[
  r-k'\le \binom{\lfloor k'/2\rfloor+1}{2}.                               \tag{B}
\]
Moreover the linear family \(A^{-1}Q_w\) consists of self-adjoint square-zero operators on all \(k'\) dimensions of \(V_0\) with form \(A\): for each \(w\) the image vectors at \(x\) are isotropic by the same identity, and polarization makes the image totally isotropic, implying the square vanishes. We do **not** restrict to \(e^\perp\). The large-family lemma of the Hessian companion (§2) is valid over an algebraically closed field with \(2\ne0\): its quadratic dimension step is (A), and its other ingredients are anticommutation, self-adjoint Witt blocks, and the ranks of square-zero skew blocks of size at most two. None uses division by \(3\). It places every image in a single maximal isotropic \(m\)-plane once the family dimension exceeds \(\binom m2\) in ambient dimension \(2m\) or \(2m+1\).

Write \(r=m+\binom{m+1}{2}+t\) as before. By (B), \(k'\ge2m\): at \(k'=2m-1\) even the upper bound on \(r\) is \(2m-1+\binom m2=r_m-1\). If \(t\ge1\) and \(k'=2m\), or if \(t\ge2\) and \(k'=2m+1\), then \(s'>\binom m2\). The large-family lemma makes the kernel quadrics depend on a common set of \(m\) base coordinates \(u\); their generic evaluation rank is exactly \(m\) by (A). Write the tensor in inverse-system form
\[
 F=\sum_i X_i Q_i(u)+G(u,z)
\]
where the \(X_i\) correspond to \(W\) and the residual number of \(z\) coordinates is \(k'-m\). The Hessian in the \(X,u,z\) blocks has the form
\[
 \begin{pmatrix}0&D&0\\D^{\mathsf T}&H_{uu}&H_{uz}\\0&H_{zu}&H_{zz}\end{pmatrix}
\]
with \(D\) of generic full column rank \(m\). Separate the null \(X\) coordinates and pair each \(u\) with one \(X\) pivot to see that this rank is \(2m+\operatorname{rank}H_{zz}\).

At \(k'=2m\), the \(zz\)-block is zero for every evaluation. Therefore the derivatives in all \(m\) residual \(z\) directions are quadrics in \(u\) alone. Conciseness makes them independent modulo the \(s'\) kernel quadrics, but the available dimension \(\binom{m+1}2-s'=m-t\) is too small (if negative, already impossible). At \(k'=2m+1\) the linear family of \(zz\)-blocks has rank at most one. A symmetric rank-at-most-one linear family either vanishes or is supported on one fixed coordinate: two independent rank-one directions would give rank two in a linear combination. Hence at least \(m\) of the \(m+1\) residual directions again yield quadrics in \(u\) alone, in quotient dimension \(m-t+1<m\). These contradictions establish \(k'\ge2m+\min(t,2)\). The full Perazzo, extra divided cube, and marked partial Perazzo witnesses attain this bound by the paired-block count and the independent cube pivot.

## 3. Carrying over the diagram

The exterior/Koszul pivots of the greatest-diagram theorem only require \(e\notin W\), which holds by the choice \(T(e,e,-)\ne0\); no anisotropy of \(e\) is used there. The lex comparison holds in all characteristics by Bigatti–Hulett–Pardue, and the Eliahou–Kervaire and exterior-duality formulas are unchanged. For exact attainment, interpret \(u_i^2\) as the symmetric square tensor and \(zu_i\) as \((z\otimes u_i+u_i\otimes z)/2\). The marked perturbation \(zu_i+\epsilon z^2/2\) again gives squares through \((u_i+\epsilon z)^2-u_i^2=2\epsilon(zu_i+\epsilon z^2/2)\). The rank-constancy argument uses the same fixed number of independent conditions \(\lambda_i+\epsilon\lambda_z=0\) on the linear factor of a quadratic annihilator. Contractions, the two complementary ranks, and the disjoint pure-cube summand are otherwise field-independent. Thus the exact formula and simultaneous attainment follow over the algebraic closure and over the given field, where the proposed divided-power witnesses are already defined.
