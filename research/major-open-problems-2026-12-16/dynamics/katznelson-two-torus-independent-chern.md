# Bohr recurrence for principal two-torus bundles with independent Chern classes

Research manuscript, 17 December 2026. Independently proof-checked here; literature screening is preliminary. A rank-two extension of the circle-action solution to Glasscock–Koutsogiannis–Richter §5.1 Question 2. This does **not** solve their Question 1, general two-torus skew products, or unrestricted Katznelson recurrence.

**Theorem.** Let \(G\) be a compact metrizable abelian group, \(\beta_0\in G\) a topological generator, and \(P\to G\) a principal \(\mathbb T^2\)-bundle. Suppose \(T:P\to P\) is a continuous equivariant map covering \(g\mapsto g+\beta_0\). For the two coordinate characters, let \(L_1,L_2\) be the associated complex line bundles. Assume
\[
 L_1^{\otimes k_1}\otimes L_2^{\otimes k_2} \text{ is nontrivial for every }(k_1,k_2)\in\mathbb Z^2\setminus\{0\}. \tag{1}
\]
Negative powers denote dual line bundles. This is independence of the two Chern classes in the rationalized line-bundle class group and does not depend on the choice of torus basis. Then for every compatible metric and \(\epsilon>0\), \(\{n\ge1:\inf_{x\in P}d(T^nx,x)<\epsilon\}\) contains a Bohr neighborhood \(\{n\ge1:\max_j\|n\theta_j\|<\eta\}\) for finitely many circle frequencies \(\theta_j\) and a positive \(\eta\). In fact on a fixed clopen component reduction every sufficiently large close-base multiple gives an exact zero vertical phase relative to the short lift.

No total-space minimality is needed once the principal-bundle hypothesis and minimal base are given. For a minimal system with a commuting continuous action, all stabilizers are the same kernel as in the circle companion; this theorem concerns the effective free two-torus case satisfying (1). The effective circle and point cases reduce to the circle theorem and equicontinuity, respectively.

## 1. A rational lemma for alternating pencils

Let \(B_1,B_2\) be linearly independent rational skew-symmetric \(D_0\times D_0\) matrices. Then
\[
 E=\{w\in\mathbb Q^{D_0}: B_1w,\ B_2w \text{ are linearly dependent over }\mathbb R\}
\]
lies in a finite union of proper rational linear subspaces of \(\mathbb R^{D_0}\).

Indeed, dependence of these rational vectors yields a nonzero rational coefficient pair. It therefore means \(w\in\ker(B_1+tB_2)\) for some rational \(t\), or \(w\in\ker B_2\), the projective infinity. Let \(J\subset\mathbb R\) be the complement of the finitely many zeros of a nonzero maximal-rank minor of the affine pencil. On \(J\) its rank is constant and maximal, and its kernel varies continuously, e.g. by solving in the columns of the invertible minor. For \(u\in\ker(B_1+tB_2),\,v\in\ker(B_1+sB_2)\), \(s,t\in J\) distinct, skew-symmetry gives simultaneously
\[
 u^{\mathsf T}B_1v=-t\,u^{\mathsf T}B_2v=-s\,u^{\mathsf T}B_2v.
\]
Thus both pairings vanish. For \(t=s\in J\) the same follows by approaching \(t\) by distinct parameters and \(v\) by vectors from the varying kernels. Consequently the span of the kernels at rational \(t\in J\) is simultaneously isotropic for \(B_1\) and \(B_2\). It is rational because the kernels at rational parameters are rational, and it is a proper subspace since \(B_1\ne0\). For the finitely many rational \(t\notin J\) add the separate kernels, and add \(\ker B_2\) for infinity. Each of these is rational and proper by independence of \(B_1,B_2\). This proves the lemma.

## 2. Finite stages and the exact winding

Use the finite-character approximation and one-circle gauge calculation from the companion manuscript. Briefly, complex continuous functions over compact abelian groups can be uniformly approximated on finite-character compact Lie quotients, refining any existing such quotient, by Stone–Weierstrass. To descend a line bundle, realize it as a rank-one subbundle of a finite trivial unitary bundle using charts and a partition of unity. Approximate its Hermitian projection field on a finite-character quotient; the rank-one top spectral projection of the approximation is at operator distance \(<1\). Pointwise projection between the two lines and normalization give a continuous unit-circle bundle isomorphism. The two line bundles descend jointly to a quotient \(q_1:G\to Q\), and their circle products recover \(P\) as pullback.

Write \(G_1=q_1^{-1}(Q^0)\) and let \(s=|Q/Q^0|\). The component quotient is cyclic; the clopen subgroup \(G_1\) is rotated minimally by \(\beta=s\beta_0\). Work over \(G_1\) with the map \(F=T^s\), and write \(q:G_1\to Q^0=\mathbb T^d\), still onto. The descended bundles on \(Q^0\) have integral alternating forms \(C_1,C_2\), linearly independent over \(\mathbb Q\). To see this, if a nonzero integral combination of these forms were zero, the corresponding line bundle would be trivial on \(Q^0\), hence on \(G_1\). Equivariance of \(T\) transports this trivialization to every clopen coset \(G_1+j\beta_0\), giving a global trivialization contrary to (1). Here equivariant translations are actual homeomorphisms because on each fiber they are equivariant bijections over the bijective base translation.

Choose integral matrices \(M_i\) with \(C_i=M_i^{\mathsf T}-M_i\); this common sign convention has no effect on independence. The circle model for \(M_i\) identifies \((x_i,t_i)\) with \((x_i+m,t_i+\langle M_i m,x_i\rangle)\) for integral \(m\), where \(x_i\bmod\mathbb Z^d\) is the common base point. The model translates the base by \(v\in\mathbb R^d\) via the lift \([x_i,t_i]\mapsto[x_i+v,t_i+\langle M_i x_i,v\rangle]\). These models realize all Chern classes: the connection \(dt_i-\langle M_i x_i,dx_i\rangle\) gives the alternating curvature class up to the common sign. Lifts compose modulo constants in the fiber. If \(na=p+u\), \(p\) integral, where \(a\in\mathbb R^d\) lifts \(q(\beta)\), comparison of the lift of \(na\) with the short lift of \(u\) contributes vertical character \(\langle C_i p,q(g)\rangle\) plus a constant. This is obtained by applying the lattice shift \(-p\), dropping the integer \(-\langle M_i p,p\rangle\).

The map \(F\) differs from the product reference lift of \(a\) by a continuous \(\mathbb T^2\)-valued fiber translation \(h=(h_1,h_2)\). At a close return \(b=n\beta\) with small lift \(u\) of \(q(b)\), its iterate has extra vertical coordinate \(i\) relative to the short lift
\[
 D_{i,n}(g)=\sum_{j=0}^{n-1}h_i(g+j\beta)+\langle C_i p,q(g)\rangle+\text{constant}\pmod1. \tag{2}
\]
The product short lift \((g,z)\mapsto(g+b,L_u z)\), in the finite-bundle pullback notation, converges uniformly to the identity as \(b\to0\), by continuity and compactness.

Approximate both circle phases \(h_i\) on a common finite Lie quotient \(q_2:G_1\to L\) refining \(q\). Normalize the complex approximants to unit absolute value and take the continuous real argument of the near-1 residual. This gives
\(h_i=\widetilde h_i\circ q_2+H_i\bmod1\), with \(H_i\) real continuous. Let \(r=|L/L^0|\), \(L^0=\mathbb T^D\), \(G_2=q_2^{-1}(L^0)\), and let \(A:\mathbb T^D\to\mathbb T^d\) be the integer homomorphism for \(q\) on this subgroup. The homomorphism \(A\) is surjective, since the finite component translates of the image of \(L^0\) cover the connected target. Let \(c_{i,*}\in\mathbb Z^D\) be the sum of the winding vectors of \(\widetilde h_i\) over all components of \(L\). For \(n=rm\), the orbit starting in \(G_2\) traverses each component exactly \(m\) times. Within each component a circle-valued function is its integral winding character plus a continuous real lift. Thus, on \(G_2\), the sum in (2) is the pullback of a character with column vector \(mc_{i,*}\) plus a continuous real lift modulo one.

Take \(v\in\mathbb R^D\) lifting \(q_2(r\beta)\) in \(L^0\). This is a totally irrational translation, since \(q_2(\beta)\) generates \(L\) and its multiples of \(r\) generate the clopen component. Set \(b_0=Av-ra\in\mathbb Z^d\), and write \(mv=p_m+u_m\) with \(p_m\) integral and \(u_m\) small whenever \(b=rm\beta\) is sufficiently close to zero in \(G_1\). Then \(na=mra=(A p_m-m b_0)+A u_m\), so use \(p=A p_m-m b_0\) and short lift \(u=A u_m\) in (2). The two columns of the resulting winding are
\[
 w_{i,m}=A^{\mathsf T} C_i A\,p_m + m\,d_i,\qquad
 d_i=c_{i,*}-A^{\mathsf T} C_i b_0\in\mathbb Z^D,\qquad i=1,2. \tag{3}
\]
Consequently \(D_{rm}|_{G_2}=W_m q_2+H_m\bmod\mathbb Z^2\), where \(W_m\) has rows \(w_{i,m}^{\mathsf T}\), and \(H_m:G_2\to\mathbb R^2\) is continuous (including all constant phases).

## 3. Rational-slope avoidance and two-dimensional degree

Define the integer skew matrices
\[
 B_i=\begin{pmatrix} A^{\mathsf T}C_i A & d_i\\-d_i^{\mathsf T}&0\end{pmatrix}.
\]
They are independent: \(A\) has full row rank, so \(C\mapsto A^{\mathsf T}CA\) is injective. For \(w=(p_m,m)\), the first \(D\) entries of \(B_iw\) are the winding columns (3). If these columns are dependent, choose a nonzero rational linear combination whose first \(D\) entries vanish. Its last entry then vanishes too, because \(m\ne0\) and \(w^{\mathsf T}(k_1B_1+k_2B_2)w=0\). Apply the lemma to \(w\). Since \(w/m\to(v,1)\) uniformly over bounded short representatives \(u_m\), and the coordinates of \((v,1)\) are linearly independent over \(\mathbb Q\), this sequence avoids each of the lemma's finitely many proper rational subspaces for all sufficiently large \(m\). Therefore \(\operatorname{rank}W_m=2\). There is no assumption that the *real limiting* \(2\times D\) slope matrix has rank two.

We claim that any map \(D_*(g)=Wq_2(g)+H(g)\bmod\mathbb Z^2\), with \(\operatorname{rank}W=2\) and \(H:G_2\to\mathbb R^2\) continuous, is onto \(\mathbb T^2\). If it omitted a point, compactness gives positive distance from that point. Uniformly approximate \(H\) on a finer finite Lie quotient \(q':G_2\to L'\) refining \(q_2|_{G_2}\), retaining the omission by taking sufficiently close approximation. The surjection \(L'\to L^0\) maps \((L')^0\) onto \(L^0\), again because finitely many translates cover the connected target. On \((L')^0\) the induced linear winding has rank two. Restrict its approximation map to the coordinate two-torus of a nonzero \(2\times2\) minor. The real part is a homotopically trivial perturbation, so this restricted map has nonzero degree and cannot omit a point. This contradiction proves the claim on the original compact group, without assuming that it has torus loops.

Thus for every large \(m\) as above, \(D_{rm}(g)=0\) for some \(g\in G_2\). Given \(\epsilon>0\), choose the close-base neighborhood small enough for the short lift to move every point by \(<\epsilon\). This produces an \(\epsilon\)-return of \(F^{rm}\) whenever \(m\) is sufficiently large and \(rm\beta\) lies in that neighborhood. Characters determine the topology on \(G_1\), so this condition contains a finite-character Bohr neighborhood in the \(m\) variable intersected with sufficiently large multiples of a fixed integer (which makes the lower threshold automatic). Scaling times by \(sr\) keeps the Bohr neighborhood property, adding the rational divisibility character, and gives the conclusion for \(T\).

## 4. Scope and prior

[GKR §5.1, p. 34](https://arxiv.org/pdf/2106.11393#page=34) explicitly raises two-torus versions and, separately, the trivial two-fiber skew translation Question 1. The hypotheses here involve nontrivial topology: they cover arbitrary continuous equivariant dynamics when the independent Chern classes force two rationally independent augmented alternating matrices. More generally the same proof applies whenever those augmented matrices are independent at the chosen stage; this is a sufficient criterion, not a classification. It does not imply the characteristic rank-one trivial-bundle case behind Question 1. The exact two-column rank argument is specifically a pencil argument; with three forms an analogous universal claim fails, e.g. three independent forms on a common three-dimensional coordinate subspace whose contractions all lie in a two-plane.

The distinction from a simple real leading-rank argument is genuine. For example take \(C_1=\left(\begin{smallmatrix}0&I\\-I&0\end{smallmatrix}\right)\), \(K=\left(\begin{smallmatrix}0&2\\1&0\end{smallmatrix}\right)\), \(C_2=C_1\operatorname{diag}(K,K^{\mathsf T})\), and \(a=(\sqrt6,\sqrt3,\sqrt5,\sqrt{10})\). The coordinates of \(a\) and 1 are independent over \(\mathbb Q\), but \(C_2 a=\sqrt2 C_1 a\). With trivial extra cocycle winding the main slopes are dependent, whereas the two finite windings at integral \(p\ne0\) are independent.

[Host–Kra–Maass](https://arxiv.org/abs/1408.2728) handle minimal pronilsystems and proximal extensions, and [Donoso–Hernández–Maass, Theorem A](https://doi.org/10.1007/s00605-025-02088-9) treats Weyl systems for higher-rank actions. Those results cover affine examples, not arbitrary continuous bundle lifts as a class. A targeted search for circle/two-torus bundle, independent Chern classes and Bohr recurrence did not find the theorem above; priority is provisional. The rational pencil lemma is elementary and no independent novelty is asserted for it.