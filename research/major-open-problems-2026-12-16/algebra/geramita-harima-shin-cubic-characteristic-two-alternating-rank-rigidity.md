# Rigidity at the first exceptional characteristic-two cubic rank

Let \(K\) be any field of characteristic two and \(m\ge3\). Set
\[
 r=(m+1)+\binom{m+1}{2},\qquad k=2m.
\]
Let \(T\) be a concise alternating trilinear form on an \(r\)-dimensional \(K\)-space \(V\). Here concise means the map \(z\mapsto H_z=T(z,-,-)\) is injective, and the generic contraction rank is the matrix rank over \(K(V)\). If that rank is \(k\), then over \(K\) itself
\[
     T\ \sim\ \sum_{1\le i<j\le m+1} X_{ij}\wedge u_i\wedge u_j .           \tag{1}
\]
Equivalently this is the unique graded isomorphism class of cubic Artinian Gorenstein algebras of Hilbert function \((1,r,r,1)\) with generic \(\operatorname{rank}(L:A_1\to A_2)=2m\) in this stratum. Indeed, the [all-characteristic-two diagram theorem](geramita-harima-shin-cubic-gorenstein-betti-all-characteristic-two.md), §3, excludes nonalternating concise symmetric tensors at this rank and codimension. For the apolar equivalence the divided-power cubic is obtained by assigning a coefficient to each unordered triple, including repetitions, from the symmetric tensor entries; alternation leaves exactly the triples of distinct indices. This statement concerns minimum rank, not uniqueness of all maximizers of the Betti diagram.

[Draisma–Shaw, *Singular lines of trilinear forms*, LAA 433 (2010), Theorem 4.1 and its proof](https://arxiv.org/pdf/0909.5676#page=6) already identify (1) as the unique concise orbit in this dimension **under the existence of a 2-singular subspace of codimension \(m+1\)**. A subspace \(Z\) is 2-singular when \(T(Z,Z,V)=0\). The new implication here is that the generic rank \(2m\) forces such a subspace. The proof uses the third Schur coefficient as well as the usual alternating product constraints.

## 1. The generic evaluation space is invariant

First take \(K\) infinite. Choose \(e\in V\) with \(\operatorname{rank}H_e=2m\), let \(W=\ker H_e\), and split \(V=V_0\oplus W\). On \(V_0\), \(B=H_e|_{V_0}\) is nondegenerate alternating. Denote the blocks of \(H_z\) by \(D_z,M_z,M_z^{\mathsf T},C_z\), with \(D_z\) on \(V_0\). The rank bound makes the Schur complement of \(B+tD_z\) in \(H_e+tH_z\) identically zero over \(K((t))\). Its first three coefficients give
\[
 C_z=0,\qquad M_z^{\mathsf T}B^{-1}M_z=0,\qquad
 M_z^{\mathsf T}B^{-1}D_z B^{-1}M_z=0 .                                   \tag{2}
\]
The first identity is \(T(V,W,W)=0\). Set \(A_w=B^{-1}D_w\) for \(w\in W\) and \(\mathcal A=\{A_w:w\in W\}\). Each \(A_w\) is \(B\)-selfadjoint and its associated bilinear form \(BA_w\) is alternating. The assignment is injective by conciseness and \(C_z=0\). Also \(e\in W\) by alternation, and \(A_e=1\). Thus
\(\dim\mathcal A=\binom m2+1\).
For \(y\in V_0\), the column \(M_y w\) equals \(B A_w y\), by symmetry. Hence the second identity of (2) says \(B(A_w y,A_{w'}y)=0\) for all \(w,w',y\). By polarization the operators commute, and \(BA_w A_{w'}\) is alternating.

Take an \(x\in V_0\) where \(a=\dim(\mathcal A x)\) is maximal and put \(U=\mathcal A x\) and \(\mathcal K=\ker(\mathcal A\to U)\). The space \(U\) is isotropic, so \(a\le m\). In fact \(\operatorname{im}A\subseteq U\) for \(A\in\mathcal K\): take \(A_i x\) a basis of \(U\), wedge the vectors \(A_i(x+t y)\) with \(A(x+t y)\), and compare the coefficient of \(t\) using maximality of \(a\). Such \(A\) therefore kill \(U^\perp\) by selfadjointness. Their alternating forms have dimension at most \(\binom a2\), as forms on \(V_0/U^\perp\). Consequently \(\binom m2+1=\dim\mathcal A\le a+\binom a2\), forcing \(a=m\), \(U=U^\perp\), and \(\dim\mathcal K=\binom{m-1}{2}\).

For invariance, in the third identity of (2) use \(z=y+\lambda w\) with \(y\in V_0\), \(w\in W\). The cross block is \(M_y\) because \(T(V,W,W)=0\), while \(D_z=D_y+\lambda D_w\). The coefficient of \(\lambda\) now gives
\[
        B(A_{w_1}y,A_w A_{w_2}y)=0
                   \quad(w,w_1,w_2\in W).
\]
In particular \(A_w U\subseteq U^\perp=U\).

## 2. Equality classifies the kernel system

The restrictions \(P_A=A|_U\) are a commuting space containing \(1\), and evaluation at \(x\) bijects this space with \(U\): it is onto, and an operator killing \(x\) kills all \(P_{A'}x\) by commutation. The restrictions also form an algebra \(R\): each product agrees at \(x\) with one restriction, so the difference commutes with every restriction and kills the cyclic vector \(x\). Identify \(U=R\) via that evaluation, with \(x=1\).

For each \(A\in\mathcal K\), use \(B\) to identify its parametrizing map with an alternating \(Q:U^*\to U\); it is well defined since \(A\) kills \(U\). The commutation and alternating product identities give \(P Q=Q P^{\mathsf T}\) and \(P Q\) alternating for every \(P\in R\), where \(P\) acts by multiplication. Write the finite commutative algebra \(R\) as a product of local factors. The idempotents show that \(Q\) takes the dual of each factor to that factor. If for some \(\phi\) mapped to a unit \(Q\phi\), then \(\phi(PQ\phi)=0\) for every \(P\) would force \(\phi=0\) on the whole factor, a contradiction. Thus the image of every \(Q\) lies in the Jacobson radical of \(R\).

Let \(J\subseteq U\) be the span of these images. The \(\binom{m-1}2\) independent alternating \(Q\)'s are supported on \(J\), hence \(\dim J\ge m-1\) since \(m\ge3\). The radical has dimension at most \(m-1\), so \(J\) is precisely the radical, \(R/J=K\), and the \(Q\)'s comprise all alternating maps on \(J\). Every multiplication restriction to \(J\) is scalar: requiring \(P|_J\,Q\) alternating for the coordinate tensors \(e_i e_j^{\mathsf T}+e_j e_i^{\mathsf T}\) first kills \(P|_J\)'s off-diagonal entries and then equates its diagonal entries. The scalar equals the residue in \(R/J\), since a nilpotent restriction cannot have nonzero scalar. Subtract the residue times \(1\) in \(\mathcal A\). This gives a subspace \(\mathcal A'\) of dimension \(\binom m2\) whose operators kill \(J\).

Choose a symplectic splitting \(V_0=J\oplus L_2\oplus J^*\), with \(L_2\) symplectic of dimension two. Every \(A\in\mathcal A'\) then has the shape
\[
 A=\begin{pmatrix}0&C_A&D_A\\0&G_A&C_A^*\\0&0&0\end{pmatrix}.
\]
Here \(D_A\) is alternating, \(C_A^*\) is the symplectic adjoint, and \(G_A\) is scalar since \(BG_A\) on the symplectic two-space is alternating. If some scalar \(G_A\ne0\), commutation in the upper middle block forces \(C_{A'}=0\) for every \(A'\) in the kernel of \(G\). This bounds \(\dim\mathcal A'\le1+\binom{m-1}2<\binom m2\). Hence \(G=0\) identically.

The evaluation \(\mathcal A' x=J\), because \(x=1\in R\) and these are exactly the residue-zero restrictions. The class \(\bar x\) in \(J^\perp/J=L_2\) is nonzero. The map \(A\mapsto C_A\) has kernel the \(\binom{m-1}2\)-dimensional full \(D_A\)-space, so evaluation at \(\bar x\) bijects its \(m-1\)-dimensional image with \(J\). In a symplectic basis of \(L_2\) starting at \(\bar x\), write \(C_A=(z,Lz)\), \(z\in J\). Alternation of \(B A A'\) on \(J^*\) says
\[
       z(Lz')^{\mathsf T}+(Lz)(z')^{\mathsf T}
       \quad\text{is alternating for all }z,z'\in J .
\]
Taking \(z=e_i\) and \(z'_i=0\) in the diagonal entries gives \(L_{ij}=0\) for \(i\ne j\). Symmetry on \(z=e_i,z'=e_j\) equates every two diagonal entries. Thus \(L=\lambda\,1\), and all \(C_A^*\) have image in a single line of \(L_2\). Every \(A\in\mathcal A'\) has image in the fixed Lagrangian \(J\) plus this line. By selfadjointness it kills that Lagrangian, and by the exact dimension \(\binom m2\) the forms \(BA\) are the full alternating forms on the \(m\)-dimensional quotient by it.

## 3. Recovering a 2-singular subspace

In symplectic dual coordinates \(u_i,v_i\) on \(V_0\), \(1\le i\le m\), and dual coordinates \(E,X_{ij}\) on \(W\) corresponding to \(1,\mathcal A'\), the last conclusion and \(T(V,W,W)=0\) give
\[
 T=E\wedge\Big(\sum_i u_i\wedge v_i\Big)
       +\sum_{1\le i<j\le m} X_{ij}\wedge u_i\wedge u_j+G(u,v).
\]
Here \(G\) is an alternating 3-form in \(u,v\) alone. At a contraction point whose \(u\)-coordinate vector is nonzero, the \(X\)-to-\(u\) cross block, the evaluation of all alternating 2-forms, has rank \(m-1\). Pivot on \(m-1\) paired \(X,u\) directions. The Schur complement on the \(E,v\) directions is their original restriction: no \(X\) direction pairs with \(E\) or \(v\), and the \(u,u\) inverse block of the paired pivot is zero. Its rank is therefore at most \(2\). In this restriction, \(E\) pairs with \(v\) via the nonzero covector \(\alpha=\sum_i u_i(\text{point})v_i\). A rank-at-most-two alternating form with this nonzero row vanishes on the \(v\)-hyperplane \(\ker\alpha\). For the \(vv\) block this says
\[
                  \alpha\wedge G_{vv}=0.
\]
This polynomial identity also holds off the initial open set. Separate the part linear in the point's \(v\)-coordinates from the part linear in \(\alpha\). The former has wedge zero with every \(\alpha\), hence is zero as an alternating 2-form for \(m\ge3\); consequently \(G\) has no three-\(v\) term. For the latter, a linear map \(M:V_v^*\to\bigwedge^2 V_v^*\) with \(\alpha\wedge M(\alpha)=0\) has \(M(\alpha)=\alpha\wedge\eta\) for a fixed covector \(\eta\). Indeed, \(M(v_i)=v_i\wedge\eta_i\); evaluating at \(v_i+v_j\) equates the coefficients of \(\eta_i,\eta_j\) outside coordinates \(i,j\), which gives a single \(\eta\). Thus the entire two-\(v\) part of \(G\) is \(\eta\wedge\sum_i u_i\wedge v_i\). Absorb it by replacing \(E\) with \(E+\eta\). Now the directions dual to \(X_{ij}\) and \(v_i\) form a 2-singular subspace of codimension \(m+1\), as required.

For completeness, write \(s=m+1\) and let \(Z\) be this subspace. The injective contraction map \(Z\to\bigwedge^2(V/Z)^*\) is an isomorphism, since both dimensions are \(\binom s2\). Splitting \(V\) and taking a dual basis gives precisely (1) plus a 3-form in the \(u_i\)'s. The latter is eliminated by adding suitable \(u\)-linear terms to the \(X_{ij}\)'s, as each \(u\)-triple contains a pair \(u_i,u_j\). Conversely (1) is concise; at nonzero \(u\)-coordinate its cross rank is \(s-1\), and after these paired pivots only one unpaired \(u\)-direction remains, so the contraction rank is \(2(s-1)\).

## 4. Field and endpoint scope

For a finite field, first apply the argument over its algebraic closure. In (1), the \(\binom s2\)-dimensional 2-singular subspace \(Z\) is unique, as shown in [Draisma–Shaw's discussion following Theorem 4.1](https://arxiv.org/pdf/0909.5676#page=8); the argument is included here for the descent. Any other such subspace projects to \(V/Z\) in dimension at most one, since a pair with independent projections pairs nontrivially against some vector of \(Z=\bigwedge^2(V/Z)^*\). If the projected dimension were one, its intersection with \(Z\) would have dimension \(\binom s2-1\) and consist of two-forms killing a fixed nonzero vector, a subspace of dimension \(\binom{s-1}2\). This is impossible for \(s\ge3\). Hence the geometric \(Z\) is Galois invariant and descends. The coordinate reduction of §3 then works over the original finite field. No \(K\)-rational point realizing the generic contraction rank is needed.

At \(m=2\), the direct sum of two disjoint three-dimensional volume forms is concise and has generic rank four, but has no 2-singular three-space: each projection to a volume summand of a 2-singular space has dimension at most one. Thus the rigidity threshold \(m\ge3\) cannot be lowered.
