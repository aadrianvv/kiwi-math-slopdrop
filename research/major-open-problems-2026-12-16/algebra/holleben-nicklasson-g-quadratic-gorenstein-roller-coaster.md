# Exact flat-neighborhood Hilbert vectors for G-quadratic Gorenstein algebras

For every integer \(d\ge2\), put \(p=\lfloor d/2\rfloor\). There are constants \(\epsilon_d>0\) and \(T_d\) such that **every integer tuple \(H=(H_1,\ldots,H_p)\)** satisfying
\[
 H_1\ge T_d,\qquad \max_j|H_j-H_1|\le\epsilon_d H_1,\qquad
 H_p\text{ is even if }d=2p,
 \tag{1}
\]
is the initial half of the Hilbert vector of a standard graded Artinian Gorenstein algebra of socle degree \(d\) with a quadratic Gröbner basis. This holds over every field. The parity requirement is a feature of this construction, not a purported restriction on all Gorenstein Koszul algebras. The Hilbert vector includes \(h_0=h_d=1\) and the symmetric second half.

Consequently any prescribed strict ordering, or weak ordering with exact ties, of the entries \(h_1,\ldots,h_p\) occurs for every \(d\ge2\); for each ordering take a large even common offset and bounded even increments with the chosen ranks. This proves [Holleben–Nicklasson, arXiv:2502.00155v2, Conjecture 5.8](https://arxiv.org/pdf/2502.00155v2#page=17), appearing as both Conjectures 1.4 and 5.8 in their [2026 JPAA paper](https://mdu.diva-portal.org/smash/get/diva2:2053155/FULLTEXT01.pdf#page=18). It asked only for strict orders and sufficiently large socle degree, in the weaker Koszul class. Their Theorem 5.7 already proves all strict orders without the Koszul restriction using Cutler–Pebody’s well-covered graph theory. The pure flag shellable complex to quadratic Gröbner basis implication for this idealization is [D’Alì–Venturello, Proposition 8.3 and Remark 8.4](https://arxiv.org/pdf/2106.05051#page=33); we include a direct normal-form argument for our scope. Targeted searches for this named conjecture, shellable examples, and G-quadratic Roller Coaster algebras did not locate an earlier resolution.

## 1. Glued flag shellings and their idealizations

Set \(q=d-1\). A simplicial face of size \(j\) is counted by \(f_j\), so \(f_0=1\), and \(f_j=0\) for \(j>q\). Write \(F_\Delta(t)=\sum_{j=0}^q f_jt^j\) and its ordinary simplicial \(h\)-polynomial \(C_\Delta(x)=(1-x)^q F_\Delta(x/(1-x))\). This notation separates \(C_\Delta\) from the eventual algebra's Hilbert vector.

For \(1\le k\le q\) and a positive integer \(N\), take the join of \(k\) discrete complexes on \(N+1\) vertices each and \(q-k\) singleton complexes. Its \(q\) colors each have one designated vertex. The designated \(q\)-set \(F_*\) is a facet, and the simplicial \(h\)-polynomial is \((1+Nx)^k\), by multiplication of the face polynomials for the join. Take any finite collection of these branches and identify only their designated vertices, color by color, along their common facet \(F_*\). One may include \(F_*\) itself so the empty collection is allowed. All facets have size \(q\). A clique either lies in \(F_*\) or has all its non-designated vertices in one branch, since there are no edges between non-designated vertices of different branches. Each branch is flag, and hence so is the union. Its face enumerator is the sum of branch enumerators with duplicate copies of the common simplex subtracted. Its \(h\)-polynomial is therefore
\[
 1+\sum_{\text{branches}} P_{k,N}(x),\qquad P_{k,N}(x)=(1+Nx)^k-1.
 \tag{2}
\]

Order facets with \(F_*\) first, then one branch at a time, with the tuples in each branch in lexicographic order and each designated vertex preceding the other vertices of its color. This is a shelling order, in the precise form: for every earlier facet \(G\) and later facet \(F\), there is a facet \(E\) earlier than \(F\) with \(F\cap G\subseteq F\cap E\), \(|F\cap E|=q-1\). If the two are in the same branch (allowing \(G=F_*\)), replace the first differing entry of \(F\) by that of \(G\); the result is lexicographically earlier. If they are in different branches, replace any non-designated entry of \(F\) by its designated counterpart. This cannot remove a vertex of \(F\cap G\), since that intersection lies in \(F_*\). This includes \(q=1\), where the intersection condition is empty.

For such a pure flag simplicial complex \(\Delta\), let \(B\) be the quotient of the polynomial algebra on its vertices by vertex squares and nonedge monomials. Its degree-\(j\) basis is \(x^S\) for faces \(S\) of size \(j\); its product is union of disjoint faces when that union is a face, zero otherwise. Form the idealization \(A=B\ltimes D\) of the shifted graded dual \(D_i=B_{d-i}^*\), with \((b,u)(b',u')=(bb',bu'+b'u)\) and dual module action by precomposing multiplication. For a facet \(F\), let \(z_F\in D_1\) denote the functional dual to \(x^F\). If \(G\subseteq F\) then \(x^{F\setminus G}z_F\) is exactly the functional dual to \(x^G\). Thus \(A\) is generated in degree one, and evaluation gives nondegenerate complementary-degree pairings into \(D_d=B_0^*\cong K\). It is Artinian Gorenstein of socle degree \(d\), with Hilbert series
\[
 \operatorname{Hilb}(A,t)=F_\Delta(t)+t^{q+1}F_\Delta(t^{-1}).
 \tag{3}
\]

Here is the quadratic Gröbner verification. In the polynomial algebra on all \(x_v,z_F\), use the vertex-square and nonedge quadrics, all products \(z_Fz_E\) and \(x_vz_F\) when \(v\notin F\), and the binomials \(z_Fx_{F\setminus E}-z_Ex_{E\setminus F}\) for pairs of facets sharing \(q-1\) vertices. All vanish in \(A\); the two set differences in any such binomial are singletons. Order the \(z\)'s ahead of the \(x\)'s in lex order, with later facets above earlier ones. Modulo the listed leading monomials, pure \(x\)-monomials are exactly face monomials; a mixed survivor before considering binomials has form \(x^{F\setminus G}z_F\). If \(F\) is not the first facet containing \(G\), use the shelling condition with that first facet to find an earlier neighbor \(E\) of \(F\) containing \(G\). The leading term \(z_Fx_{F\setminus E}\) divides this monomial. If \(F\) is the first facet containing \(G\), conversely no such binomial divides it. Thus the remaining mixed monomials are exactly one per \(G\), and their images along with the pure faces are precisely the two bases in \(A\). This proves the claimed Gröbner property as well as identifying the quotient, in every characteristic. An algebra with a quadratic Gröbner basis is Koszul.

## 2. Positive flat preimage and full image lattice

Write \(C_\Delta(x)=1+\sum_{k=1}^q c_kx^k\). Then \(F_\Delta(t)=\sum_{k=0}^q c_k t^k(1+t)^{q-k}\), with \(c_0=1\). By (3), the positive half of the Hilbert vector is \(b+Lc\), where \(b_j=\binom{q+1}{j}\) and \(L:\mathbb R^q\to\mathbb R^p\) has entries
\[
 L_{jk}=\binom{q-k}{j-k}+\binom{q-k}{j-1},
 \qquad 1\le j\le p,\quad1\le k\le q ,
 \tag{4}
\]
with outside-range binomials taken as zero.

The strictly positive vector \(v_k=2^{k-1-q}\) satisfies \(Lv=\mathbf1\). Indeed, with \(y+z=1\) the elementary two-geometric-sums identity gives
\[
 \sum_{k=1}^q 2^{k-1-q}(y^{k-1}+z^{k-1})
 =\frac{y^q-z^q}{y-z}
 =\sum_{j=1}^q y^{j-1}z^{q-j}.
\]
It holds also at \(y=z\) by polynomial continuity. Take \(y=t/(1+t),z=1/(1+t)\) and multiply by \(yz(1+t)^{q+1}\). The left hand side becomes \(\sum_{k=1}^q v_k(1+t)^{q-k}(t^k+t)\), and the right hand side becomes \(t+\cdots+t^q\). This is exactly the claim that the contribution in (3) from \(v\) is flat. The \(c_0=1\) contribution is separately \(b\), not included in this identity.

The submatrix of \(L\) on the ordered columns \(k=d-i,\ 1\le i\le p\), is upper triangular (row \(j>i\) zero) with diagonal entries \(1\), except for the last diagonal \(2\) if \(d\) is even. This follows directly in (4), or by observing that the two contributing face numbers coincide at the even midpoint. The entire last row is then even and \(b_p\) is even. Thus \(L(\mathbb Z^q)=\mathbb Z^p\) for odd \(d\), and is exactly the sublattice of tuples with even last coordinate for even \(d\). Moreover if \(g\) is a lattice point in this image and \(c'\) is any real solution of \(Lc'=g\), there is an integer solution \(c\) with \(\|c-c'\|=O_d(1)\). Round the coordinates outside the specified high-index columns, then solve the triangular system in the remaining coordinates. The only possible division is the first back-substitution by \(2\) in the even case, where the residual is even. The bounded rounding error propagated through this fixed matrix proves the assertion.

## 3. Exact realization in a cone, including ties

Identify \(P_{k,N}\) with its coefficient column in \(\mathbb R^q\). For fixed sufficiently large integer \(N\), the vector \(v\) lies in the interior of the positive cone generated by all \(P_{k,N}\), because their normalized columns \(N^{-k}P_{k,N}\) converge to the standard basis as \(N\to\infty\), and every coordinate of \(v\) is positive. Fix such an \(N\) and a small closed neighborhood \(W\) of \(v\) inside that cone.

Every integer \(c\in T W\) for sufficiently large real \(T\) is an exact nonnegative integer combination of the columns \(\{P_{k,N},P_{k,1}:1\le k\le q\}\). To see this, the unit columns \(P_{k,1}\) form a triangular integer basis with diagonal \(1\). Any integer vector of the form \(\sum_k s_kP_{k,N}\) with \(0\le s_k<1\) lies in a fixed bounded set, so its coordinates in the unit basis are at least \(-U\) for a fixed integer \(U\ge0\). Expand \(c-U\sum_kP_{k,1}\) in the \(N\)-basis. All coefficients are nonnegative for sufficiently large \(T\), uniformly on \(W\), since the minimum coordinate on \(W\) in this basis is strictly positive. Taking integer floors leaves a bounded integer remainder of the stated form. Express it in the unit basis, and restore the subtracted \(U\) copies of each column. Every resulting multiplicity is nonnegative. By (2) this gives a glued shellable flag complex with the exact \(C_\Delta=1+\sum c_kx^k\).

Finally take a target \(H\) from (1), put \(T=H_1\), and choose a fixed real right inverse \(S\) of \(L\) on the high-index columns above. Then \(c'=T v+S(H-b-T\mathbf1)\) solves \(Lc'=H-b\). For small enough \(\epsilon_d\) and sufficiently large \(T_d\), its normalized vector and that of any uniformly bounded perturbation lie in \(W\), by the defining bound in (1). The parity property gives \(H-b\in L(\mathbb Z^q)\). Use §2 to round to an exact integer preimage \(c\), and the cone argument just proved to realize it by a glued shellable flag complex. Equations (3)–(4) give exactly \(H\), as required.
