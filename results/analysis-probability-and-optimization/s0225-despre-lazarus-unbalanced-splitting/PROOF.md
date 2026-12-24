# Despré–Lazarus's unbalanced-splitting conjecture via modular triangulations

[Despré and Lazarus, *Some Triangulated Surfaces without Balanced Splitting*, Conclusion](https://arxiv.org/html/1509.00269#S6) (2015 preprint, [2016 journal](https://doi.org/10.1007/s00373-016-1735-6)) conjectured that, for each \(\alpha>0\), there are arbitrarily high genus triangulations with no splitting cycle whose smaller side has genus greater than \(\alpha g\). The exact replacement conjecture does not require the primal graph to be complete, although complete graphs motivate it. We prove it with the quantitative bound \(O(g^{2/3})\) in an explicit orientable family. In fact, even cutting along any family of mutually vertex-disjoint graph cycles leaves a component of genus \(g-O(g^{2/3})\).

No claim is made here about existence of any splitting cycle in every triangulation (Barnette's different conjecture), or about [Despré–Rao–Thomassé's 2020 Question 10](https://vga.usask.ca/cccg2020/papers/Testing%20Balanced%20Splitting%20Cycles%20in%20Complete%20T.pdf#page=6) on the existence of arbitrarily large *complete* triangulations admitting a balanced split. The older disproval of the Mohar–Thomassen/Zha–Zhao all-types assertion and the finite complete-triangulation computations are antecedents, not claims of this note.

## 1. Simplicial triangulations at prime level

For an odd prime \(p\ge7\), put \(G=\mathrm{PSL}_2(\mathbb F_p)\). The vertices are the classes \([x]=\{x,-x\}\) of nonzero column vectors in \(\mathbb F_p^2\). Join \([x],[y]\) precisely when \(\det(x,y)=\pm1\). Write \(a=[e_1]\), \(b=[e_2]\), and \(c=[e_1+e_2]\); the triangular faces are the \(G\)-translates of the unordered triple \(\{a,b,c\}\). This is the classical prime-level Platonic (Farey quotient) triangulation; see [Ivrissimtzis–Peyerimhoff–Vdovina, §4.1, especially compactification](https://arxiv.org/html/1810.05532#S4.SS1). Here is a direct verification avoiding any issue with folded quotient simplices.

The action on ordered edges is simply transitive, since exactly two opposite representative matrices have determinant one. Define
\[
 S=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\quad
 R=\begin{pmatrix}0&1\\-1&1\end{pmatrix},\quad
 T=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
\]
In \(G\), \(S\) swaps \(a,b\) and \(R\) cycles \(a,b,c\); \(S^2=R^3=1\) and \(SR=T^{-1}\). The stabilizer of the face \(\{a,b,c\}\) is exactly \(\langle R\rangle\): a nontrivial vertex transposition, after composing with a power of \(R\), would swap \(a,b\) and fix \(c\), but \(S(c)=[e_1-e_2]\ne c\). The stabilizer of an ordered edge is trivial. Thus an edge is incident with the two distinct translates corresponding to its two orientations in the face template \((a,b,c)\), and these face orientations oppose on that edge. At \(a\), the neighbors are \([(j,1)^{\mathsf T}]\), \(j\in\mathbb F_p\). The two faces at the edge to \([(j,1)^{\mathsf T}]\) have third vertices with indices \(j+1,j-1\), as follows by applying \(T^j\) to the two base-edge faces. The link is therefore a \(p\)-cycle. This proves that the abstract simplicial complex is a closed orientable triangulated surface. It is connected: face adjacency moves from \(g\langle R\rangle\) to \(gR^iS\langle R\rangle\), \(i=0,1,2\), and \(R,S\) generate \(G\), since \(S,T\) generate by elementary matrices. In particular the faces really are simple triangles with no identification of vertices or repeat edge incidences.

The counts are
\[
n=\frac{p^2-1}{2},\qquad e=\frac{np}{2},\qquad f=\frac{np}{3},
\qquad g=1+\frac{n(p-6)}{12}\sim\frac{p^3}{24}.
\]
In particular \(n=O(g^{2/3})\).

## 2. Uniform expansion in the cubic face dual

The face dual \(D_p\) is the quotient of the right-multiplication Cayley graph with generators \(R,R^{-1},S\), collapsing the \(R\)-triangles \(g\langle R\rangle\). The \(S\) edges correspond one-to-one to dual edges, since the stabilizer of the unoriented base edge is \(\langle S\rangle\).

We use the classical Selberg congruence expander theorem, in the exact \(\mathrm{PSL}_2(\mathbb F_p)\) form [Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Theorem 4.4.2(i), p. 53](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/Lubotzky_Discrete%C2%B0groups_Expanders.pdf#page=65): \(\operatorname{Cay}(G;\{S,T,T^{-1}\})\) has unnormalized edge expansion at least a fixed \(\eta>0\). For a set \(A\) of faces, let \(\widetilde A\) be the union of its \(R\)-cosets, so \(|\widetilde A|=3|A|\). Right multiplication by \(R\) preserves membership in \(\widetilde A\). Since \(T^{-1}=SR\), the number of edges from \(\widetilde A\) to its complement using \(T^{-1}\) equals that using \(S\). The number using \(T\) equals that using \(T^{-1}\) by bijectivity. Consequently the boundary of \(\widetilde A\) in this Selberg Cayley graph has size exactly \(3|\partial_{D_p}A|\). It follows that
\[
|\partial_{D_p} A|\ \ge\ \eta\min\{|A|,\ f-|A|\}.
\tag{1}
\]
The Platonic triangulation and congruence expansion theorem are classical inputs. The step that answers the conjecture is to apply the *face dual* expansion to splitting cycles, using the unbounded ratio \(f/n=p/3\), not to use expansion of the primal graph.

## 3. Every graph split is strongly unbalanced

Let an embedded graph cycle of length \(\ell\) separate the surface. Its two face sets are a dual cut with exactly \(\ell\) crossing dual edges: an edge of the cycle has its two incident face interiors on opposite sides, and every other edge has both on the same side. Since the cycle has no repeated vertices, \(\ell\le n\). Let \(F\) count triangles on the side with fewer faces, \(V_{\rm int}\) the number of its interior vertices, and \(h\) its genus. This side has \(\ell\) boundary vertices and edges, \((3F+\ell)/2\) total edges, and Euler characteristic \(1-2h\). Thus
\[
4h=F-\ell-2V_{\rm int}+2\le F+2\le\ell/\eta+2.
\]
The smaller of the two genera is no larger than this \(h\), so every splitting-cycle type is at most \(O(n)=O(g^{2/3})\). This proves the original replacement conjecture for every \(\alpha>0\), along all sufficiently large prime levels (depending on \(\alpha\)).

More generally, cut along \(m\) pairwise vertex-disjoint graph cycles, with combined length \(L\le n\). Each component is a triangulated surface with boundary, and the sum of the dual boundaries of their face sets is at most \(2L\) (some nonseparating cuts can have both sides in the same component). If no component had more than \(f/2\) faces, (1) would give \(\eta f\le2L\), impossible for large \(p\). The union of faces outside the unique large component then has size at most \(L/\eta\): its dual boundary is at most \(L\), and its size is below \(f/2\). For a component with \(F_i\) triangles, genus \(h_i\), \(b_i\) boundary circles and total boundary length \(L_i\), the same Euler calculation gives \(4h_i=F_i-L_i-2V_{{\rm int},i}+4-2b_i\le F_i+4\). There are at most \(m+1\) components. If their incidence graph has one edge per cut cycle (allowing loops), capping boundaries and adding Euler characteristics gives \(g=\sum_i h_i+\beta_1\), with \(\beta_1\le m\). Hence the large component has genus \(g-O(L+m+1)=g-O(g^{2/3})\).

The resulting family consists of genuine simplicial orientable maps, so also meets the alternative face-width-at-least-three formulation: distinct closed triangles meet in a common simplex or not at all, and a simple curve intersecting the graph at most twice lies in one or two incident closed triangles and is contractible.
