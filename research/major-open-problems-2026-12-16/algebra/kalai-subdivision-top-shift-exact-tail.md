# Kalai Problem 18: the exact shifted top tail of a subdivision

**Theorem.** Let \(K\) be a finite simplicial complex of dimension \(q-1\ge1\), and \(K'\) any simplicial subdivision of it. Let \(U\) have exactly the unchanged top-dimensional facets of \(K\) as its \(q\)-faces. Over every field, the top-dimensional faces in the exterior shift of \(K'\) with minimum label at least three are exactly those in the exterior shift of \(U\) with minimum label at least three. In top dimension the counts of faces with minimum label 1 and 2 are also determined by the unchanged facets and the Betti number of \(K\). For graphs this determines the **entire** exterior shift of an arbitrary subdivision, and the same complete formula holds for the symmetric shift in characteristic zero.

**Original scope and priority.** Kalai's [*Algebraic Shifting* (2002), Problem 18, p. 22](https://ma.huji.ac.il/~kalai/japan.pdf#page=22) asks how shifting interacts with arbitrary and barycentric subdivisions, and seeks a connection to Stanley's local \(h\)-vectors. The result here determines the exterior top tail in all dimensions and the full shift for graphs; it does not determine the complete shift or local \(h\)-data of a higher-dimensional subdivision. The all-edges-subdivided graph case of the exterior result was proved by Bulavka–Nevo–Peled in [*The Typical Algebraic Shifting of Graphs and Surfaces*, SoCG 2026, Proposition 5.1 and the proof of Theorem 1.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/LIPIcs.SoCG.2026.25/LIPIcs.SoCG.2026.25.pdf#page=12). Their proof uses the minimum-degree constraint on a circuit of Kalai's [1985 hyperconnectivity matroid](https://doi.org/10.1007/BF02582930), which is the \(q=2\) antecedent of the peeling below. Their Example 1.5 shows that not subdividing every edge can leave a nontrivial tail. The present formula gives the exact answer for every placement and number of subdivision vertices in a graph. No exact earlier all-dimensional tail or partial-graph-subdivision formula was found in the targeted source search.

## 1. An exact hypergraph peeling principle

For a \(q\)-uniform family \(\mathcal F\) on \([n]\), let \(r_{\mathcal F}(J)\) be the rank of the columns indexed by a lexicographic initial segment \(J\subseteq\binom{[n]}q\), in the matrix whose row \(F\in\mathcal F\) and column \(A\) is the corresponding coefficient of \(f_A=\bigwedge_{a\in A}f_a\) in the vertex basis. Here \(f_1,\ldots,f_n\) are generic, so this is the usual greedy construction of the lex exterior shift. One can use the same basis for different row families. Over finite fields we work over a purely transcendental extension.

Fix \(1\le d\le n\), and assume \(J\) contains all \(q\)-sets with minimum label at most \(d\). For every \((q-1)\)-set \(R\) and \(1\le i\le d\) the column span contains the restriction of \(f_i\wedge e_R\), by expanding \(e_R\) in the \(f\)-basis. Consequently a row dependence \(\lambda=(\lambda_F)\) satisfies
\[
\sum_{v\notin R:\ R\cup\{v\}\in\mathcal F}
      \epsilon(R,v)\lambda_{R\cup\{v\}}
      \bigl(f_1(v),\ldots,f_d(v)\bigr)=0                     \tag{1}
\]
for each \(R\), where \(\epsilon(R,v)=\pm1\) is the exterior-order sign. If \(R\) is in at most \(d\) facets, the corresponding generic vectors are independent, so every coefficient on these facets vanishes. Delete such facets repeatedly; extending by zero identifies exactly the row kernels for the residue \(\mathcal C\) and for the original family, because all equations for every deleted coefficient in the same dependence remain valid when earlier coefficients vanish. The residue is the unique maximal subfamily in which every occupied ridge has multiplicity at least \(d+1\): none of its facets can be removed, and the terminal family itself satisfies the condition. Thus for **every** such prefix,
\[
r_{\mathcal F}(J)=|\mathcal F\setminus\mathcal C|+r_{\mathcal C}(J).
\]
In particular for every \(q\)-set with minimum label at least \(d+1\), both lex prefixes immediately before and at that set gain the same constant rank. Their greedy rank jump is therefore exactly unchanged by the peeling. This conclusion is about actual shifted faces, not a row count. The same proof applies to any prescribed subfamily of removals justified by (1).

## 2. Arbitrary simplicial subdivisions

A changed old top simplex is triangulated by at least two new top simplices, and each new top simplex in it has a ridge in the relative interior of the old one, shared by exactly two new top simplices. Indeed the dual adjacency graph of the subdivision of the old simplex is connected: join interior points of the small top simplices by a path in the interior of the old simplex avoiding the finitely many faces of codimension at least two and crossing ridges transversally. Thus no vertex of this graph is isolated when the old simplex is changed. Because the shared ridge has carrier equal to that old simplex, it is not incident to a top simplex in any other old simplex. This argument also applies if \(K\) is not pure. Given a prefix containing the first two minimum-label blocks, (1) with \(d=2\) therefore sets the coefficients on all new top faces to zero. The kernel consists exactly of the row dependences on \(U\) extended by zero, and every such prefix has rank
\[
r_{\mathcal F(K')}(J)
= f_{q-1}(K')-f_{q-1}(U)+r_{\mathcal F(U)}(J).               \tag{2}
\]
Include all original and new vertices as isolated padding when necessary in \(U\). Padding does not change standard labels: restricting the generic forms to the old vertex set of size \(m\), the first \(m\) form a basis, and any \(f_j\) with \(j>m\) is their combination. Replacing such a label in a wedge by a smaller one expresses it as a combination of earlier columns; iterating also removes padded labels from the span of earlier candidates for an old-label set. Thus the tail equality holds as an equality of labeled sets with the usual conventions.

For any \(q\)-uniform family the first minimum-label block has rank \(f_{q-1}-\beta_{q-1}\): take \(f_1=\mathbf1\) by nonzero diagonal scaling, so its span is the transpose of the top simplicial boundary. The top Betti number of \(K'\) equals that of \(K\) because subdivision preserves the underlying space. Writing \(s_i(L)\) for the number of shifted \(q\)-faces with minimum label \(i\), (2) gives
\[
s_1(K')=f_{q-1}(K')-\beta_{q-1}(K),\qquad
s_2(K')=s_2(U)+\beta_{q-1}(K)-\beta_{q-1}(U).
\]
All blocks with \(i\ge3\) agree as sets, not just in size. In particular for a barycentric subdivision the entire shifted top layer is supported on faces meeting the first two labels; for \(q\ge3\), the formulas do not specify the subsets within those first two blocks.

## 3. Complete graph formula for both shifts

Let \(G'\) subdivide a graph \(G\) by inserting at least one new vertex in each edge of \(S\subseteq E(G)\), and let \(U=G-S\) on the original vertex set. Put \(c(H)\) for the number of connected components, including isolated vertices, and let \(n=|V(G')|\). Then the exterior shift of \(G'\) has the following rows:
\[
\begin{array}{ll}
\min=1:& \{1,2\},\ldots,\{1,1+n-c(G)\},\\
\min=2:& \{2,3\},\ldots,\{2,2+s_2(U)+|S|+c(G)-c(U)\},\\
\min\ge3:& \text{the corresponding labeled tail of the exterior shift of }U .
\end{array}
\]
An empty row is omitted. This is the preceding theorem, using \(\beta_1(G)-\beta_1(U)=|S|+c(G)-c(U)\), and that a row of a shifted graph is an initial interval in its second label. Equivalently a graph refinement is a homology lex-segment exactly when its uncut-edge graph is independent in the generic 2-hyperconnectivity matroid: this is precisely absence of a tail with minimum label at least three. When that tail is empty its two row sizes follow from the face and Betti numbers, recovering the prior result when \(S=E(G)\).

In characteristic zero the same formula holds with both shifts in the display interpreted as symmetric shifts. To see it, the symmetric analog of the rank through row \(d\) is the generic \(d\)-dimensional bar-and-joint rank. Explicitly, [Murai, Lemma 1.8](https://arxiv.org/pdf/math/0505010v2#page=5) identifies it with the rank of the symmetric pairing matrix in dimension \(d+1\), including one loop per vertex, minus \(n\). Normalize the generic position at each vertex by its nonzero first coordinate (an invertible row and block scaling), so it is \((1,p_v)\). Restrict velocities to the kernels of the \(n\) independent loop forms, i.e. write them \((-p_v^{\mathsf T}u_v,u_v)\). Then an edge form \( (1,p_v)^{\mathsf T}w_u+(1,p_u)^{\mathsf T}w_v \) becomes, up to sign, \((p_v-p_u)^{\mathsf T}(u_v-u_u)\).

For \(d\ge2\) a row dependence in the bar-and-joint matrix of \(G'\) has zero coefficients on the two edges through each new vertex, since the two incident generic direction vectors there are independent. Thus the generic rank through row \(d\) increases from \(U\) to \(G'\) by exactly the number of new edges. For \(d=1\) the bar-and-joint rank is \(n-c(G)\) because each edge is a nonzero rescaling of its usual incidence row. For \(d\) greater than the original vertex count the rank on \(U\) is simply its number of edges. Taking differences between successive ranks determines all row sizes of this shifted graph, giving the display in the symmetric case too. This last assertion does not assume the two kinds of shift are equal on the uncut graph.
