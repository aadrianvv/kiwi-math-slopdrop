# A quadratic limit and replication templates for Gallai's wheel-free triangle problem

Let \(t(n)\) be the largest number of triangles of a simple \(n\)-vertex graph whose vertex neighborhoods induce forests. A *wheel* is the ordinary (not necessarily induced) union of a cycle of length at least three and a universal hub for that cycle. Then
\[
 t(n)=(\gamma+o(1))n^2.
\]
We give an exact finite-template supremum for \(\gamma\). In fact every sufficiently large wheel-free graph can, by edge deletion losing at most \(\varepsilon n^2\) triangles, be transformed into a template in which all but at most another \(\varepsilon n^2\) triangles replicate quadratically. Below the loss can be made \(\varepsilon n^2\) in total. The method does not identify \(\gamma\).

**Scope and earlier work.** [Erdős, *Problems and results in combinatorial analysis and graph theory*, Discrete Math. 72 (1988), p. 82, item 2](https://users.renyi.hu/~p_erdos/1988-27.pdf#page=2) records Gallai's \(n^2/8\) proposal. [Füredi–Goemans–Kleitman, CPC 3 (1994), pp. 63–75, Theorems 1–2 and §6](https://www.renyi.hu/~furedi/PUBS3/furedi_132_goemans_kleitman_wheel-free.pdf#page=2) give the lower construction \(t(n)\ge 2n^2/15+n/15\) for \(15\mid n\), prove the upper \(n^2/7.02+5n\), and outline a refinement to \(n^2/7.03+O(n)\). They already distinguish fat and lean edges in §5 and bound triangles supported on a matching in Proposition 11. They credit an independent antecedent to [Zelinka (1983), p. 237](https://www.dml.cz/bitstream/handle/10338.dmlcz/118169/CasPestMat_108-1983-3_2.pdf#page=9); Zelinka's literal printed problem is on the maximum **edges** for connected graphs whose neighborhoods are **trees**, a narrower class. We treat Gallai's all-wheel-free class. [Dou–Ning–Peng, 18 June 2026, Problem 1 and Theorem 1](https://arxiv.org/pdf/2606.19717#page=3) still distinguish the open all-wheel case from their exact result when only wheels on at least five vertices are forbidden. These sources do not make a limit or replication-template claim. The regular-graph conjecture of Füredi–Goemans–Kleitman is separate.

## 1. Exact replication criterion

Take a nonempty finite wheel-free graph \(F\) with edges partitioned into \(L\) and \(H\). Write \(N_L(v)\) and \(N_H(v)\) for its two neighbor sets. Call the partition admissible if \(L\) is triangle-free and, for every vertex \(v\), each connected component \(C\) of the forest \(H[N_L(v)]\) has at most one \(L\)-edge to \(N_H(v)\). Both the attachment count and the components in this condition depend on \(v\).

For an integer \(m\ge1\), replace each \(v\) by clones \(v_1,\ldots,v_m\). For \(vw\in L\) join every pair of clones, and for \(vw\in H\) join only \(v_i\) to \(w_i\). The replicated graph is wheel-free for any one \(m\ge2\) if and only if the partition is admissible, in which case it is wheel-free for all \(m\). It has
\[
 m^2 t_1(F;L,H)+m\,t_{\ge2}(F;L,H)
\]
triangles, where the subscripts count the number of \(H\)-edges in a base triangle.

Indeed, three \(L\)-edges forming a triangle would give \(K_{m,m}\) in the neighborhood of a clone of one of its vertices. If \(L\) is triangle-free, the neighborhood of \(v_i\) has a central forest on sheet \(i\), identical to \(F[N_F(v)]\). For each \(j\ne i\), it has a copy of the forest \(H[N_L(v)]\) on sheet \(j\). There are no edges between distinct noncentral sheets: such an edge would have to be in \(L\) and join two \(L\)-neighbors of \(v\). All edges between an off-sheet component and the central sheet are exactly its \(L\)-attachments to \(N_H(v)\) in sheet \(i\). Thus at most one attachment per component suffices for acyclicity. If a component has two attachments, they must hit distinct \(N_H(v)\)-vertices because otherwise the original neighborhood already has a cycle. The path between the two heavy neighbors through the component in the central sheet and the corresponding path in another sheet have disjoint interiors, forming a cycle. This proves necessity. The triangle formula follows because exactly one \(H\)-edge makes its two sheet indices equal with the third free; two or more \(H\)-edges force all three indices equal.

## 2. Template approximation with arbitrarily small triangle loss

Fix \(\varepsilon>0\). For a wheel-free graph \(G\) on \(n\) vertices let \(d(e)\) be the original number of triangles on \(e\). The forest condition gives
\[
 \sum_e d(e)=3t(G)=\sum_v e(G[N_G(v)])\le \sum_v |N_G(v)|\le n^2 .
\]
Choose integers \(K,J\ge2\) with \(1/J+1/J+4/K\le\varepsilon\). Among the \(J\) disjoint intervals \((K^j,K^{j+1}]\), \(0\le j<J\), there is one for which the sum of \(d(e)\) on edges in the interval is at most \(n^2/J\). Set \(C=K^j\) for this interval. Delete those edges and mark edges of original codegree at most \(C\) as \(L\), and those of original codegree greater than \(KC\) as \(H\). In particular \(|H|\le n^2/(KC)\).

The subgraph of \(L\)-edges has \(O(n^2)\) triangles, uniformly over \(G,n,C\). By the ordinary triangle removal lemma (for example [Fox, *A new proof of the graph removal lemma*, Ann. Math. 174 (2011), Theorem 1](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p17-p.pdf#page=1)), for all sufficiently large \(n\) it can be made triangle-free by deleting at most \(n^2/(J K^J)\) light edges. Uniformity follows by fixing \(J,K\) before \(n\), and the \(O(n^2)\) triangle bound implies the removal lemma's small-cubic-count hypothesis. These deletions destroy at most \(n^2/J\) triangles of the whole graph since each deleted edge had original codegree at most \(C\le K^J\).

It remains to trim attachments. Work in the one graph \(G'\) obtained so far. For each \(v\) contract the tree components of \(H[N_L(v)]\) in the neighborhood forest of \(v\). The resulting graph is still a forest (in particular no parallel edges), and the bipartite graph consisting of these component vertices, the \(N_H(v)\)-vertices and their light attachments is a forest as well. If it has \(r\) nonisolated component vertices then its \(\sum_C d_C\) attachment edges number at most \(r+|N_H(v)|\), where \(d_C\) is the light attachment count of \(C\). In particular \(\sum_C(d_C-1)_+\le |N_H(v)|\). For this \(v\) mark all but one attachment at each component having any attachments. Do this for every vertex in \(G'\), and delete the union of the marked light edges. There are at most \(\sum_v |N_H(v)|=2|H|\) deletions, destroying at most \(2C|H|\) triangles. The admissibility condition now holds: for any \(v\), \(N_L(v)\) can only shrink, its heavy components can only split, and their attachment edges can only disappear. We retain all vertices.

Finally the surviving triangles with at least two heavy edges number at most \(2|H|\). Such a triangle is counted at a vertex incident with two of its heavy edges, and at that vertex the pairs of heavy neighbors giving triangles form edges of the original neighborhood forest induced on \(N_H(v)\). Summing the upper bound \(|N_H(v)|\) proves the claim. There are no surviving all-light triangles. Hence the final admissible template \(F\) satisfies
\[
 t_1(F;L,H)\ge t(G)-\frac{2n^2}{J}-(2C+2)|H|
 \ge t(G)-\varepsilon n^2.
\]

## 3. Consequences and weighted form

Set \(\gamma_*=\sup t_1(F;L,H)/|V(F)|^2\) over finite admissible templates. For a fixed template with \(s\) vertices, replicate with \(m=\lfloor n/s\rfloor\) and add isolated vertices to reach order \(n\). This gives \(\liminf_n t(n)/n^2\ge t_1(F;L,H)/s^2\). Taking the supremum gives the lower inequality. Applied to extremal \(n\)-vertex graphs, §2 gives \(\limsup_n t(n)/n^2\le\gamma_*+\varepsilon\) for every \(\varepsilon>0\). Thus \(\gamma=\gamma_*\), with \(2/15\le\gamma\le 1/7.02\) already supplied by the cited earlier theorems.

Equivalently one can take the supremum over admissible templates and over probability weights \((x_v)_{v\in V(F)}\) of the objective
\[
 \sum_{\substack{\{u,v,w\}\text{ a triangle of }F\\uv\in H,\;uw,vw\in L}}
 \min(x_u,x_v)x_w,
\]
once per triangle with its unique heavy edge \(uv\). The unweighted formula is the special case \(x_v=1/s\). In the other direction replicate with \(v_i\) for \(1\le i\le\lfloor n x_v\rfloor\), taking an induced subgraph of the uniform \(n\)-sheet replication, then pad with isolated vertices. Each displayed term is the limit of \(\min(\lfloor nx_u\rfloor,\lfloor nx_v\rfloor)\lfloor nx_w\rfloor/n^2\) and the graph is still wheel-free. This proves the weighted equality. No claim is made that templates of a bounded size attain the supremum, or that the problem of evaluating this supremum has been solved.