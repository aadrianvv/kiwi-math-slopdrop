# Birkhoff–Lewis at planar branchwidth four: degree reduction and the sharp lower bound

Independently checked research draft, 17 December 2026; priority remains provisional. This short proof is separate from the [sphere-cut conditional-signature proof](birkhoff-lewis-planar-branchwidth-four.md).

**Theorem.** Let \(G\) be a finite loopless planar graph with branchwidth at most four, with chromatic polynomial \(P_G\). Then
\[
 P_G(4+x)\in\mathbb Z_{\ge0}[x].
\]
In addition, for \(n=|V(G)|\ge3\) and every real \(q\ge4\),
\[
                 P_G(q)\ \ge\ q(q-1)(q-2)(q-3)^{n-3}.        \tag{1}
\]
This is the stronger lower-bound form of the Birkhoff–Lewis conjecture, [Birkhoff and Lewis, *Chromatic Polynomials* (1946)](https://www.jstor.org/stable/1990348), on the stated class only; see [Thomassen §1](https://backend.orbit.dtu.dk/ws/portalfiles/portal/128128632/5.col.no.sep.3_third_postscript.pdf#page=3) for the exact formulation. Equality is attained by stacked triangulations, which have branchwidth at most four (a treewidth-three decomposition gives that bound). The theorem does not prove a global planar inequality. The coefficient statement is not inferred from (1).

## 1. The planar branchwidth-four degree lemma

Every nonempty loopless planar graph of branchwidth at most four has a vertex with at most four distinct neighbors. Suppose to the contrary that every vertex has at least five distinct neighbors. Work in a connected component, with a plane embedding. Duplicate every bridge by an adjacent parallel copy, without changing the distinct-neighbor degrees. This does not increase branchwidth beyond four: replace the old leaf for a doubled edge by a cherry of its two copies, where only cuts separating one copy from the other are new and those middle sets have at most two endpoints. The embedded graph is now connected and bridgeless. By the sphere-cut theorem it has an edge branch decomposition of width at most four in which each middle set is crossed by a separating noose. See [Dorn–Penninkx–Bodlaender–Fomin](https://research-portal.uu.nl/en/publications/efficient-exact-algorithms-on-planar-graphs-exploiting-sphere-cut-decompositions-3/) and the explicit bridgeless multigraph statement used in [Nöllenburg et al., Appendix B.2, pp. 24–25](https://www.cg.tuwien.ac.at/research/publications/2023/noellenburg-2023-pga/noellenburg-2023-pga-paper.pdf#page=24).

Root the decomposition tree at any edge-leaf \(e_0\). The proper subtree with all other leaves contains an interior vertex, namely any vertex not incident with \(e_0\): all its incident edges are in that subtree. Here a graph vertex is interior to an edge set if it is incident there and has no edge outside it. Choose a lowest subtree \(F\) with an interior vertex. It is not a single leaf, and neither of its two child subtrees has an interior vertex. Therefore the incident vertex set of each child is exactly its middle set, and has size at most four.

Let \(p\) be the number of vertices of \(F\) on its middle set and \(h\) its number of interior vertices. Every interior vertex belongs to the two child endpoint sets: otherwise it would be interior to its sole child. Every boundary vertex belongs to at least one child. Thus
\[
                          p\le4,\qquad p+2h\le8.
\]
But an interior vertex has at least five distinct neighbors all in \(F\), so \(p+h\ge6\). These inequalities force \(p=4,h=2\). Both interior vertices have all other five vertices of \(F\) as neighbors. Consider the disk on the \(F\)-side of its noose, and choose any three of its four boundary vertices. Each of the two interior vertices is adjacent to all three along edges of \(F\). Place one extra vertex in the complementary disk and draw a three-edge star to these three boundary vertices there. This would give a planar \(K_{3,3}\) subgraph, a contradiction. This argument uses no orientation assumptions or triangulation. By the minor monotonicity of branchwidth, the conclusion also applies after arbitrary edge deletions and loopless contractions (parallel copies may be simplified).

## 2. Taylor coefficients from a positive contraction recurrence

Use the usual convention that a graph with a loop has zero chromatic polynomial. Choose \(v\) with \(d\le4\) distinct neighbors and simplify any parallel edges. The standard vertex recurrence (following Oxley; [Thomassen §2, equation (3)](https://backend.orbit.dtu.dk/ws/portalfiles/portal/128128632/5.col.no.sep.3_third_postscript.pdf#page=5)) is
\[
 P_G(q)=(q-d)P_{G-v}(q)+
       \sum_{\substack{S\subseteq N(v)\\ |S|\ge2}}(|S|-1)\,
               P_{G/\{vs:s\in S\}}(q).                     \tag{2}
\]
For verification, at a proper coloring of \(G-v\) with \(k\) distinct neighbor colors, \(q-k\) extensions are available. The first term contributes \(q-d\). A term indexed by \(S\) counts the given coloring once precisely if \(S\) is the entire neighbor class of one color. It must be monochromatic since those neighbors are contracted with \(v\), and no omitted neighbor can have that color since its edge to \(v\) remains. A color class of size \(|S|\) then supplies the correction \(|S|-1\), summing to \(d-k\). This proves the identity at integer \(q\), hence identically. If contraction produces a loop its term is zero. Every other term is a smaller planar graph of branchwidth at most four, and \(q-d=(4-d)+x\) has nonnegative coefficients at \(q=4+x\). Induction, including the empty and isolated-vertex cases, proves the first assertion. In particular all these polynomials are nonnegative on \(q\ge4\).

## 3. Sharp lower bound on weak triangulations and passage to all graphs

Abbreviate \((q)_3=q(q-1)(q-2)\) and \(t=q-3\ge1\). Prove the bound \((q)_3t^{n-3}\) by induction on the vertex count, treating \(n=3\) directly (any loopless simple graph on three vertices is obtained from the triangle by edge deletions, or use its explicit polynomial).

If \(G\) is a 2-connected plane block, [Fomin–Thilikos, *Dominating sets in planar graphs*, SIAM J. Comput. 36 (2006), Lemma 3.3, PDF p. 7](https://fedorvf.github.io/articles/2006/2006d.pdf#page=7) add edges on the same vertices to obtain a weak triangulation (only triangular or digonal faces), without increasing branchwidth. At each step adding a parallel edge does not change \(P\). If the added edge \(e\) is between previously nonadjacent endpoints, \(P_G=P_{G+e}+P_{(G+e)/e}\), and the contracted graph is loopless, planar, and of branchwidth at most four. The Taylor result gives its nonnegativity on the interval. Thus the original polynomial is at least that of the completion on \(q\ge4\). It is enough to prove the bound for any such weak triangulation on the same \(n\).

If two parallel edges bound a digon face, delete one. This does not change the chromatic polynomial, and maintains weak triangulation (the other edge replaces it on the nonempty side). Repeat as needed. If parallel edges remain, choose a pair: each side contains a vertex besides its two endpoints, since any side without vertices consists only of parallel edges and contains a facial digon. Split along the pair into two smaller graphs, meeting in the two endpoints and the parallel boundary edges. They share exactly a simple \(K_2\) as a coloring constraint. The quotient formula is \(P_1P_2/[q(q-1)]\), giving lower bound \((q)_3(q-2)t^{n-4}\ge(q)_3t^{n-3}\) by induction (\(n=n_1+n_2-2\)). If the weak triangulation is simple and has a separating triangle, split along it. The analogous quotient \(P_1P_2/(q)_3\) gives the desired bound exactly.

For the remaining simple triangulation, at least four vertices, take a vertex \(v\) of degree \(d\le4\) by §1. If \(d=3\), its neighbors are a triangle, so \(P_G=tP_{G-v}\) and induction applies. There is no vertex of degree less than three in a simple spherical triangulation on at least four vertices. If \(d=4\), the four cyclic neighbors \(v_1,v_2,v_3,v_4\) induce only their cycle. Any diagonal would form with \(v\) a triangle separating the two other neighbors, contrary to the current case. Set \(Q_1=P_{G/(vv_1)}\) and \(P_{ij}=P_{G/\{vv_i,vv_j\}}\). The first minor has \(n-1\) vertices and the two opposite-pair minors \(P_{13},P_{24}\) have \(n-2\); each is loopless by the cycle description (parallel edges are irrelevant). The [Birkhoff–Lewis degree-four formula, as written in Thomassen §2 equation (6)](https://backend.orbit.dtu.dk/ws/portalfiles/portal/128128632/5.col.no.sep.3_third_postscript.pdf#page=6) is
\[
                 P_G=(q-4)Q_1+(q-3)P_{13}+P_{24}.
\]
It also follows from (2) and \(P_{G-v}=Q_1+P_{13}\) by deleting/contracting the diagonal \(v_1v_3\) added on the vacant side. Here \(n-2\ge3\) (a four-neighbor vertex requires \(n\ge5\)). Inserting the lower bounds for the three smaller minors gives
\[
 P_G(q)\ge (q)_3t^{n-5}\big[(q-4)t+t+1\big]
          = (q)_3 t^{n-5}(t^2+1)\ge (q)_3t^{n-3}.
\]
All coefficients used in the comparison are nonnegative on \(q\ge4\).

Finally, at a cut vertex use \(P_G=P_{G_1}P_{G_2}/q\). If each side has at least three vertices, the two lower bounds give an extra factor \((q-1)(q-2)/t^2\ge1\) relative to (1). A side of size two is an edge and contributes \(q-1\ge t\); when both sides have size two the graph is a three-vertex path and the result is immediate. For disconnected \(G\) the polynomials multiply. If there is a component of size at least three, use its sharp bound and the bound \(t^{n_i}\) for each other component (trivial for sizes one and two, and following from the sharp bound for larger components). Otherwise all factors are \(q\) and \(q(q-1)\); as \(n\ge3\), the product is at least \((q)_3t^{n-3}\) directly. This proves (1); in particular the endpoint \(q=4\) is proved here without invoking the Four Color Theorem.

## 4. Scope and prior

The key new structural test, if priority stands, is the lowest-interior subtree and forbidden \(K_{2,3}\) with three terminal vertices on a disk boundary. It yields simple degree at most four in every minor of the given class. The polynomial recursion, planar width-preserving completion, and sphere-cut input are existing theorems; no independent credit is claimed for them. An explicit member of the class with treewidth five is the triangular prism capped at each rectangular face by a degree-four wheel center; see [the separate conditional-signature note, §6](birkhoff-lewis-planar-branchwidth-four.md#6-a-planar-branchwidth-four-example-beyond-treewidth-four). For contrast \(K_6\) has branchwidth four and \(P_{K_6}(q)<0\) for \(4<q<5\), so nonplanar graphs of the same width do not satisfy the conclusion. Targeted searches for the structural planar minimum-degree claim and for Birkhoff–Lewis or Taylor positivity at branchwidth four found no exact match, but this remains a priority screen, not proof of novelty.
