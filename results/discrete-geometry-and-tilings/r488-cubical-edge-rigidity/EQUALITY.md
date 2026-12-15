# Equality in the cubical edge bound, in dimension at least five

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r488.md). This is not peer review or formal verification.

Proposed proof, pending external review. The [dimension-four companion](FOUR.md) supplies the remaining case by a separate determinant argument.

**Prior-work distinction.** Folkerts's [6 December Palomar record](https://delphi.science/r/palomar/PALOMAR-2026-12-06-000027) and [Lean statement inventory](https://github.com/caiusfolkerts/cubical_lower_bound/tree/99eebcc7ea45b1bc2638160db1100941a4ff77a9#main-results) establish the numerical bounds and that stacking attains them. The claim under review here is the **converse** in dimension at least five: that equality forces combinatorial stacking. The numerical lower bound and attainment are not novelty claims.

**Theorem.** Let $D\ge5$, $d=D-1$. Let $X$ be a finite pure cubical $d$-complex with the common-face intersection property, ridge-connected facets and vertex links which are simplicial normal pseudomanifolds without boundary. In particular one can take the boundary of a convex cubical $D$-polytope, or a cubical homology $d$-sphere with the usual link conditions. Write $V$ and $E$ for the numbers of vertices and edges. Then
$$
 2E-(D+1)V+2^D=0
 \quad\Longleftrightarrow\quad X\text{ is combinatorially stacked}.
$$
Here stacked means obtained from the boundary of the $D$-cube by repeatedly replacing one facet with the rest of the boundary of a fresh $D$-cube, attached along just that facet (capping). This is a combinatorial statement, not a claim that a particular geometric realization admits a sequence of geometric uncappings.

The lower bound is in the [edge theorem](PROOF.md), and the reverse implication is the usual capping count of [Jockusch, §3](https://link.springer.com/content/pdf/10.1007/BF02189315.pdf#page=4). Each step adds $2^{D-1}$ vertices and $(D+1)2^{D-2}$ edges. The dimension restriction is important: [Jockusch, §4 Remark 4](https://link.springer.com/content/pdf/10.1007/BF02189315.pdf#page=4) notes nonstacked equality examples in dimension three. [Klee, Corollary 3.5](https://arxiv.org/pdf/0910.0042#page=8) gives a numerical consequence of having stacked links for even-dimensional Eulerian cubical complexes. Our direction is from edge equality to stacked links and then to combinatorial capping. [Schwartz's 2004 thesis, §2.8, p. 33](https://webdoc.sub.gwdg.de/ebook/dissts/Berlin_TU/Schwartz2004.pdf#page=45) separately expects such a characterization of the capped polytopes in dimension at least four; the present proof treats dimension at least five, and the companion treats dimension four. Both concern exact equality in the unrounded edge bound. No higher-index cubical equality classification is asserted; compare [Adin–Kalmanovich–Nevo, §6](https://arxiv.org/pdf/1801.00163#page=11).

## 1. A local defect inequality

Fix a vertex $v$, write $L=\operatorname{lk}_X(v)$ and $n=f_0(L)$. We claim
$$
 0\le g_2(L)=f_1(L)-dn+\binom{d+1}2
     \le 2E-(D+1)V+2^D.                                          \tag{1}
$$
The first inequality is the simplicial lower bound theorem. To prove the other, choose a facet $F$ of $X$ through $v$. Use the full directed system (3) of the [edge proof](PROOF.md) with its $2^D$ scalar pins:
$$
 y_z=a_z\cdot\alpha_w\quad(w\to z),\qquad
 y_u=b_u\cdot\alpha_u=0\quad(u\in F).
$$
Here $a_z,b_u\in\mathbb R^D$ are generic and each undirected edge gives two rows. The pinned system has full column rank by the propagation lemma, so the right side of (1) is the dimension of its row dependency space.

Write $P$ for the $d$ vertices of $L$ corresponding to the edges of $F$ at $v$. Take initially only the pins, rows for arrows within $F$, and rows $w\to v$ for $w\in L\setminus P$, identifying link vertices with neighbors of $v$. On their common kernel $\alpha_w=0$ for $w\in P$, and each $\alpha_w$ for $w\in L\setminus P$ lies in $a_v^\perp$, of dimension $d$.

For each edge $wu$ of $L$ not entirely in $P$, take the difference of the rows for $w\to z(wu)$ and $u\to z(wu)$, where $z(wu)$ is opposite $v$ in the corresponding square. On the current kernel these differences involve only the $n-d$ vectors in $a_v^\perp$, hence have rank at most $d(n-d)$. These $f_1(L)-\binom d2$ differences use disjoint pairs of row indices, none in the initial list: the opposite vertices are distinct and outside $F$, since a common face containing a diagonal of a square must contain the whole square. Each independent dependency among the restrictions of these differences extends to an independent row dependency of the full pinned matrix. Indeed, a functional vanishing on the current kernel belongs to the span of the initial rows, and projecting back to the fresh row indices recovers the original coefficients. Thus there are at least
$$
 f_1(L)-\binom d2-d(n-d)=g_2(L)
$$
dependencies, proving (1).

In the equality case, all links are stacked simplicial spheres by [the equality clause in the simplicial lower bound theorem, Klee–Novik, Theorem 3.1](https://arxiv.org/pdf/1409.5094#page=8), since $d\ge4$.

## 2. The local clique trees

For the remainder suppose all vertex links are stacked simplicial spheres. A stacked $(d-1)$-sphere is the boundary of a simplicial $d$-ball made by gluing $d$-simplices one at a time along boundary facets with a new vertex each time. These facts about such a filling will be used:

* Its maximal simplices are exactly the maximal cliques of the boundary graph, each of size $d+1=D$. All cliques of size at most $d-1=D-2$ are boundary faces.
* A size-$d$ subset of a maximal clique is in one maximal clique if it is a boundary face and two otherwise. Joining the maximal cliques along these internal size-$d$ subsets gives a tree. The maximal cliques containing any given face of the ball form a connected subtree.
* If the boundary has $n$ vertices, there are $n-D+1$ maximal cliques and $n-D$ internal size-$d$ subsets.

Indeed all faces of dimension at most $d-2$ stay on the boundary. At each step the new vertex is adjacent precisely to the $d$ vertices of the gluing facet in the previous graph, so the new cliques involving it are precisely the corresponding simplex and its subfaces containing that vertex. All old maximal cliques survive. The new simplex is a leaf in the tree; any old face it contains also lies in its parent. This proves the facts by induction.

In a vertex link $L_v$, regard its vertices as edges at $v$. A maximal clique $C$ is thus a set of $D$ edge directions. It specifies all their coordinate faces of dimension at most $D-2$ at $v$ in $X$. The size-$d$ subsets which are not boundary faces of the simplicial filling are called missing at $v$.

## 3. Integrating directions to cube charts

Order the $D$ edges of $C$ arbitrarily. Move from $v$ along direction $i$ to $w$. At $w$ use the same edge reversed as direction $i$; every other direction $j$ is transported to the opposite edge of the square of $i,j$. These directions are distinct: a pair of incident edges is in at most one square by the common-face property. They form a clique because each triple $i,j,k$ belongs to a $3$-cube at $v$, by $3\le D-2$. Thus a move produces another ordered maximal clique.

The moves are involutions and commute. For directions $i,j$, the endpoints and the resulting $i,j$ directions agree by their square. The transported direction $k$ agrees in either order by the same $3$-cube of $i,j,k$. Starting at $v$ gives an assignment of a vertex of $X$ and an ordered clique to every bit string in $\{0,1\}^D$. Each subcube of dimension at most $D-2$ maps isomorphically to a face of $X$: at one corner its directions specify such a face, and moving within it uses its own squares and edges. This produces a **chart**, disregarding the choice of initial corner and ordering. Conversely a chart containing a specified vertex with a specified clique is determined up to those choices, by the move rule.

In fact the chart has distinct vertices. Suppose two different bit strings have the same image and choose such a pair at minimum positive distance $r$. Then $r>D-2$. Split their differing coordinates into two nonempty groups of sizes at most $D-2$. At the intermediate bit string reached by flipping the first group, the coordinate faces toward the two endpoints have disjoint directions. Their images are faces of $X$ containing the intermediate vertex and also the coinciding endpoint vertex, distinct from the intermediate one by minimality. Their common face would then contain an edge at the intermediate vertex, contrary to the disjoint directions. In particular each chart contributes exactly one clique at each of $2^D$ different vertices, and distinct chart faces of dimension at most $D-2$ have distinct images within that chart.

## 4. Panels and their adjacency graph

Call a $(D-1)$-face of a chart a panel. Its size-$d$ direction set at a corner $v$ is either a boundary face of the simplicial filling of $L_v$ or missing there.

* In the first case the directions specify an actual facet of $X$. The moves internal to the panel follow that facet, so the same is true at every corner. Such panels correspond bijectively to the facets of $X$, since a boundary size-$d$ set is contained in a unique maximal clique in the link.
* Otherwise it is missing at every corner: if present at one corner the previous case would apply. At $v$ there is exactly one other maximal clique containing the panel directions. Its chart is distinct, by vertex injectivity, and has a panel matched to the first one by identifying the corners at $v$ and their $d$ directions. Internal moves only use the directions in the panel, so they give the same vertices and the same faces of dimension at most $D-2$ in $X$ on both panels. At any of those vertices the two maximal cliques are still distinct, since a clique there determines its whole chart. Consequently these are exactly the two choices at every corner. The matching does not depend on where it was initiated and is reciprocal.

Take a graph with charts as nodes, one edge for every matched pair of missing panels. Multiple edges are counted separately. At each $v$ the subgraph formed by the charts through $v$ and the edges matching panels through $v$ is exactly its local clique tree from §2. Moreover each edge of $X$ lies in some chart. As $X$ is connected, the chart graph is connected.

Let $m$ be its number of nodes and $r$ its number of edges. The local counts of §2, with $n_v=\deg_X(v)$, give
$$
 2^D m=\sum_v(n_v-D+1)=2E-(D-1)V,\qquad
 2^{D-1}r=\sum_v(n_v-D)=2E-DV.
$$
The second count uses the $2^{D-1}$ distinct vertices per matched panel. Hence
$$
 2E-(D+1)V+2^D=2^D(r-m+1).                                      \tag{2}
$$
Thus under edge equality the chart graph is a tree, in particular without multiple edges.

## 5. Removing leaves

For any face $H$ of $X$ of dimension at most $D-2$, the charts containing $H$ are connected by matches through $H$. Indeed, choose $v\in H$. In the clique tree at $v$ these charts are exactly the maximal cliques containing the directions of $H$ at $v$ (the empty set if $H$ is a vertex). They form a connected subtree by §2. Each joining size-$d$ subset on this subtree contains the directions of $H$, so the corresponding panel match contains the actual chart face for $H$. In particular one cannot have extra identifications of lower faces away from the matched panels.

Root the chart tree and build it outwards, attaching one new $D$-cube at a time along the panel matched to its parent. The other vertices of the new cube have not occurred in the built portion: otherwise the connected subtree for such a vertex would force the match to the parent to contain it. The same argument identifies every shared lower face along the matching panel. Equivalently, a leaf meets the rest only along its match. This is exactly iterated combinatorial capping. At the end the unmatched panels correspond bijectively to the facets of $X$, and all lower faces are identified precisely as in $X$ by the connectivity just proved. They all occur on the boundary, since every lower face of $X$ is in some facet and moves inside that facet give the corresponding chart subface. This identifies the resulting boundary with $X$ and proves the theorem.
