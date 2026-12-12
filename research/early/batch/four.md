# The next term from four extra items onward

Use the model and reduction in [the main proof](PROOF.md). Fix $s\ge4$ and let $R=\sqrt{(s-1)k}$, $m-k\ge R$, $k\to\infty$. Write $W_s(r)$ for the minimum of $\sum_{a\in V}c_a$ over simple graphs on $V$ with at least $r$ edges and vertex costs $0\le c_a\le1$ satisfying
$$
     \sum_{a\in U} c_a\ge e_G(U) \qquad(|U|\le s-1),                 \tag{1}
$$
where $e_G(U)$ counts induced edges. Then
$$
 N(m+s,k,m)=m+k+2R+(1+o(1))W_s(R).                                \tag{2}
$$
In particular
$$
     W_4(R)\sim\tfrac43\sqrt R, \qquad W_5(R)\sim2\sqrt R .
$$
Thus the corrections for four and five extra items have order $k^{1/4}$. The [bounded-error proof](sharp.md) determines these corrections up to an additive constant. See [the graph estimates](orders.md) for higher excesses.

## Facts about the auxiliary minimum

One can discard extra edges and isolated vertices so the minimum exists. Put $W=W_s(R)$. By (1), vertices of cost below $1/2$ are independent and no vertex has two such neighbors. Thus discarding these vertices loses at most $2W$ edges and leaves at most $2W$ vertices. It follows that $W=\Omega(\sqrt R)$. On the other hand $W=O_s(R^{1-1/(s-1)})=o(R)$ by the high-girth graph in the main proof with all costs one. Condition (1) is preserved under disjoint unions.

For any $D=o(R)$ one may supply $D$ edges at cost $o(W)$ on $o(W)$ vertices, even with all costs one. Indeed in the pruned graph with $a\le2W$ vertices and $M\ge R-2W$ edges, a uniformly chosen subset of $1+\lceil a\sqrt{D/M}\rceil$ vertices spans at least $D$ edges in expectation for large $R$. Take an appropriate such subset and raise all costs to one. In particular we may use an auxiliary graph with any prescribed $R+O_s(1)$ edges, $O(W)$ vertices and cost at most $W+o(W)$ by pruning and then replacing missing edges in a disjoint graph.

## Construction

Set $j=\lfloor R\rfloor$, $t=j+s$, $v=k+t$ and $q=\lfloor(t-1-2(s-1))/(s-1)\rfloor$, so $v/q=R+O_s(1)$. Choose the preceding graph $G$ with $\lceil v/q\rceil$ edges, $a=O(W)$ vertices, and costs $c_i$. Take a second graph $F$ of girth at least $s$ on $b=o(W)$ vertices with at least $a$ edges using the main proof, padding to $b\ge s$. Use $b$ individual items, and for each vertex $i$ of $G$ form a primary group of $w_i=1+\lfloor(1-c_i)q\rfloor$ items. The remaining items go into $p=\lceil(v-b-\sum_i w_i)/q\rceil$ nonempty bulk groups of size at most $q$. This is possible since $a=o(R)$.

Use private servers on the other $m-k-j$ items. On the $v$ items use the following servers.

* Put a tree inside each primary and bulk group as before.
* Use one triple per primary group, consisting of a designated member and the two individual items on an assigned edge of $F$, with assignments injective.
* Use one triple per bulk group with a designated member and a designated item of each primary group at the ends of its assigned edge of $G$, again injectively.
* Select $s$ individual items. For each other individual item use a server storing it with the $s$ selected items.

The number of active servers is $v-s$. To check Hall, complete all partly included groups as in the main proof. Let $i$ individual items, a set $U$ of primary groups and $l$ bulk groups be present. If $i\ge s$ the individual items already give deficiency at least $s$, and each group adds nonnegative deficiency. Otherwise at most $i$ primary triples are present, since $F$ spans at most $i$ edges on these items. Thus a violation would imply $|U|\le s-1$ and
$$
           l\le s-1-|U|+e_G(U).
$$
Hence its item count is at most
$$
 i+|U|+q\left(l+|U|-\sum_{u\in U} c_u\right)
 \le 2(s-1)+(s-1)q<t
$$
by (1). The total storage is
$$
 m+k+j+p+a+(s-1)(b-s)
 \le m+k+2R+W+o(W),
$$
by the choice of group sizes.

## Necessity

In an optimum use the main reduction. Write $h$ for the number of tree components, $z$ for the total **size** of nontree components, $E$ for their total edge excess, $B$ for the sum of server size minus three on servers of size at least three, and $j,t,v$ as there. Then
$$
 N\ge m+k+j+h-E-s+B,\qquad h-E\ge(s-1+E)k/(j+s-1).
$$
The upper bound forces $E=0$ eventually by arithmetic-geometric means, $j\sim h\sim R$, and $B=O(W)$. Write $Q=(t-1)/(s-1)$ and $w_i$ for the tree sizes. Always include all nontree components in Hall tests. For any set $U$ of tree indices,
$$
 z+\sum_{i\in U}w_i\ge t \quad\Longrightarrow\quad
 e_*(U)\le |U|-s,                                                   \tag{3}
$$
where $e_*$ counts servers of size at least three using only those trees and nontree components. In particular $z\le t-1$ and any $s-1$ trees have total size at most $(s-1)Q$. Thus in
$$
 T=\sum_i(1-w_i/Q)=h-(v-z)/Q
$$
the negative terms have bounded total magnitude. Since $j+(v-z)/Q\ge2R-O_s(1)$, we have
$$
 T=O(W),\qquad N\ge m+k+2R+T-O_s(1).
$$

Fix $0<\epsilon<1/(4s)$, call a tree heavy if $w_i\ge(1-\epsilon)Q$, and light otherwise. The light count $a$ is $O_{s,\epsilon}(W)=o(R)$. Any $s$ heavy trees exceed the threshold in (3). There are $h-s-O(B)$ triples, and all but $O(a)$ of them meet exactly two distinct light trees and one heavy tree. To see this, consider the following cases.

* No triple can avoid light trees, since its tree indices can then be padded to $s$ heavy ones.
* At most $a$ triples avoid heavy trees, by testing all light trees with any $s$ heavy trees.
* Each light index can be the sole light index of at most one triple. Two such triples involve at most four heavy indices, and padding to $s$ heavy indices contradicts (3).

Make the indicated pairs of light trees into edges. On any $i\le s-1$ light vertices there are at most $i$ edges including multiplicities. Otherwise $i+1$ triples could be padded to $s$ heavy indices in (3). In particular double edges form a matching, so removing duplicates loses only $O(a)$ edges. The resulting simple graph has $R-o(R)$ or more edges.

For a set $U$ of $i\le s-1$ light indices spanning $e$ edges, take the heavy indices used by the corresponding triples and pad to $s-1-i+e$ distinct heavy indices. The combined deficiency is at most $s-1$, so by (3)
$$
 \sum_{u\in U}(1-w_u/Q)\ge e-(s-1)\epsilon.
$$
Raising each light cost $1-w_i/Q$ by $(s-1)\epsilon$, capped at one, enforces (1). Indeed either some member gains the entire increment or all reach one. To avoid a loss proportional to $\epsilon a$, first discard vertices with original cost below $1/3$. These form an independent set with at most one such neighbor at each vertex by the same inequality on pairs and triples. This costs $O(a)=o(R)$ edges. At most $3(T+O_s(1))=O_s(W)$ vertices remain. The increased costs therefore total at most $T+O_s(1)+O_s(\epsilon W)$. Supply missing edges on a disjoint graph as above at cost $o(W)$ for fixed $\epsilon$. This proves $W\le T+O_s(\epsilon W)+o(W)$. Letting $\epsilon\downarrow0$ proves (2).

## Evaluating the first two constants

A complete bipartite graph with parts of size $\lceil\sqrt R\rceil$ suffices for $s=4$ with costs $2/3$, and for $s=5$ with costs one. In either case prune costs below $1/2$ as above to leave $O(\sqrt R)$ vertices and $R-O(\sqrt R)$ or more edges.

For $s=4$, at every nonisolated vertex mark an edge to a cheapest neighbor, then delete all marked edges simultaneously. On any remaining edge $ij$, the two stars on three vertices arising from the two marked neighbors give $2c_i+c_j\ge2$ and $c_i+2c_j\ge2$ by (1). Thus $c_ic_j\ge4/9$. Indeed if $c_i\le c_j$ and $c_i<2/3$, then $c_i c_j\ge2c_i(1-c_i)\ge4/9$ since $c_i\ge1/2$. Every vertex lying on a triangle has cost one by (1).

For nonnegative $x_i$ of sum one, maximize $\sum_{ij\in E} x_i x_j/(c_i c_j)$ on the remaining graph, choosing a maximizer of minimum support. The support is a clique since mass can be shifted between two nonadjacent positive coordinates to eliminate one without decreasing the expression, by linearity. On a two-vertex clique the expression is at most $9/16$. On larger cliques it is below $1/2$ by the triangle condition. Taking $x_i$ proportional to $c_i$ therefore gives
$$
 R-O(\sqrt R)\le (9/16)W^2.
$$

For $s=5$, every vertex on a four-cycle costs one. The edges lying on no four-cycle form a four-cycle-free graph on $a=O(\sqrt R)$ vertices, so there are $O(a^{3/2})=o(R)$ such edges by counting two-edge paths between each pair at most once and applying Cauchy-Schwarz. The subgraph on $b\le W$ vertices of cost one has at least $R-o(R)$ edges. No edge belongs to two triangles, since four vertices would span at least five edges. Thus the endpoints of every edge have degree sum at most $b+1$. Summing this over edges and applying Cauchy-Schwarz to the degree sequence gives at most $b(b+1)/4$ edges. Hence $W\ge(2-o(1))\sqrt R$ as required. $\square$
