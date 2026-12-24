# A runner without a hideout

Research draft. We answer [Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, Question 11.3](https://arxiv.org/pdf/2302.00352#page=49) negatively already at radius one, and also answer the converse question in [§5.5](https://arxiv.org/pdf/2302.00352#page=26) on bounded symmetric difference. We do not assert an answer at each larger fixed radius.

## 1. Statement

We use the partition convention of [Toruńczyk, §5.1](https://arxiv.org/pdf/2302.00352#page=19). A $k$-flip of a finite simple graph $G$ partitions the vertices into at most $k$ parts and, for each unordered pair of parts including a repeated part, keeps or complements adjacency between them, not creating loops. In the radius-one game, the runner starts on a vertex of choice. The initial graph is $G$. In each round the flipper announces a $k$-flip of **the original graph**. The runner then moves by at most one edge of **the previous graph** and loses if the destination is isolated in **the announced graph**, which now becomes current. The least winning width for the flipper is $\mathrm{fw}_1(G)$.

By [Definition 5.15](https://arxiv.org/pdf/2302.00352#page=22), a $(1,k,d)$-hideout is a set $U$ of more than $d$ vertices such that in every $k$-flip, at most $d$ vertices of $U$ have closed radius-one ball meeting $U$ in at most $d$ vertices. In other words at most $d$ vertices have degree less than $d$ in the resulting graph induced on $U$. Such a set implies $\mathrm{fw}_1(G)>k$ by Lemma 5.16. Question 11.3 asks, for a fixed radius $r$, whether boundedness of $\mathrm{fw}_r$ on a class is equivalent to exclusion of $(r,k,k)$-hideouts for some fixed $k$.

**Theorem.** There is a hereditary class of bipartite graphs with all three properties:

* unbounded $\mathrm{fw}_1$;
* no $(1,12,d)$-hideout for **any** integer $d\ge1$;
* symmetric difference at most four: in every induced subgraph with at least two vertices, two distinct vertices have open neighbourhoods differing on at most four vertices.

The runner argument uses the familiar same-part preservation of disagreements from Toruńczyk's near-twin bound; see also [Eppstein–McCarty, *Geometric Graphs with Unbounded Flip-Width*, §5](https://arxiv.org/pdf/2306.12611#page=6). The point is that we alternate between **two different kinds of sets of possible next moves**, not a subgraph in which every pair of rows is far apart.

## 2. The graph

For each $t\ge1$, take a set $B$ partitioned into $t$ blocks $B_1,\ldots,B_t$ of size $t$. The other side is
$$
 A=\bigsqcup_{i=1}^t A_i,\qquad
 A_i=\{a_{i,b}:b\in B\}.
$$
The complete adjacency rule is
$$
 N(a_{i,b})=B_i\cup\{b\}.
$$
Thus each row consists of a whole block and at most one extra entry. Take all these graphs and their induced subgraphs.

## 3. Escape

Fix $k\ge1$ and $t\ge 2k+4$. The runner maintains that the open neighbourhood of the current vertex in the current graph contains one of the following:

* $k+1$ vertices of $B$, or
* $k+1$ vertices of $A$ from pairwise distinct $A_i$.

This holds initially at any vertex of $A$. After the flipper's announcement take two of the indicated possible destinations in the same part of the announced partition. Their disagreements on the opposite side are exactly as in the original graph, since flipping changes the two entries together.

If the two are $b,b'\in B$, then for every $i$ with $b,b'\notin B_i$, they disagree at $a_{i,b}$. Thus between them they have neighbours in at least $t-2$ different $A_i$ in the announced graph. One of them has neighbours in at least $k+1$ different $A_i$.

If they are $a_{i,b}$ and $a_{j,b'}$ with $i\ne j$, they disagree at all vertices of $B_i\setminus\{b'\}$ and $B_j\setminus\{b\}$. Thus one of them has at least $t-1\ge k+1$ neighbours in $B$ in the announced graph.

Move to the indicated one by an edge of the previous graph. The invariant continues and the new vertex is not isolated. This proves unboundedness.

## 4. Excluding every hideout at width twelve

Work in any induced subgraph, and take any set $U$ of $s>d$ of its vertices. The calculation is entirely on $U$: a partition there extends arbitrarily to all other vertices, which cannot affect the closed radius-one balls restricted to $U$ for centres in $U$. For $d=1$ isolate two vertices by giving them singleton parts and grouping all other vertices by their two adjacency bits to the chosen pair. This needs at most six parts.

Suppose $d\ge2$. Write $a_i=|U\cap A_i|$, $a=|U\cap A|$, $b=|U\cap B|$. Choose the five largest $a_i$ (all if fewer). Partition $U$ using the selected $A_i$ and $B_i$ separately, together with the remaining $A$-side and the remaining $B$-side. This uses at most twelve parts. Delete each of the five corresponding complete blocks by flipping, changing no other pairs. Write $J$ for this bipartite graph on $U$, calling a vertex low if its degree in $J$ is less than $d$. Every selected $A_i$ consists of low vertices, since only the extra entry can remain.

If there are more than $d$ low vertices we are done. Otherwise the sum of the five largest $a_i$ is at most $d$, so each unselected $a_i$ is at most $d/5$. We claim $s<2d$ under this assumption. For $d\ge5$ we have
$$
 d(s-d)\le 2e(J)\le 2(a+(d/5)b)\le (2d/5)s.
$$
The edge bound counts all possible extra entries and all surviving blocks. Thus $s\le5d/3$. For $2\le d<5$, every unselected $a_i$ is zero, so $a\le d$ and $e(J)\le a$. The only issue for $s\ge2d$ would be at least $d$ high vertices, all on the $B$-side; they alone require at least $d^2>d$ edges. This proves the claim.

There is at least one high vertex because $s>d$. Since $s<2d$, high vertices can occur on only one side. The opposite side has at least $d$ vertices, necessarily low, so it has exactly $d$ vertices and every vertex of the high side is high. Thus $J$ is complete bipartite. Toggle all cross pairs in the flip prescription; this uses the **same partition**, already respecting the sides. This alternative single flip of the original graph makes $U$ independent. We have found more than $d$ low vertices in a suitable flip in every case.

## 5. Symmetric difference

Finally consider any induced subgraph on $U$ of size $s\ge2$. If it contains two vertices from the same $A_i$, their open neighbourhoods differ on at most two entries. Otherwise the complete blocks contribute at most $b$ edges total and the extra entries at most $a$, so there are at most $s$ edges. For $s\ge4$ there must be two vertices of degree at most two, as $3(s-1)>2s$. Their neighbourhoods differ on at most four entries. Smaller orders are immediate. This proves the last assertion and completes the counterexample. $\square$
