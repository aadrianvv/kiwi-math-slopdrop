# A treewidth dichotomy for counting permutation patterns

Research draft. Proposed proof, pending independent review.

## 1. Statement

View a permutation as a finite set of points with two linear orders, called $x$ and $y$. Its incidence graph $G_\pi$ joins points consecutive in at least one order. Let $\mathcal P$ be a recursively enumerable family of permutations; we do not require closure under taking patterns. In $\mathcal P$-Pattern #PPM the input is a pattern $\pi\in\mathcal P$ of size $k$ and any text permutation $\tau$. The output is the number of subsets of the text inducing $\pi$, equivalently the number of injections preserving both orders. The parameter is $k$. The restriction on inputs is a promise; deciding membership in $\mathcal P$ is not part of the task.

**Theorem.**

* If the incidence graphs of the patterns have bounded treewidth, counting is polynomial-time solvable.
* If they have unbounded treewidth, counting is $\#\mathrm W[1]$-hard under fixed-parameter Turing reductions. More explicitly, counting $q$-cliques in an $n$-vertex graph reduces to a signed sum of at most $8^k$ ordinary pattern counts, all with the same pattern $\pi\in\mathcal P$, where $\pi$ and $k=|\pi|$ depend computably only on $q$. Each text has at most $kn^4$ points. The reduction also works for counts modulo any fixed integer $m\ge2$.

The unrestricted counting problem itself reduces parsimoniously to counting $k$-cliques: form a vertex for each possible assignment of a pattern point to a text point, joining assignments for distinct pattern points with distinct text images when they respect both comparisons. This upper reduction does not need to recognize the promised family.

The polynomial side is standard [BKM]. Jelínek, Opler and Pekárek [JOP] give quantitative lower bounds for pattern classes with appropriate long path or deep tree properties. Here we prove parameterized hardness for **every** recursively enumerable family of unbounded incidence treewidth, not the same quantitative exponent. This includes the hereditary examples in [S] without the long path property when one uses, for instance, all the dyadic levels. We do not use [S] in the proof. The signed cancellations are for **counting**, not a decision-PPM hardness reduction.

## 2. Extracting a gridding with one point per occupied cell

Partition each order of $\pi$ into nonempty consecutive intervals, the $x$-blocks and $y$-blocks. The **support graph** $B$ has these blocks as its bipartition classes, with an edge for each nonempty intersection of two blocks. Call the gridding *thin* when each intersection has at most one point. The support graph has blocks, not cells, as vertices.

**Lemma 1.** For every $q$, all permutations of sufficiently large incidence treewidth admit a thin gridding whose support graph contains the $q\times q$ grid as a minor.

**Proof.** Choose a simple subcubic planar graph $W$ containing the $q\times q$ grid as a minor, for $q\ge2$. For instance, replace each grid vertex by a 4-cycle with incident edges attached at their respective compass positions. In $W$ replace every edge $uv$ by two leads $ua,bv$ and two internally disjoint two-edge paths from $a$ to $b$, with all new vertices private to this edge. The result $W^+$ is still planar and subcubic.

By the excluded planar minor theorem [RS], for sufficiently large treewidth $G_\pi$ contains $W^+$ as a minor, hence contains a subdivision of it as a subgraph. For the latter assertion, in each branch set take a tree connecting the at most three attachment vertices of the chosen inter-branch edges. Choose their median for three attachments, allowing coincidences, and a point on the connecting path for two. The paths from this centre to the attachments are internally disjoint and meet only at the centre, with zero lengths allowed. This gives the subdivision.

Colour each edge of this subdivision $x$ or $y$ according to an order in which its endpoints are consecutive, breaking ties arbitrarily. At every vertex at most two incident edges have any one colour. For each replaced edge, keep its two leads and just one of the two routes from $a$ to $b$, choosing a route whose first edge at $a$ differs in colour from the last edge of the incoming lead. One exists by the colour-degree bound. Thus we retain a subdivision $T$ of $W$ in which **every original edge path changes colour at least once**. Retain no other edges; put back every unused point of $\pi$ as an isolated vertex.

Use as $x$-blocks the components of the $x$-coloured graph on all points, and likewise for $y$. Each component is an interval in the corresponding full order, since the edges used join consecutive points. Each monochromatic component contains at most one original vertex of $W$: a monochromatic path joining distinct original vertices would have to traverse an entire original edge path.

If two distinct points belonged to the same block in each order, they would be joined by both an $x$-path and a $y$-path. Taking consecutive common vertices along the first path and the intervening subpath of the other yields a simple cycle with just two changes of colour; the two paths share no edge. But every cycle of $T$ uses at least three entire original edge paths, as $W$ is simple, and hence has at least three changes. This proves thinness, including for the full pattern, not just for selected points.

For each original vertex $v$ the two blocks containing it form an adjacent pair in $B$, and these pairs are disjoint for distinct $v$. On each edge path of $T$ read its successive monochromatic runs. Each run gives a block, and successive runs give adjacent blocks via the shared switch point. The first and last blocks lie in the respective endpoint pairs. Every internal run is its entire monochromatic component: it has no original vertex, and its two ends are degree-two switch points. Thus the internal blocks are private to that path and pairwise distinct. Contracting the endpoint pairs and then these paths gives $W$ as a minor, as required. $\square$

Conversely every support graph of $\pi$ has treewidth at most $2\operatorname{tw}(G_\pi)+1$. Split each point into an $x$ and a $y$ copy joined by an edge, retaining each order path in its own copies. A decomposition is obtained by doubling every bag. Contracting the order intervals and discarding duplicate edges gives the support graph. Thus boundedness of treewidth over thin support graphs is also a structural characterization.

## 3. Counting assignments on the support

Let a thin gridding of $\pi$ be fixed. Each block $v$ of its support graph $B$ has a finite domain $D_v$, which we order arbitrarily. Each edge $e=uv$, with $u$ an $x$-block and $v$ a $y$-block, has an allowed relation $A_e\subseteq D_u\times D_v$. We want the number of assignments of one value per block satisfying every relation.

**Lemma 2.** This number is a signed sum of at most $8^k$ uncoloured counts of $\pi$ in texts of size at most $\sum_e |A_e|$.

**Proof.** The edges of $B$ correspond bijectively to the points of $\pi$. List the edges at each block in the order of their pattern points along that coordinate. Let $J$ be the set of all successive pairs in these lists, keeping the block as part of the index. Then $|J|\le 2k$.

For $L\subseteq J$, at each block $v$ choose a tie-breaking order $\prec_v$ on its incident edges. On successive pairs of the list require the order to agree with the list unless the pair is in $L$, in which case require the reverse. This is always possible: one is orienting a path, so a linear extension exists.

Make one text point $(e,a,b)$ for each $(a,b)\in A_e$. For this construction call $e$ its colour. Give the points two strict total orders by lexicographically sorting as follows:
$$
 \begin{array}{ll}
 x: &(\text{index of }u,\ a,\ \text{rank of }e\text{ in }\prec_u,\ b),\\
 y: &(\text{index of }v,\ b,\ \text{rank of }e\text{ in }\prec_v,\ a).
 \end{array}
$$
Block indices are in the respective coordinate orders. This defines a text permutation $\tau_L$. The trailing coordinate is only to break ties within a colour.

Count occurrences of $\pi$ using every colour by inclusion-exclusion:
$$
 N_L=\sum_{F\subseteq E(B)}(-1)^{k-|F|}
 \#\mathrm{PPM}\big(\pi,\tau_L\!\upharpoonright F\big),
$$
where the restriction keeps the text points of colours in $F$ and the oracle sees no colours. All surviving occurrences use each colour exactly once. Therefore each coordinate block has exactly its prescribed number of chosen points. Since blocks are consecutive and in the prescribed order, the isomorphism from the pattern must respect the blocks in both coordinates. By thinness it sends the point for edge $e$ to the selected point of colour $e$. This rules out every unintended permutation of the colours.

Consequently $N_L$ counts choices of a pair from each $A_e$ subject to the following conditions on the separate copies of each block's value. They must be nondecreasing along that block's list, with strict increase on the successive pairs in $L$. These conditions are also sufficient, by the lexicographic orders. Thus
$$
 \sum_{L\subseteq J}(-1)^{|L|}N_L
$$
counts exactly the desired assignments: any nondecreasing choice with a strict increase cancels, leaving precisely the choices constant on every block. The number of calls is at most $2^{2k}2^k$, and no division has been used. $\square$

## 4. Hardness and uniformity

For an input graph $H$ on $[n]$, counting $q$-cliques reduces parsimoniously to binary constraints on a $q\times q$ grid. At position $(i,j)$ use a pair $(a,b)\in[n]^2$. Along a row require the first entries to agree and along a column the second entries to agree. On the diagonal require $a=b$. Above the diagonal ($i<j$) require $a<b$ and $ab\in E(H)$; below the diagonal the domain is unrestricted. Thus a solution is precisely a clique written in increasing order, with no factor of $q!$.

By Lemma 1 and unbounded treewidth, some $\pi\in\mathcal P$ has a thin gridding whose support $B$ contains that grid as a minor. Find such a pattern by enumerating $\mathcal P$ and searching all interval partitions and finite minor models for each pattern in turn. This terminates, and the entire search, including the pattern size found, is bounded by a computable function of $q$ alone. Small trivial clique sizes can be handled directly.

Transfer the grid constraints to $B$: assign every vertex of a branch set the grid vertex's domain, enforce equality on a spanning tree of that set, and realize each grid edge relation on one edge joining the appropriate sets, transposing arguments if necessary. Give unused vertices singleton domains and all unconstrained edges the full relation. This preserves the count exactly. Every domain has size at most $n^2$ for $n\ge1$, so Lemma 2 gives the stated call and text bounds. Constructing the queries and combining the counts costs fixed-parameter time; the bit lengths of individual answers are at most $O(1+k\log(2+kn^4))$. All patterns queried are the single promised pattern. This proves the lower bound by completeness of counting cliques [FG, Theorem 14]. Since the reduction used only integral signed sums, the claimed transfer of modular clique counting follows as well.

## 5. Bounded treewidth

As in [BKM, §3], take one variable per pattern point, with the text points as domain. Require strict increase on the successive pairs in the two orders, using the corresponding text coordinates. These comparisons imply all ordered comparisons by transitivity and already enforce injectivity. Hence solutions count occurrences without multiplicities, and the constraint graph is $G_\pi$. Bounded treewidth gives polynomial-time counting by the usual bag tables: store the number of extensions of each bag assignment into its subtree, summing over child assignments agreeing on the intersection and multiplying over children, with each constraint tested at a bag containing its endpoints. For fixed width a decomposition is computable in polynomial time, and counts have polynomial bit length. This completes the dichotomy. $\square$

## References

* [BKM] B. A. Berendsohn, L. Kozma and D. Marx, [Finding and Counting Permutations via CSPs](https://drops.dagstuhl.de/storage/00lipics/lipics-vol148-ipec2019/LIPIcs.IPEC.2019.1/LIPIcs.IPEC.2019.1.pdf#page=7), IPEC 2019, especially §3 and Lemma 10.
* [FG] J. Flum and M. Grohe, [The parameterized complexity of counting problems](https://people.csail.mit.edu/rrw/presentations/counting-k-paths.pdf#page=10), Theorem 14 in the linked version.
* [JOP] V. Jelínek, M. Opler and J. Pekárek, [Long Paths Make Pattern-Counting Hard, and Deep Trees Make It Harder](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.IPEC.2021.22), IPEC 2021.
* [RS] N. Robertson and P. D. Seymour, [Graph minors. V. Excluding a planar graph](https://www.sciencedirect.com/science/article/pii/0095895686900304), Journal of Combinatorial Theory, Series B 41 (1986), 92–114.
* [S] [Permutation classes of arbitrarily slowly growing unbounded treewidth](PROOF.md), companion research draft.
