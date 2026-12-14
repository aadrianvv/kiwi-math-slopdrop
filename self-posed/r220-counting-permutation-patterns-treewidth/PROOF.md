# An incidence-treewidth dichotomy for counting permutation patterns

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r220.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## 1. Statement

For a fixed $d\ge2$, a pattern or text is a finite set with $d$ linear coordinate orders. Ordinary permutations are the case $d=2$. An occurrence is an injection of the pattern into the text preserving each order. Each subset inducing the pattern has exactly one such injection. The incidence graph $G_\pi$ of a pattern $\pi$ joins points consecutive in at least one order.

* In **Partitioned PPM** the text is partitioned into parts indexed by the pattern points. Each pattern point must map to its own part [GM, §6].
* In **Surjective Coloured PPM** the text is coloured with a palette of $t$ colours and the occurrence must hit all of them [B, §4.1]. There is no prescribed assignment to pattern points.

The counting versions count the corresponding occurrences. Fix any recursively enumerable family $\mathcal P$ of patterns; the input pattern $\pi$ is promised to be in the family, and the parameter is $k=|\pi|$. Texts are unrestricted. Family membership need not be decidable and no closure under taking subpatterns is assumed. A bounded-width family is one with $\sup_{\pi\in\mathcal P}\operatorname{tw}(G_\pi)<\infty$.

**Theorem.**

1. For bounded incidence treewidth, partitioned decision and counting are polynomial-time solvable. Surjectively coloured decision and counting are fixed-parameter tractable.
2. For unbounded incidence treewidth, both decision problems are $\mathrm W[1]$-hard, and both counting problems are $\#\mathrm W[1]$-hard by parsimonious fixed-parameter reductions. In fact, given a graph on $n\ge1$ vertices and $q\ge2$, we can construct one instance with $t=k$ whose partition-respecting occurrences and surjectively coloured occurrences are *the same set*, in bijection with the $q$-cliques. The pattern depends computably only on $q$, and the text has size at most $kn^2$.
3. Consequently ordinary uncoloured **counting** on any such unbounded-treewidth family admits a reduction from counting cliques with at most $2^k$ queries, all on the same pattern and subtexts of the same text. The formula works over the integers or modulo any fixed $m\ge2$.

Here **ordinary counting** means counting all occurrences, with no parts or colours. It is polynomial-time solvable at bounded width, so part 3 gives its dichotomy. For any family it also reduces parsimoniously to counting $k$-cliques: make one vertex per assignment of a pattern point to a text point and join two assignments if the pattern points are distinct, the text points are distinct and all comparisons are respected. A $k$-clique then assigns all $k$ points, with no ordering factor. The same upper reduction works with parts by deleting forbidden assignments.

The ordinary lower reduction is **fixed-parameter Turing**, not asserted to be parsimonious. The modular assertion transfers clique counts modulo $m$ and is not a modular completeness assertion. In particular, no hardness is claimed for ordinary uncoloured decision in dimension two, which is fixed-parameter tractable [GM]. We do not assert an optimal ETH exponent.

## Prior work and what is new

This is a self-posed classification motivated by the program in [JOP, pp. 2–3], not a claim to settle an explicit conjecture of those authors.

* The bounded-width method is standard [BKM, §3]. For ordinary two-order decision, [GM, Theorem 1.1] gives an FPT algorithm without any width bound. For **partitioned** decision, [GM, Theorem 6.1] proves hardness already for canonical grid patterns.
* The surjective variant and missing-colour inclusion-exclusion are in [B, §§4.1, 4.3] and [JOP, Lemma 16]. The unrestricted and structured-family ETH lower bounds in [BKM] and [JOP, Theorem 18] have quantitative content not claimed here. We instead handle every recursively enumerable family of unbounded incidence treewidth, even without taking subpatterns. General homomorphism-counting dichotomies such as [DJ] allow arbitrary target structures, not just text orders.
* [Č, Theorem 1.2(iii)] has a related structural consequence. In two coordinates it implies unbounded treewidth of the support graphs of interval partitions, **without** a thinness condition. To see this, take a disjoint two-edge star per point, with the two edge classes at that star the point's positions on two disjoint chains, one chain per order. The temporal incidence graph contains $G_\pi$ as a minor by contracting the star and its two class vertices for each point. The poset cover graph is a forest. Thus unbounded incidence treewidth gives unbounded connected quotient width. Each connected isotone part is an interval in a single chain. In the quotient, every star centre links the two corresponding interval vertices; its leaves are simplicial of degree two. The graph on centres and interval vertices is a subdivision of the bipartite support multigraph. Parallel edges before subdivision cannot create unbounded width: given a decomposition of the simple support graph one can attach a bag of size three at the endpoints for each centre, then one of size three for each leaf. This proves the stated weaker implication. [Č] counts temporal homomorphisms; that theorem does not itself require strict coordinate orders on a common set of text points. In particular, different pairs formed from a temporal star can share a timestamp. In fact, among $(0,0),(1,1),(1,3),(2,2)$, either way of breaking the first-coordinate tie creates an extra $132$ triple that formerly had a repeated coordinate. No temporal counting theorem is used as a reduction here.
* [Č, Lemma 7.3, pp. 22–23] already gives an alternative to the two-coordinate thread-switching device. Start with a sufficiently large subdivided wall in $G_\pi$ and label each edge by a witnessing coordinate. Mark as rich the wall threads using $x$. Every brick has one, since the $y$-edges form a forest. Reroute by that lemma so every thread uses $x$, then repeat for $y$. Every new thread still contains at least one whole old thread, so now uses both coordinates. The two-switch cycle argument below then gives thinness. We do not claim priority for the structural rerouting principle; the port separation and strict-order encodings are additional steps.

The reduction uses a routing that works **inside the given pattern**. It both separates wire and cycle coordinates at ports and prevents any pair of points from sharing blocks in two coordinates. This forces a surjective colour selection to respect the entire prescribed assignment. The partitioned and surjective reductions are parsimonious, whereas the ordinary one is a signed Turing reduction. These are one classification, not independent solves.

For an alternative direct proof in two coordinates, see [thin griddings and binary constraints](THIN-GRIDDINGS.md). It transfers arbitrary binary relations on a thin support using a second inclusion-exclusion. The sharper query and text bounds below use only the routing proof.

## 2. Routing through any incidence graph of large treewidth

Use an undirected simple planar cubic graph $W$ with a designated incident edge at each vertex. Call that edge the *port edge* at this vertex, and call the other two edges the *through pair*. Later, the through pairs will lie on disjoint cycles, and the port edges between cycles will form a matching.

**Routing lemma.** For all sufficiently large $\operatorname{tw}(G_\pi)$, one can retain a subgraph of $G_\pi$ that is a subdivision $T$ of $W$, assigning a coordinate to each retained edge in which its endpoints are consecutive, with the following properties.

* At every original vertex of $W$, the first edge of the port path has a coordinate different from both first edges of the through paths.
* Every edge path of $W$ changes coordinate at least once internally.

**Proof.** First build a fixed planar subcubic enlargement $W^+$.

Replace each vertex by a centre $c$ and two concentric hexagons, numbered $r=1,2$ from inside to outside. Hexagon $r$ has vertices
$$
 A^r_0,B^r_0,A^r_1,B^r_1,A^r_2,B^r_2
$$
in cyclic order. Add the three edges $cA^1_i$ and the three edges $B^1_i A^2_i$, with subscripts taken modulo three. Use the three vertices $B^2_i$ for the external attachments, in the cyclic order of the original incident edges. This is planar inside the vertex disk: the three inter-hexagon connections preserve cyclic order. For each edge of $W$ join its two attachments by a lead from the first to a new vertex $a$, two internally disjoint two-edge routes from $a$ to a new vertex $b$, and a lead from $b$ to the second attachment. All new vertices are private. This completes $W^+$.

By the excluded planar minor theorem [RS] and subcubicity, $G_\pi$ of sufficiently large treewidth contains a subdivision of $W^+$. Indeed, in each minor branch set use a tree joining the at most three attachment vertices and take their median as centre for three, allowing coincident attachments. The paths to the attachments meet only at the centre, with zero lengths allowed; two attachments need only a path.

Assign each edge of this subdivision any coordinate witnessing consecutiveness. No vertex is incident with more than two edges of the same coordinate. In particular, among the three initial edges at each $c$, some coordinate occurs just once. Route this unique arm to the specified port attachment. To see that this is possible, on each hexagon keep one of its two perfect matchings, using the entire subdivided paths for the chosen edges. These matchings link $A_i^r$ to $B_i^r$ or to $B_{i-1}^r$, respectively. The composition of the two choices implements any shift $0,-1,-2$ modulo three. Thus the desired arm can reach any particular outer attachment; the other two arms lead disjointly to the remaining attachments. Discard unchosen paths. This argument does not make any assumption on the coordinates along the hexagons.

For each external connection keep both leads and choose one route starting at $a$ with a coordinate different from that of the lead's last edge into $a$. One exists by the same coordinate-degree bound. Discard the other route. The resulting subgraph is a subdivision of $W$ with the centres as its original vertices, and the switch at $a$ lies strictly inside the corresponding edge path. Discard all other edges of $G_\pi$. This proves the lemma. $\square$

Extend $T$ by making all unused pattern points isolated. In each coordinate, take as **blocks** the components of the edges assigned that coordinate, including singletons. They are consecutive intervals in the **whole** pattern order: a connected subgraph of the order path contains every intervening edge. Thus within any block the successive comparisons are precisely the retained edges in that coordinate. These assertions hold even when an incidence edge was originally consecutive in several coordinates.

**Thinness.** No two pattern points lie together in blocks of two different coordinates. Otherwise they are connected by paths of each of two coordinates. Taking consecutive common vertices on one path and the subpath between them on the other yields a simple cycle with only two switches; the paths share no edge. But a cycle of $T$ uses at least three whole original edge paths since $W$ is simple. There is a switch internal to each. This proves thinness.

## 3. Directed cycles and scalar inequalities

Take a $q\times q$ grid, with $q\ge2$. Replace each grid vertex $s$ by a cycle of length twice its grid degree. For each grid adjacency allocate two consecutive vertices on the cycle at each end; connect these pairs by two disjoint edges through the strip of that adjacency in the planar drawing. The allocations are in the cyclic order of the incident strips, and the pairing across the strip is chosen without crossings. This is a simple planar cubic graph $W$. The edges joining cycles are its port edges, one at each vertex. Orient each cycle cyclically, and orient the two connections of each adjacency in opposite directions.

Apply the routing lemma. Call the subdivided cycles **cell cycles**, and the subdivided connections **wires**, with the directions just specified extended along their paths. The grid vertices $s=(i,j)$ will be assigned pairs from the domains
$$
 D_{i,j}=\begin{cases}
 \{(a,a):a\in[n]\}, & i=j,\\
 \{(a,b):a<b,\ \{a,b\}\in E(H)\},& i<j,\\
 [n]^2,& i>j,
 \end{cases}
$$
where $H$ is the graph whose cliques we count. Assume the graph has an edge for now.

At each pattern point $p$ on a cell cycle for $s$ choose a state in $D_s$. At each interior point of a wire choose a scalar in $[n]$. All unused points have a singleton state set. Impose one inequality per retained edge:

* Around a cell cycle require that states be nondecreasing in the directed sense, using lexicographic order on pairs.
* Along a horizontal wire require scalars to be nondecreasing in its direction, reading the **first** entry of the pair at each endpoint. Along a vertical wire do the same with the **second** entry.

These constraints force a constant pair on each cell cycle. The opposite wires across an adjacency then force equality of the required entries on its two ends and uniquely determine all internal scalars. Hence a solution assigns a first entry to each row and a second entry to each column. The diagonal identifies these two lists, and above the diagonal the common list is a strictly increasing $q$-clique. Conversely every such clique gives exactly one solution.

## 4. Encoding all comparisons, with no extras

Create one text point $(p,z)$ per pattern point $p$ and available state $z$ there. Its colour, or partition index, is $p$. Construct the $d$ text orders independently. Fix a coordinate and list its blocks in that coordinate's pattern order.

Every nonsingleton block is a path directed consistently from one end to the other, entirely along one cell cycle or one wire. Indeed, if two edges of that coordinate meet, at an internal subdivision point they continue the same path; at an original vertex the port edge cannot have the same coordinate as either through edge. So any continuation there uses the two consecutive cycle edges. In particular no wire interior can merge into a cycle block, and at a port the coordinate used to read a scalar is separate from those reading the pair. Each block path runs in increasing or decreasing order of this pattern coordinate.

Within a cycle block define the key $K_p(z)$ to be the rank of the pair in $D_s$. Within a wire block take the scalar, using the prescribed projection at any wire endpoint. Use a constant key for singleton blocks. Negate all keys of a block if its directed path runs in decreasing coordinate order. Sort text points lexicographically by
$$
 (\text{block index},\, K_p(z)\text{ with the indicated sign},\,
    \text{pattern rank of }p\text{ in this coordinate},\,
    \text{index of }z\text{ in its state set}).
$$
These are strict total orders. In a choice of one state per point under the prescribed partition, successive pattern comparisons within a block now hold exactly when the directed inequalities do: equal keys are allowed in pattern order. All comparisons within that block follow from the successive ones. Comparisons between different blocks are automatic because the block indices are primary. This covers every comparison in every order, including all nonretained incidence edges, so there is no extraneous restriction.

Finally let an occurrence hit every colour, without prescribing the assignment. It uses each of the $k$ colours exactly once. In each coordinate the number selected in each text block equals the number of pattern points in the corresponding block. As these blocks are consecutive and in order, the occurrence must respect each block. By thinness the only possible image colour of a pattern point is that point itself. Thus the same bijection with cliques holds in both formulations.

## 5. Bounds and uniformity

For each $q$ enumerate $\mathcal P$, searching in every incidence graph for the fixed subdivision of $W^+$ by finite exhaustive search. Unbounded treewidth guarantees termination. The search time and the length $k$ of the pattern found are computably bounded in terms of $q$ alone. No membership test is needed. Each state set has size at most $n^2$. If $H$ has no edge, instead use a text of size $k$ on singletons with a different order type from the pattern; this gives zero occurrences in both problems. These are parsimonious fixed-parameter reductions from clique and counting clique [FG, Theorem 14]. Restricting the source to $q\ge2$ and $n\ge1$ does not weaken hardness: for $q=1$ use the edges of a star with $n$ leaves as $2$-cliques, for $q=0$ a single edge as the unique $2$-clique, and for $n=0$, $q\ge2$ use an edgeless one-vertex source.

For uncoloured counting, write $\tau|_F$ for the subtext retaining only points with colours in $F$. The ordinary oracle is not given these colours. The integer identity
$$
 \#\{q\text{-cliques in }H\}
  =\sum_{F\subseteq V(G_\pi)}(-1)^{k-|F|}\,
       \#\mathrm{PPM}(\pi,\tau|_F)
$$
is inclusion-exclusion over missing colours [B, §4.3]. It needs no division; counts have $O(1+k\log(2+kn^2))$ bits.

For bounded incidence treewidth, use a constraint variable for each point, with domain its designated text part in the partitioned case or the whole text for ordinary counting. Require strict increase between consecutive pattern points in each order. This enforces injectivity and all comparisons. Standard bounded-treewidth bag tables count solutions in polynomial time [BKM, §3]: assign each constraint to one bag containing its ends, sum over child assignments consistent on each overlap, and multiply the independent sums for a fixed parent assignment satisfying its local constraints. At the root sum over its assignments. A decomposition can be found in polynomial time for fixed width [Bo], even trying increasing widths until success. Counts use at most $O(1+k\log(2+|\tau|))$ bits for text $\tau$. For surjective colours, return zero for $t>k$; otherwise apply inclusion-exclusion over the $t$ colours to ordinary counts, at cost at most $2^k$ times a polynomial. Decision follows by testing positivity. $\square$

## References

* [B] B. A. Berendsohn, [Complexity of Permutation Pattern Matching](https://www.mi.fu-berlin.de/inf/groups/ag-ti/theses/download/Berendsohn19.pdf#page=33), master's thesis, Freie Universität Berlin, 2019, §§4.1, 4.3.
* [BKM] B. A. Berendsohn, L. Kozma and D. Marx, [Finding and Counting Permutations via CSPs](https://drops.dagstuhl.de/storage/00lipics/lipics-vol148-ipec2019/LIPIcs.IPEC.2019.1/LIPIcs.IPEC.2019.1.pdf#page=8), IPEC 2019, §3 and Lemma 10; [journal version](https://link.springer.com/article/10.1007/s00453-021-00812-z), Algorithmica 83 (2021).
* [Bo] H. L. Bodlaender, [A Linear-Time Algorithm for Finding Tree-Decompositions of Small Treewidth](https://doi.org/10.1137/S0097539793251219), SIAM Journal on Computing 25 (1996).
* [Č] M. Čertík, [Counting Temporal Homomorphisms from Partially Ordered Patterns: Connected Quotients and Bounded Total Cycle Rank](https://arxiv.org/pdf/2612.06348#page=3), Theorem 1.2(iii), preprint (2026).
* [DJ] V. Dalmau and P. Jonsson, [The complexity of counting homomorphisms seen from the other side](https://doi.org/10.1016/j.tcs.2004.08.008), Theoretical Computer Science (2004).
* [FG] J. Flum and M. Grohe, [The parameterized complexity of counting problems](https://people.csail.mit.edu/rrw/presentations/counting-k-paths.pdf#page=10), Theorem 14 in the linked version.
* [GM] S. Guillemot and D. Marx, [Finding small patterns in permutations in linear time](https://sites.math.washington.edu/~billey/classes/561.fall.2019/past.articles/Guillemot.Marx.2014.pdf#page=13), SODA 2014, especially §6.
* [JOP] V. Jelínek, M. Opler and J. Pekárek, [Long Paths Make Pattern-Counting Hard, and Deep Trees Make It Harder](https://drops.dagstuhl.de/storage/00lipics/lipics-vol214-ipec2021/LIPIcs.IPEC.2021.22/LIPIcs.IPEC.2021.22.pdf#page=15), IPEC 2021, Lemma 16 and Theorem 18.
* [RS] N. Robertson and P. D. Seymour, [Graph minors. V. Excluding a planar graph](https://www.sciencedirect.com/science/article/pii/0095895686900304), Journal of Combinatorial Theory, Series B 41 (1986), 92–114.
