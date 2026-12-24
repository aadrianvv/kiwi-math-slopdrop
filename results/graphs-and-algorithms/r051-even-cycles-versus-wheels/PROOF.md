# Large even cycles versus wheels with any shorter or equal even rim

Research draft, 12 December 2026. Unrefereed. Here $W_{2m}=K_1+C_{2m}$ has $2m+1$ vertices. This rim convention matters for the references.

**Proposed theorem.** For all sufficiently large $n$, simultaneously for $2\le m\le n$,
$$
R(C_{2n},W_{2m})=4n-1.
$$
This gives the large even diagonal case of the cycle–wheel conjecture attributed to [Surahmat, Baskoro and Tomescu, 2008](https://doi.org/10.1007/s00373-007-0764-6) by [DeBiasio and Wimbish, §1.1.2](https://arxiv.org/abs/2604.11937v2). The bound for $n\ge m+251$ is known from [Zhang, Broersma and Chen, 2015](https://doi.org/10.1007/s00373-014-1523-0). DeBiasio and Wimbish and independently [Zhang and Chen, Lemma 3.7](https://arxiv.org/abs/2604.13850v1) give $4n+332$ in place of $4n-1$ on the diagonal. Our threshold is ineffective in practice. The finite residual cases and odd cycles are outside this result.

The regularity argument uses the classical connected matching method of Łuczak. The extra point here is that when the reduced red graph disconnects, one can still use the matching capacities of **two different components in one cycle**. Two short vertex-disjoint links in the original graph and a parity choice in just one component suffice. We give the embedding details.

## 1. Initial reductions

Two disjoint red cliques of size $2n-1$ with blue cross edges give the lower bound. Conversely suppose the red graph $G$ on $4n-1$ vertices has no $C_{2n}$ and its blue complement no $W_{2m}$. By the classical cycle Ramsey theorem of Faudree–Schelp and Rosta, $R(C_{2n},C_{2m})=2n+m-1$ in this range for large $n$. Thus every blue degree is at most $2n+m-2$ by applying that theorem inside a blue neighborhood, so
$$
\delta(G)\ge 2n-m\ge n.
$$

If $G$ is not 2-connected choose a vertex $x$ whose removal leaves at least two components. Every component has order at least $n$. If there are three or more then a vertex in one is the hub of a blue wheel using two others. With two components $A,B$, no vertex has $m$ blue neighbors within its own component, since they and $m$ vertices of the other form the rim of a blue wheel about it. Thus each component of size $a$ has red minimum degree at least $a-m$. If $a\ge 2n$ this is at least $a/2$, so Dirac and Bondy's pancyclicity theorem give a red $C_{2n}$, including the complete balanced bipartite exception. Otherwise both components have size $2n-1$. The vertex $x$ cannot have $m$ blue neighbors in each, so it has at least $2n-m\ge n$ red neighbors in one. In that component together with $x$ every vertex has degree at least $n$, using the original minimum degree for all vertices other than $x$. Apply Dirac. Hence $G$ is 2-connected.

## 2. Short links

For any disjoint vertex sets $X,Y$ of size at least two there exist two vertex-disjoint red $X$–$Y$ paths of length at most 12 each. By Menger choose a pair $P,Q$ minimizing total length, oriented from $X$ to $Y$. Each is induced. Two vertices on $P$ at distance at least three cannot have a common neighbor outside both paths, by a shortcut. They cannot have **two** common neighbors on $Q$ either. Otherwise, writing the vertices in order as $p_i,p_j$ and $q_a,q_b$, replace the paths by the prefix ending at $p_i$ joined to the suffix starting at $q_b$, and the prefix ending at $q_a$ joined to the suffix starting at $p_j$. This saves $(j-i)+(b-a)-2>0$ edges. Nor is a common neighbor on $P$ possible. Thus any five vertices of $P$ spaced three apart would have neighborhoods of union size at least $5n-10>4n-1$. This excludes length 12 already. The same applies to $Q$.

## 3. Regular partition and embedding facts

Take $d=10^{-3}$, $\epsilon=10^{-10}$. By the ordinary Szemerédi regularity lemma and discarding clusters incident to more than $\epsilon$ times the original number of clusters in irregular pairs, we have $k\ge 10^4$ equal clusters of size $L$, with $k$ bounded independently of $n$, covering at least $.999(4n-1)$ vertices. Each cluster has at most $.001 k$ irregular partners, and every remaining pair outside these exceptions is $\epsilon$-regular in red. For instance start with regularity parameter $\epsilon^3$ and minimum $2\cdot10^4$ clusters. We can assume $L$ arbitrarily large relative to the upper bound on $k$.

Join two clusters in $R$ if the pair is regular and has red density at least $d$. For each cluster, summing red degrees gives
$$
n\le d_R(i)L + L + .001 kL + d kL + .001(4n-1),
$$
hence $\delta(R)\ge .24 k$. Across any two disjoint unions of clusters with no reduced edge between them, the red edge count is at most $.002(kL)^2$. More precisely from any one cluster to a union of nonneighbors, allowing the cluster itself, the average red degree is at most $(d+.001+1/k)kL\le .0021 kL$.

We record the path embeddings in a component $D$ of $R$ containing a matching of $q$ edges. In each cluster choose in advance one neighbor in $D$. Call a vertex good if it has at least $dL/2$ neighbors in this prescribed cluster. All but at most $\epsilon L$ vertices per cluster are good. Given any two distinct good vertices of $D$ and up to 30 additional forbidden vertices, red paths between the prescribed endpoints are available, avoiding the forbidden vertices, of lengths
$$
b+2\sum_{i=1}^{q}r_i,\qquad 1\le r_i\le\lfloor .95L\rfloor. \tag{1}
$$
Here $b$ is bounded in terms of $k$ alone. If $D$ is nonbipartite one may first prescribe either parity for $b$. There are also red cycles of the same form with a bounded even $b$ in any such component. We require $q\ge1$ throughout.

To see this take a walk within $D$ between the endpoint clusters starting and ending via the prescribed neighbors, traversing each matching edge at a marked step exactly once as a mark (unmarked traversals are unrestricted). Join prescribed steps by paths in $D$, inserting an odd closed walk if necessary for parity in a nonbipartite component. Pad by two-step backtracks so marked steps are away from the endpoints and the walk has length at least six. This gives bounded length $b$. For cycles, use an even closed walk, for example a walk covering the matching followed by its reverse. Start it at a vertex good to both neighboring clusters along this walk, which exists by regularity, and end at that same vertex.

Realize the walk with fresh vertices for each interior position, keeping both ends of each marked step typical toward each other’s cluster, meaning degree at least $dL/2$ there. For detail, require every interior vertex to be typical to both adjacent clusters, losing at most $2\epsilon L$ candidates in each position. Greedily choose from the start until three edges remain. The first and last of these three remaining edges have available neighbor sets of size at least $dL/2-2\epsilon L-O_k(1)$ in the two intermediate clusters, so regularity gives an edge between the sets. This works also for a repeated endpoint in the closed case. All choices exclude used and forbidden vertices.

Replace marked edges by odd paths in their respective regular pairs, keeping the endpoints and using $r_i$ fresh vertices on each side. The pairs are disjoint, and the excluded vertices cost only $O_k(1)$ per cluster. Here is a direct verification for a marked edge $xy$ across $U,V$. Reserve $\lfloor dL/4\rfloor$ unused neighbors of $y$ in $U$ for the final connection. From $x$ walk $2(r_i-1)$ steps, avoiding the reserve, $y$, and all previous vertices. At each step select a fresh neighbor typical to the next available opposite set, in the sense of having at least $(d-\epsilon)$ times its size in neighbors. Available sets have size at least $.04L$, so at most $\epsilon L$ candidates fail this requirement by regularity, while the available neighbors number more than $\epsilon L$ by the preceding choice (or initial typicality). The walk now ends in $U$. Its unused neighbors in $V$ and the reserve in $U$ both exceed $\epsilon L$, so an edge joins them and three steps finish at $y$. This proves (1).

In particular, for a single component with a matching covering at least $.54k$ clusters, (1) gives a red cycle of length $2n$, since $.95\cdot .54kL>2n+O_k(1)$ for large $n$. The integer sums in (1) attain every intermediate value. Likewise suppose two distinct components have matchings covering in total at least $.54k$ clusters and at least one component is nonbipartite. Use §2 on their sets of good vertices. For each component embed (1) between the two link endpoints there, forbidding every other vertex on either link. The two paths are internally disjoint from the links and from each other. First select the walk in one component, then use the nonbipartite component to make the total length even. The same length calculation yields a red $C_{2n}$.

## 4. Finding the matchings or a blue wheel

The following two configurations each suffice for a blue wheel.

* An independent set of $R$ of size at least $.63 k$. Within the union of its clusters, discard vertices having red degree there greater than $.05kL$. By the average estimate at most $.042kL$ vertices are lost. Any remaining hub has at least $.538kL-1$ blue neighbors left. On their set every vertex misses at most $.05kL$ blue neighbors other than itself. Its order exceeds $2n$ and its minimum blue degree exceeds half its order, so Dirac and Bondy give the required blue cycle.
* Four groups partitioning the clusters, each of size at least $.24k$, such that the only possible edges of $R$ run between the first and second groups or between the third and fourth. Each group has size at most $.28k$. Call the first and second groups partners, and likewise the third and fourth. Within each group discard vertices having more than $.05kL$ red neighbors outside their partner group (including within their own group), losing at most $.042$ of each group by the same estimate. Choose a remaining hub in the partner of a smallest group. Its remaining blue neighbors outside that smallest group number at least $(.75\cdot .958-.05)kL-1>.668 kL$. Within this neighborhood each vertex has at most $(.28+.05)kL+1$ nonneighbors in blue, counting itself, by allowing the entire partner group. The order exceeds $2n$ and the minimum degree exceeds half its order, so Dirac and Bondy again apply.

Suppose first $R$ is connected. Let a maximum matching have $q$ edges. We may assume $q<.27k$ by §3. Its uncovered set $U$ is independent of size greater than $.46k$. On each matched edge, if both endpoints have neighbors in $U$ then together they have just one distinct neighbor there, by maximality of the size of the matching. Call a matched edge active if an endpoint has at least two neighbors in $U$. Its other endpoint has none. Counting edges from $U$ shows there are at least
$$
.24 k-2q/|U|>.23k
$$
active edges. Their endpoints with no neighbors in $U$ form an independent set, since any edge between two would give an augmenting path using distinct vertices of $U$. Adding them to $U$ gives the first blue configuration.

Otherwise each component has at least $.24k$ clusters. Four components of $R$ have no reduced edges between them but can have edges within. In this case discard in each component the vertices with more than $.05kL$ red neighbors outside it, losing at most $.042$ of each component as before. Use a hub in a smallest component and its remaining blue neighbors outside that component. Their number again exceeds $.668kL$, and each vertex misses at most $.28kL+.05kL+1$ blue neighbors there, allowing its entire own component. This gives a blue wheel. If all components are bipartite, each bipartition class has at least $.24k$ clusters, so there are exactly two components and their four classes give the second blue configuration.

It remains to consider two or three components with at least one nonbipartite. Each component of order $s$ has a matching covering at least $\min(s-1,2\delta(R))$ vertices. Indeed a longest path either spans or has at least $2\delta(R)+1$ vertices, as otherwise its endpoint degree sum closes it into a cycle, permitting extension by connectedness. Take alternate edges. With two components the larger supplies at least $.48k$ vertices and the other at least $.24k-1$. With three components the largest supplies at least $k/3-1$ vertices, and at most one component can be bipartite since two such would use at least $.96k$ vertices. Choose the largest and one nonbipartite other component, supplying together at least $k/3+.24k-2>.54k$ vertices. In both cases §3 gives a red $C_{2n}$. This proves the proposed theorem.

## Source and priority check

The reference to the 2008 conjecture follows DeBiasio and Wimbish's attribution in §1.1.2, immediately before Theorem 1.5. We checked the original bibliographic record and abstract but did not inspect the full original statement. Be careful that the main theorem described in the 2008 abstract concerns a different parity. The initial neighborhood argument, analysis of small cuts, and the general use of regularity in cycle–wheel Ramsey problems all have precedent, including in the April 2026 papers cited above. The proof here uses classical results only.

Searches covered 2026 arXiv math.CO titles, Crossref, DataCite, Zenodo, GitHub repository readmes and the Kiwi and solved-conjectures indexes, with combinations of “cycles”, “wheels”, “Ramsey”, “Surahmat”, “Baskoro”, “Tomescu” and the DeBiasio–Wimbish identifier. The [September 2026 small cases](https://arxiv.org/abs/2609.39508) concern particular short cycles and wheels. We found no previous all-large diagonal proof. OpenAlex and some Crossref queries were rate limited and this search does not establish priority.

For the additional [critical-coloring and star-critical argument](critical.md) the ingredients are the proof above and the classical Hamilton-connected degree bound. Separate arXiv, GitHub and DataCite searches for star-critical Ramsey numbers of cycles versus wheels gave no match. OpenAlex rate-limited the search.
