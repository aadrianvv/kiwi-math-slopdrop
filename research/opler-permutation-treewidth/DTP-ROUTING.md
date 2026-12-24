# Universal routing in deep-tree permutation classes

Research draft. Proposed proof, pending independent review.

## 1. What is being transferred

A permutation is a finite set of points with two coordinate orders. In $\mathcal C$-Pattern #PPM the pattern $\pi$ of size $k$ is promised to lie in $\mathcal C$, the text of size $n$ is unrestricted, and we count all occurrences preserving both orders. A binary constraint satisfaction problem (CSP) has a finite domain at each graph vertex and a binary relation on each graph edge. We count assignments satisfying all the relations.

**Theorem.** If $\mathcal C$ has the deep tree property in the sense used in [JOP, §3.1, Proposition 5; O, §2.2.3], then for each power of two $r\ge2$ there is a single pattern $\pi_r\in\mathcal C$ of size
$$
 k_r=\Theta(r\log r)
$$
with the following property. For **any** binary CSP on $m\ge1$ vertices of maximum degree at most $\Delta$, with domains of size at most $D\ge2$, its count is an integer signed sum of at most $8^{k_r}$ ordinary uncoloured counts with pattern $\pi_r$ and texts of length at most
$$
 k_r D^{O_\Delta(\lceil m/r\rceil)} .
$$
The pattern and its routing network are independent of the CSP graph, domain and relations. Once they are given, the reduction takes $8^{k_r}(m+k_r)^{O(1)}D^{O_\Delta(\lceil m/r\rceil)}$ time for explicit tables, excluding the oracle calls. It is uniform with a computable parameter-only preprocessing cost when the DTP witnesses are computable, or just when $\mathcal C$ is recursively enumerable.

**Power-exponent consequence.** For a computable DTP class, or a recursively enumerable DTP class, the following problems have the same infimum of exponents $\alpha\ge0$ admitting exact algorithms of time $f(k)n^{O(k^\alpha)}$ for a computable $f$:

1. counting occurrences just for the sequence of single patterns $\pi_r$ above;
2. $\mathcal C$-Pattern #PPM;
3. unrestricted #PPM;
4. counting binary CSP assignments on graphs of maximum degree three (here use $k$ for the number of vertices and $n\ge2$ for the domain bound, with explicit tables).

In particular, a fixed power saving on even that one sequence of patterns is equivalent to a fixed power saving for all permutations. We do not assert that a power saving exists or that the common infimum is attained.

**Historical context.** [JOP, Theorem 18; O, Theorem 4.27] obtained the $k/\log^2 k$ exponent in an ETH-conditional statement for computable DTP classes. Opler [O, p. 183] asks about $k/\log k$. The earlier approach routes one edge to each leaf in a construction tailored to the constraint graph [O, Lemmas 2.38 and 4.24]. Here we instead route arbitrary batches of demands in both directions through the **same** folded network with constant congestion per batch. This gives an unconditional exact-counting reduction at the scale of that question. The ETH implication itself is not an operative lower bound: the 2026 fixed-width SAT results [SAT] report subexponential algorithms even for exact counting. See §6. Neither ETH nor counting ETH is used in our theorem.

## 2. From the cell tree to a tree of rows and columns

A monotone gridding matrix specifies an empty, increasing or decreasing set in each cell. Columns are intervals of the first coordinate and rows are intervals of the second. Its grid class allows all permutations admitting such a gridding, including ones leaving permitted cells vacant. The cell graph has a vertex for each permitted cell and joins consecutive permitted cells in any row or column.

For precision, the deep-tree witnesses used in [JOP, Proposition 5; O, Lemma 2.38] supply binary trees with arbitrarily many leaves $L$ and depth $O(\log L)$, with each edge subdivided to bounded positive length. In particular the usual definition via bounded subdivisions of complete binary trees of arbitrary depth suffices. We need only an unbounded sequence of tree cell graphs of maximum degree three with $L$ leaves and diameter $O(\log L)$, whose **whole** grid classes lie in $\mathcal C$. The proof does not infer bushy trees from mere unbalanced paths or caterpillars of large depth.

In fact one may choose a witness with $\log L=\Theta(h)$ for each desired scale $h$ by restricting larger witnesses. Here and below logs of sizes may be taken to base two. Root a very large witness at a leaf, and let its height be at most $A\log_2 L$. Cut its levels into slices of $a$ steps. Some vertex has at least $2^{a/(2A)}$ descendants exactly $a$ steps below, provided the original $L$ is sufficiently large compared with $a$. Otherwise at depths $ja$ the level sizes are at most $2^{ja/(2A)}\le \sqrt L$; allowing all intermediate levels gives at most $(1+A\log_2 L)2^a\sqrt L$ vertices, a contradiction. Retain just the paths from this vertex to those descendants. The resulting tree has between $2^{a/(2A)}$ and $2^a+1$ leaves and diameter at most $2a$. This restriction really is a cell graph of a grid subclass: make all discarded cells empty. No new cell adjacency is created because the original path between any two retained cells in the same row or column is the entire segment of that row or column, and the retained subtree is connected.

Let $T$ be such a cell graph. The **row-column graph** $R$ has a vertex for each used row and column and one edge per permitted cell. It is connected, and
$$
 |E(T)|=\sum_{v\in V(R)}(\deg_R(v)-1)=2|E(R)|-|V(R)|.
$$
As $|E(T)|=|E(R)|-1$, $R$ is a tree. Its diameter is at most $\operatorname{diam}(T)+1$, since adjacent cells are incident edges of $R$. Moreover $T$ can be obtained by taking the edges of $R$ as vertices and linking the edges at each $v$ in a path in their physical order.

We show that $R$ contains a subdivision of a complete binary tree of height $\Omega(\log L)$. All heights below count edges. Root a tree and define its rank to be zero at leaves; at a nonleaf take the maximum rank of a child, adding one if this maximum occurs at least twice. Rank at least $b$ supplies a subdivision of a complete binary tree of height $b$ below the node, not necessarily starting at the node: follow a child of equal rank until a split, then recurse in two distinct branches.

Root $T$ at a leaf so each vertex has at most two children. A binary tree of height at most $a$ and rank at most $b$ has at most $\sum_{i=0}^b\binom ai$ rooted leaves. This follows by induction since among two children at least one has rank at most $b-1$. Since the height is $O(\log L)$ and there are $L-1$ rooted leaves, the rank is $\Omega(\log L)$: for $1\le b\le a/2$ use $\sum_{i\le b}\binom ai\le(ea/b)^b$, while $a\ge\log_2(L-1)$. Thus $T$ contains the indicated large binary subdivision.

Its pathwidth is therefore $\Omega(\log L)$. Recall a path decomposition is a sequence of vertex bags covering every vertex and edge, with each vertex present on an interval of bags; the width is the maximum bag size minus one. For a tree, the path joining a vertex of the first nonempty bag to one of the last meets every intervening bag by connectedness. Removing this path drops the width by at least one. In a subdivision of a complete binary tree of height $b\ge2$, at least one of the four grandchild subtrees avoids any fixed path: each can be entered from outside only by its own attachment. Restrict to such a subtree and iterate, giving width at least $\lfloor b/2\rfloor$. Restricting a decomposition to a subgraph cannot increase width.

Conversely, root $R$ arbitrarily. We claim that if this rooted tree has rank $s$, the pathwidth of $T$ is at most $5(s+1)$. At a vertex $v$ of $R$, consider the graph on the edges below $v$ including its parent edge $p$, if present, with the cell-path adjacencies. Build a decomposition starting with a bag containing $p$ when present. Pick one child of maximum rank as heavy, with edge $h$ to $v$. All other children are light, of rank strictly smaller than the rank of $v$. Start with $p,h$ and keep both throughout the local stage (absent edges are omitted). Process the other incident edges in their order on the cell path at $v$. For each light edge $e$, use its child's recursive decomposition, keeping $p,h,e$ and the preceding light edge, if any, throughout this segment. This covers the path at $v$ since $p,h$ remain present and consecutive light edges are covered together. At the end append the heavy child's decomposition, starting with $h$, dropping all temporary vertices. Leaves need only their parent edge. Each edge appears in an interval: a light edge persists through the next light segment, the heavy edge continues into the next recursion, and interiors of separate child subtrees have no other adjacencies. The heavy recursion carries no extra vertices and the light recursion adds at most four per strict rank drop. This proves the claimed bound by induction on subtree size.

Consequently $s=\Omega(\log L)$. To obtain a complete binary subdivision in $R$ of prescribed height $h$, use the slice argument with $a$ a sufficiently large constant multiple of $h$, then truncate the rank construction to height $h$. The constants in the rank estimate depend only on the diameter-to-log-leaf ratio, which remains bounded independently of $a$. Every selected root-to-leaf path in $R$ has length $O(h)$.

## 3. A folded permutation network as a thin gridding

Set $r=2^h$. In the selected subdivision in $R$, call the vertices corresponding to the complete binary tree its **nodes**. At a node with $s$ descendant leaves place an ordered list of $s$ slots, indexed by $[s]$. Across each path to a child, put a list of $s$ slots at every intermediate vertex. Between successive lists join equal indices up to the final step, where slot $i$ connects to slot $\lceil i/2\rceil$ at the child. For an unsubdivided edge use just the final step. This gives a simple bipartite graph $B$ on the slots. Its root list comprises the $r$ terminals.

Every edge of $B$ becomes one pattern point, in the cell corresponding to the underlying edge of $R$. A slot is to be a consecutive coordinate block of the points incident with it. This is feasible for **all** choices of cell signs. Assign an orientation $+1$ or $-1$ to each row and column vertex of the tree $R$ so the product at each permitted cell is its required sign; propagate from an arbitrary root. At each vertex concatenate the slots in index order, and within a slot order the edges going to each particular neighbour by their opposite slot indices, concatenating the neighbour groups arbitrarily. Reverse this **whole** list if the orientation is negative. For each fixed cell the two unreversed lists induce identical edge orders, by monotonicity of $i\mapsto i$ and $i\mapsto\lceil i/2\rceil$ and the prescribed treatment of ties. Thus every occupied cell has the required sign. Concatenate the columns and rows in their respective physical orders to obtain the permutation $\pi_r$.

The finer gridding into slots is **thin**: no two slots of opposite types share more than one point, and every point belongs to one slot of each type. Its support graph is exactly $B$. The pattern length is
$$
 k_r=|E(B)|=2\sum_{\lambda}\operatorname{dist}_R(\text{selected root},\lambda)
       =\Theta(r\log r),
$$
where the sum runs over the selected leaves. Indeed a subdivided link to a child contributes, per step, twice the number of leaves under that child.

**Routing lemma.** Every permutation of the $r$ terminals can be routed by one walk from each terminal to its image, with each slot visited at most twice in total, counting endpoints. The walks can be shortened to paths.

**Proof.** This is the recursive rearrangement argument for a Beneš network [Be], with the forward and return halves superimposed. At a node with $s>1$ slots and a desired permutation $\sigma$ of them, put an edge for each $i$ from $\lceil i/2\rceil$ on the left to $\lceil\sigma(i)/2\rceil$ on the right. This bipartite multigraph is 2-regular; alternately colour the edges on each even cycle, including double edges. The two colours each prescribe a permutation on $s/2$ slots. For the edge of $i$ descend along index $i$ toward the child of its colour, route recursively between the indicated child slots, and ascend along the index $\sigma(i)$. A leaf uses the trivial walk. At every node the descending visits use each slot once, and the ascending visits use each once; the same upper bound holds in each subdivided link because both the source and target indices are distinct. Erasing loops can only decrease congestion. $\square$

## 4. Batching constraints

Group the $m$ CSP vertices into $r$ groups of at most $b=\lceil m/r\rceil$ vertices, one group per root terminal. Empty groups are harmless. Handle intragroup constraints locally. Orient the remaining constraints arbitrarily, viewing each as a demand from its source group to its target group.

The bipartite multigraph of these demands on two copies of the terminals has maximum degree at most $\Delta b$. Greedily edge-colour it with at most $2\Delta b$ colours, since at most $2\Delta b-2$ earlier edges can conflict with a given edge. Each colour is a partial permutation. Extend it arbitrarily to a permutation, apply the routing lemma and discard the extra paths. Over all batches each slot is used by at most $4\Delta b$ demand paths.

Make a binary CSP on $B$. Each terminal stores values for the vertices of its group, subject to all intragroup constraints. In addition, at every slot along each routed demand path store one copy of the source variable's value, indexed by the demand. Enforce the initial copy's agreement with the source at its terminal and test the given relation with the target variable at the other end, both locally. Along every path edge enforce equality of the corresponding copies. When multiple paths share an edge, enforce all their equalities in the one edge relation. All other pairs of endpoint states on unconstrained edges are allowed. Every slot has at most $D^{(1+4\Delta)b}$ possible states. Satisfying assignments correspond bijectively, since a source value uniquely determines all its routed copies. Everything is constructible by the stated table enumeration bound.

## 5. Uncoloured counts and exponent transfer

Here is the elementary thin-support reduction, included to make the dependence on the pattern and the absence of any divisibility issue explicit. In the thin gridding let each slot $u$ have an ordered state set $D_u$, and each edge $e=uv$ an allowed relation $A_e$, where $u$ is a column slot. Make a text point of colour $e$ for each $(a,b)\in A_e$. At every slot list the incident edges in the order of their pattern points in that coordinate. Let $J$ be all successive pairs in these lists, indexed also by the slot, so $|J|\le2k_r$.

For $L\subseteq J$ choose at each slot a tie order on its edges that reverses precisely the successive comparisons in $L$ while agreeing on the others. Such orders exist since each list specifies only an orientation of a path. Sort text points in the first coordinate by (column slot index in physical block order, $a$, tie rank of $e$ there, $b$); in the second use (row slot index in physical block order, $b$, tie rank of $e$ there, $a$). Write $\tau_L|_F$ for the subtext restricted to colours in $F$.

The CSP count is
$$
 \sum_{L\subseteq J}\sum_{F\subseteq E(B)}
 (-1)^{|L|+k_r-|F|}\#\mathrm{PPM}(\pi_r,\tau_L|_F).
$$
Indeed the inner sum selects occurrences using every colour exactly once. The number selected in each coordinate block then equals the pattern block size. Therefore the occurrence respects each block in each coordinate, and by thinness every point takes its own colour. The chosen state copies must be nondecreasing along each list, strictly so on successive pairs in $L$, and these conditions suffice by the two sorts. For any nondecreasing choice the remaining signed sum is over subsets of its strict increases. Thus it cancels unless every slot is constant, when its contribution is one. The formula works over the integers and modulo any fixed modulus. Each text length is bounded by $\sum_e |A_e|\le k_rD^{2(1+4\Delta)b}$, and the orders and arithmetic have the claimed cost.

For computable DTP, all steps constructing the pattern are effective. For a recursively enumerable class one can instead search its patterns and all interval partitions until one finds a thin support of the required folded form and size. Fix a sufficiently large constant $C$ for $k_r\le Cr\log_2 r$. The form with subdivided links of root-to-leaf length at most $C\log_2 r$ can be checked by finite enumeration and graph isomorphism. The search terminates by the construction, taking computable time depending only on $r$; choose the first successful witness to define the sequence.

To prove the power-exponent consequence take $r$ the next power of two at least $\max\{2,m\}$. Then $b=1$ and any algorithm of exponent $\alpha$ on the pattern sequence gives a degree-three binary CSP counting algorithm with domain exponent
$$
 O(1+(m\log(2m))^\alpha)=O_\epsilon(m^{\alpha+\epsilon})
$$
for every fixed $\epsilon>0$. Parameter-only factors are absorbed into a computable function of $m$. Conversely, every ordinary #PPM instance is a binary CSP with one variable per point, text points for values, and strict increase required on successive comparisons in each order [BKM]. This already enforces injectivity and gives degree at most four. Replace each variable by four copies on a 4-cycle of equality constraints, assigning its original incidences to different copies; the degree is then at most three and counts are unchanged. This reduction is linear in the parameter. The other restrictions follow by inclusion, proving equality of all four infima.

## 6. The historical exponent, and why it is not a present lower bound

For comparison with the question in [O], suppose an algorithm on $\mathcal C$ has running time $f(k)n^{g(k)}$ where $g(k)=o(k/\log k)$. For a sparse 3-CNF on $N$ variables and at most $A N$ clauses, use one CSP vertex per clause, with domain the satisfying assignments to that clause's variables. For each variable, connect the clauses containing it in a chain and require agreement along the chain. Combine repeated edge relations by intersection. Maximum degree is at most six and domains have size at most eight. Unused variables contribute a known factor of two each. This reduction preserves the exact count with that factor, with no need for counting sparsification.

For any fixed power of two $r$ our reduction thus gives a running time at most
$$
 C_r\,\operatorname{poly}(N)\,
 2^{O_A((1+g(k_r))N/r)}
$$
for this sparse counting task; the hidden exponential constant is independent of $r$. Indeed, $f(k_r)$, all $8^{k_r}$ calls and the factors involving $k_r$ alone can be absorbed into $C_r$. Since $g(k_r)=o(r)$, one can achieve an arbitrarily small positive exponential rate by choosing $r$ sufficiently large **and then keeping it fixed**. A single finite routing skeleton can be hardwired, regardless of computability of $f$. For decision, ordinary sparsification [IPZ] would give $s_3=0$ in the original positive-infimum formulation [IP]. This explains the single-logarithm scale in the original question, not a matching upper bound.

However, [SAT] already reports $s_3=0$ and subexponential exact counting of fixed-width SAT. In addition [N, Theorem 1.2] reports a $D^{O_\Delta(m/\sqrt{\log m})}$ bound up to polynomial factors for exact bounded-degree binary CSP counting. In particular the consecutive-comparison encoding also gives a sublinear parameter exponent for unrestricted #PPM from that bound. These reports preclude interpreting the SAT implication as a current hardness barrier. Our results are the unconditional single-pattern routing construction and counting transfers, not a claim that an obsolete hypothesis is true. $\square$

## References

* [Be] V. E. Beneš, [Optimal Rearrangeable Multistage Connecting Networks](https://onlinelibrary.wiley.com/doi/abs/10.1002/j.1538-7305.1964.tb04103.x), Bell System Technical Journal (1964).
* [BKM] B. A. Berendsohn, L. Kozma and D. Marx, [Finding and Counting Permutations via CSPs](https://link.springer.com/article/10.1007/s00453-021-00812-z), Algorithmica 83 (2021).
* [JOP] V. Jelínek, M. Opler and J. Pekárek, [Long Paths Make Pattern-Counting Hard, and Deep Trees Make It Harder](https://drops.dagstuhl.de/storage/00lipics/lipics-vol214-ipec2021/LIPIcs.IPEC.2021.22/LIPIcs.IPEC.2021.22.pdf#page=9), IPEC 2021, §3.1 and Theorem 18.
* [O] M. Opler, [Structural and Algorithmic Properties of Permutation Classes](https://dspace.cuni.cz/bitstream/handle/20.500.11956/179844/140104079.pdf?isAllowed=y&sequence=1#page=191), Charles University doctoral thesis, 2022, §§2.2.3, 4.3.2 and p. 183.
* [IP] R. Impagliazzo and R. Paturi, [On the Complexity of k-SAT](https://www.sciencedirect.com/science/article/pii/S0022000000917276), JCSS 62 (2001).
* [IPZ] R. Impagliazzo, R. Paturi and F. Zane, [Which Problems Have Strongly Exponential Complexity?](https://www.sciencedirect.com/science/article/pii/S002200000191774X), JCSS 63 (2001).
* [SAT] OpenAI, [The Exponential Time Hypothesis is False](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex), revised October 2026, abstract and §1.
* [N] T. Nguyen, [A Sublinear Treewidth Exponent for Binary Constraint Satisfaction](https://hexagonmath.org/pdf/2611.00004v1#page=2), preprint, Theorem 1.2.
