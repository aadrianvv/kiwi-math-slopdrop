# Unlabelled induced-subgraph well-quasi-ordering implies monadic dependence

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r208.md)

**Theorem.** Every hereditary class of finite simple undirected graphs that is well-quasi-ordered by induced subgraph embedding is monadically dependent.

## Prior work and what is new

This is Conjecture 41 in the LICS publication of Dumas and Lopez [DL], numbered 44 in their full version. There are **no labels**: every infinite sequence of graphs in the class must have two terms, the earlier isomorphic to an induced subgraph of the later. In particular there is no requirement on embeddings to respect any of the parts used below. Duron, Mählmann and Toruńczyk [DMT2, Lemma 3.3 and Theorem 4.1] proved monadic dependence under the stronger hypothesis of WQO for graphs with arbitrary binary vertex colourings and colour-preserving embeddings; they also obtained bounded clique-width [DMT2, Theorem 1.3]. Bounded clique-width is false under ordinary WQO [LRZ, Theorem 1].

The step here is to obtain antichains that work without colours in every family from the obstruction theorem [DMT1]. In the half-graph case we first inflate a permutation and then, given an embedding, find a subconfiguration on which its action on layers is coherent. The colouring in this argument records what the embedding did; it does not constrain that embedding.

## 1. The obstruction theorem

We use the forbidden-induced-subgraph characterization of monadic dependence of Dreier, Mählmann and Toruńczyk [DMT1, Theorem 1.6]. Recall that monadic dependence rules out obtaining all finite graphs by a fixed first-order transduction, with arbitrary unary predicates allowed. We recall exactly the combinatorial direction needed.

If a graph class is not monadically dependent, its hereditary closure contains, for a fixed $r\ge1$, arbitrarily large orders of at least one of the following four kinds of graphs:

1. Flipped star $r$-crossings.
2. Flipped clique $r$-crossings.
3. Flipped half-graph $r$-crossings.
4. Comparability grids.

For order $N$, a crossing has roots $a_i,b_j$ for $i,j\in[N]$ and disjoint paths of **$r$ vertices** $x_{ij}^1,\dots,x_{ij}^r$, one for each $(i,j)$. In a star crossing $a_i$ sees the starts of the paths in row $i$ and $b_j$ sees the ends in column $j$. For clique crossings add all edges inside each root neighbourhood. In a half-graph crossing the attachments instead are
$$
 a_i x_{uv}^1\ \Longleftrightarrow\ i\le u,\qquad
 b_j x_{uv}^r\ \Longleftrightarrow\ j\le v .
$$
No other edges are present before the flip. The layers are the $a$-roots, the $r$ successive path positions, and the $b$-roots. The flip toggles adjacency on specified unordered pairs of layers, possibly including diagonal pairs (on distinct vertices). There are finitely many such tables for fixed $r$, so we may fix the table on an unbounded sequence of orders. In a comparability grid the vertices are pairs in $[N]^2$, adjacent when comparable in the product order.

We now show that in each case the hereditary closure contains an infinite unlabelled antichain.

## 2. Cycles survive fixed flips

Consider a sequence of cycles of distinct increasing lengths, each vertex assigned a role in the same finite set $S$, with every role occurring at least $6|S|$ times on every cycle. Fix a symmetric Boolean table $F$ on the roles. Toggle each cycle by $F$. The resulting graphs form an unlabelled antichain.

Indeed, suppose there is an induced embedding $f$ between two of the toggled graphs. For every role $t$ in the source choose six of its vertices going into a common target role $p(t)$. For any source vertex $x$ of role $s$ going to target role $s'$, one of these six vertices is distinct from $x$, not a neighbour of $x$ on the source cycle, and not mapped to a neighbour of $f(x)$ on the target cycle: at most $1+2+2$ choices are forbidden. Thus
$$
 F(s,t)=F(s',p(t))\qquad\text{for all }t.
$$
In particular $F(s,t)=F(p(s),p(t))$. Representatives $s$ of distinct rows of $F$ therefore go under $p$ to representatives of distinct rows, hence exhaust all row classes of the target. By symmetry they also exhaust column classes. It follows that the row of $s'$ equals that of $p(s)$. Consequently the flip bits agree for every pair under $f$, and $f$ embeds the original cycle as an induced subgraph of the other cycle, impossible for different lengths.

In a star crossing, take $m$ roots on each side and paths for the $2m$ cells
$$
 (i,i),\ (i+1,i)\qquad(1\le i\le m),
$$
with cyclic indices. Before the flip this is an induced cycle of length $2m(r+1)$. In a clique crossing, take the same paths but **omit the roots**. The two chosen starts sharing each row are joined, as are the two chosen ends sharing each column, giving a cycle of length $2mr$. This holds also for $r=1$, when the row and column edges alternate on the same vertices. With the surviving layers as roles, all multiplicities tend to infinity. The fixed flip argument applies to both cases.

## 3. Simple permutations with a robust antichain property

A permutation is viewed as points with two linear orders, the first ordering the positions and the second ordering the values. Its inversion graph joins pairs on which the orders disagree. A pattern is the restriction to any subset of the points with orders inherited. A permutation is simple when no subset of intermediate size (between two and one less than the whole size) is an interval of both orders.

We give an explicit sequence $\pi_1,\pi_2,\dots$ of simple permutations such that even after interchanging the orders or reversing either or both, no earlier member is a pattern of a later one.

For $m\ge8$ let $H_m$ be the bipartite graph on $V_1,\ldots,V_{m+1}$ and $m+2$ vertices on the other side: $U_i$ with neighbours $V_i,V_{i+1}$ for $1\le i\le m$, and two more vertices $U_-,U_+$ with neighbourhoods respectively
$$
 \{V_1,V_2,V_3\},\qquad \{V_{m-1},V_m,V_{m+1}\}.
$$
Order the $U$-side by increasing left and then right endpoints of these intervals; both endpoint sequences are nondecreasing. To obtain the first order insert each $U$ just before the $V$ at its left endpoint in the increasing $V$-list, using the specified $U$ order for ties. For the second order insert each $U$ just after the $V$ at its right endpoint, with the same tie convention. The inversion graph is exactly $H_m$.

The graph is connected, and no two vertices on the same side have equal neighbourhoods, as is seen directly from the lists. Any proper nontrivial common interval of the two orders would be a module in the inversion graph, meaning every vertex outside sees all or none of it. A proper module meeting both sides in a connected bipartite graph cannot exist: no outside vertex can see the entire module, so it would be disconnected from its complement. A nontrivial module in one side would give equal neighbourhoods. Thus the permutation is simple.

There are exactly six vertices of degree three, namely $U_-,U_+,V_2,V_3,V_{m-1},V_m$, and all others have degree two. Under an induced embedding between such graphs the six must map onto the six. The distance between $U_-$ and $U_+$ is at least $(m-2)/2$: give the numbered vertices their subscripts and give the extra two numbers $1,m-1$, so an edge changes the number by at most two. Choose $m_1\ge8$ and $m_{i+1}>4m_i+6$, and let $\pi_i$ be the permutation for $m_i$. An embedding of $H_{m_i}$ into $H_{m_j}$ with $i<j$ would link the two extra high-degree vertices of the target by a path of length at most $2m_i+2$, too short. Interchanging or reversing orders preserves or complements the inversion graph. Complemented graphs in the sequence have minimum degree greater than three, so cannot embed into any $H_{m_j}$. If only the target is complemented, complement both graphs to reduce to this case. This proves the antichain conclusion up to all the stated symmetries.

Comparability grids contain the complements of these inversion graphs, by choosing the permutation points. This handles case 4.

For a permutation $\pi$, let $\pi^{[1]}=\pi$ and let $\pi^{[h+1]}$ be obtained by replacing each point of $\pi$ by a copy of $\pi^{[h]}$, as a block in both orders. We need two observations:

* Every $h$-colouring of the points of $\pi^{[h]}$ contains a monochromatic copy of $\pi$. Induct on $h$. If some top-level block misses a colour, apply induction inside it. Otherwise take a point of the same colour in every block.
* Any simple pattern of size at least three in $\pi^{[h]}$ is already a pattern of $\pi$. Indeed its intersection with each top-level block is a common interval in the pattern. Either the pattern lies in one block, in which case descend, or it takes at most one point per block. The same applies after the order symmetries, since simplicity is invariant under them.

## 4. Half-graph crossings

For the fixed $r$ and fixed flip table let
$$
 h=(r+2)^{r+2},\qquad \sigma_i=\pi_i^{[h]}.
$$
In a crossing of sufficiently large order retain the roots for the positions and values of $\sigma_i$, and only the paths for its permutation points. Thus every point $t$ of $\sigma_i$ has a tuple of vertices, one in each layer:
$$
 a_t,\quad x_{t,\sigma_i(t)}^1,\dots,x_{t,\sigma_i(t)}^r,\quad b_{\sigma_i(t)} .
$$
Write $G_i$ for the resulting **unlabelled** flipped graph. The sizes are strictly increasing. Layer numbers $0,1,\dots,r+1$ refer only to this chosen construction.

Suppose an induced embedding $G_i\to G_j$ exists with $i<j$. Colour every point of $\sigma_i$ by the tuple of target layer numbers of the images of its $r+2$ vertices. There are at most $h$ colours. Restrict to a monochromatic occurrence of $\pi_i$ and its vertex tuples. On this subconfiguration we now have a map
$$
 g:\{0,\dots,r+1\}\longrightarrow\{0,\dots,r+1\}
$$
of source layers to target layers. It need not initially be injective. The source subconfiguration still has the same flipped form with permutation $\pi_i$, because the comparisons use only relative orders.

Write $d=|\pi_i|$. Each of its layers has $d$ vertices. Between the two end pairs of layers $(0,1)$ and $(r,r+1)$ there are threshold matrices or their complements: in either direction the $d$ rows are all distinct and linearly ordered by inclusion of their one-sets. Between each pair of successive internal layers there is a matching matrix or its complement, whose one-sets are pairwise incomparable. Other pairs, or disjoint subsets of the same layer, are constant. Consequently:

1. An end pair must go to an end pair, since a restriction of a matching or its complement cannot have $d$ distinct nested rows when $d\ge3$ (at most two distinct rows in a nested family), and a constant pair cannot either.
2. An internal matching pair must go to an internal matching pair, since a submatrix of a threshold matrix or its complement has nested rows. Moreover the two vertices of each source point in such a pair must map to vertices on the **same target path**. In fact a matching on the $d$ rows and columns cannot be realized in a complemented matching or conversely, since $d\ge3$. When polarities agree the distinguished entries, whether ones or zeros, identify the matching exactly.

Suppose first $r\ge2$. The image of layer 1 is incident to both a threshold and a matching pair, so is layer 1 or $r$ in the target, with layer 0 mapped to its root neighbour. The internal layer walk in the target cannot immediately backtrack: by item 2 the vertices of each point along this walk all lie on one target path, and revisiting a layer would repeat a vertex, violating injectivity. Thus $g$ on the internal layers is the full path in one of the two directions, and the end root layers are forced as well.

Suppose $r=1$. The target has just two root layers and a middle layer. If the two source roots go to the same target layer, the source middle goes to an adjacent target layer, and both nested families of neighbourhoods of the source middle vertices into the respective root sets must order those middle vertices in the same way up to reversal. Indeed both arise by restricting comparisons on the **same** target layer pair, so the order of the images in its threshold coordinate governs both, with no ties because the source rows are distinct. But these two inclusion orders are precisely the position and value orders of $\pi_i$, up to reversals from the flips. They do not agree up to reversal, since $H_{m_i}$ is neither empty nor complete. The two root images therefore have distinct layers, and again $g$ is the identity or reversal.

Finally, each selected source point now corresponds to a distinct target permutation point, by its internal path (a single vertex if $r=1$). The two orders on the selected points can be read from the inclusions of the neighbourhoods of their first and last internal vertices in the corresponding sets of roots, up to reversing each order according to the flip. In the target, even on a subset of its roots, threshold comparisons are monotone in the corresponding coordinate of the target points. Since the selected rows are pairwise distinct, these restricted comparisons retain their strict order. Thus $\pi_i$ occurs as a pattern of $\sigma_j$ up to interchanging the two orders and reversing either. By simplicity and the second observation in Section 3, it would occur up to those symmetries in $\pi_j$. This is a contradiction.

All four obstructions give infinite antichains, proving the theorem. $\square$

## References

* [DL] M. Dumas and A. Lopez, [Well-Quasi-Ordered Classes of Bounded Clique-Width](https://doi.org/10.4230/LIPIcs.LICS.2026.38), LICS 2026, Conjecture 41, p. 38:23; [full version](https://arxiv.org/pdf/2601.18571v3#page=26), Conjecture 44. The unlabelled formulation appears already in [v2](https://arxiv.org/abs/2601.18571v2), May 2026.
* [DMT1] J. Dreier, N. Mählmann and S. Toruńczyk, [Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes](https://arxiv.org/pdf/2403.15201v2#page=10), Theorem 1.6 and the preceding definitions; [STOC 2024](https://doi.org/10.1145/3618260.3649739).
* [DMT2] J. Duron, N. Mählmann and S. Toruńczyk, [Hereditary 2-WQO Graph Classes Have Bounded Clique-Width](https://arxiv.org/abs/2607.10939v2), 2026, especially Sections 3–4.
* [LRZ] V. Lozin, I. Razgon and V. Zamaraev, [Well-quasi-ordering does not imply bounded clique-width](https://arxiv.org/pdf/1503.00571#page=2), Theorem 1.

## Reproducibility

The proof is combinatorial. It uses no computational search or exhaustive check.

## Reviewed companion from the December campaign

Full cold proof PASS exact scoped converse: quantifier-free tuple coding in binary relational theory regularized by finite product Ramsey/compactness, strip-vs-grid pair shadows each equality or threshold. Two-color antichain using subdivided cycles in equality case; connected incomparability of prefix testers enforces axes in two-threshold case; five-copy permutation inversion-path antichain tolerates ≤4 dropped rows in mixed case. All based on atomic pair-code preservation, fixes corrigendum uniqueness decoder issue. For ordinary hereditary graphs 2-WQO⇒monadic dependence already prior DMT 2026; incumbent R208 stronger uncolored but only simple graphs. This generalizes finite-color obstruction to arbitrary binary signatures and one model; distinct from R408 positive labelled direction. See [braunfeld-laskowski-binary-two-colour-antichains](supporting/braunfeld-laskowski-binary-two-colour-antichains.md).
