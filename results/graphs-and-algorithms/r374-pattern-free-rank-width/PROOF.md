# Pattern-free split graphs of unbounded rank-width

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## 1. Statement

Use the Brignall–Cocks patterns of Duron, Mählmann and Toruńczyk [D, Definition 3.1]. An $(m,r)$-pattern has $r$ layers of $m$ vertices each, with a common indexing by $[m]$ within every layer. Each layer is a clique or independent set. Between nonconsecutive layers adjacency is constant. Between consecutive layers it is given on the two indices by one of
$$
 =,\quad\ne,\quad<,\quad\le,\quad>,\quad\ge.
$$
A class is pattern-free if it excludes all $(m,r)$-patterns as induced subgraphs for some fixed $m,r$.

**Theorem.** For an absolute constant $M$ there is a hereditary class of split graphs with no $(M,8)$-pattern and with unbounded rank-width. In fact it is the age of a countable graph whose natural $2N$-vertex prefixes have rank-width $\Theta(\log N)$.

This answers [D, Question 1.5] negatively. Brignall [B] already gave a pattern-free class that is not 2-wqo, answering Question 1.6. We also use an ordered split graph, but perturb the threshold by a matching across many scales to make its rank-width unbounded. No assertion about ordinary wqo or a finite list of forbidden graphs is needed here.

## 2. Construction

Use the natural order
$$
 U_1<V_1<U_2<V_2<\cdots
$$
with coordinates $2x$ for $U_x$ and $2x+1$ for $V_x$. Let the $U$-vertices be independent and the $V$-vertices a clique. Start with the threshold rule $U_xV_y\in E$ exactly if $x\le y$. Delete the pairs
$$
 U_x V_{x+2d},\qquad d=2^{v_2(x)}, \qquad x\ge1.
 \tag{1}
$$
Call these pairs **chords** (they are nonedges in the final graph). On the level with fixed $d$, the indices are $d,3d,5d,\ldots$, and the chords go from the $U$ at one index to the $V$ at the next. Thus the chords form a matching. Write $G_N$ for the restriction to indices $1,\ldots,N$. Our class is the hereditary closure of all $G_N$.

**Packing observation.** For any real interval of length $L>0$ in the coordinate order, it contains at most 16 endpoints of chords of length at least $L$.

Indeed each such chord has length $4d+1\le 5d$, and both of its indices are multiples of $d$. If $d_0$ is the smallest positive integral power of two (allowing $1$) with $d_0\ge L/5$, all the relevant indices are multiples of $d_0$. The possible indices in the coordinate interval belong to an interval of length at most $(L+1)/2$. For $L\ge1$ this is at most $L$, so there are at most six such multiples and at most twelve vertices. For $L<1$ there is at most one vertex.

## 3. Exclusion of patterns

Suppose an $(M,8)$-pattern is present, with $M$ sufficiently large. Restrict its common index set, retaining all eight layers. Every clique layer has at most one $U$-vertex and every independent layer at most one $V$-vertex, so discarding at most eight indices makes the layers pure. Consecutive layers must now be in opposite parts, since all six allowed comparison tables are nonconstant. Restriction in increasing order preserves the form of every table.

Apply finite Ramsey on pairs of indices to retain $m=50$ indices with the following data constant for all ordered choices $a<b$ among them:

* the relative coordinate order of the sixteen vertices at indices $a,b$ across the eight layers;
* which of those vertex pairs are chords.

For example take $M=8+R_C(50)$ where $R_C(50)$ denotes a pair Ramsey number for $C=16!\,2^{\binom{16}2}$ colours. In particular no pair of vertices at **different** retained indices can be a chord: if any ordered pattern of this kind were present, one vertex would have two matching partners by varying the other index. Relabel the retained indices in increasing order.

### 3.1. Groups of interleaved layers

For two layers $S,T$ write $s_a,t_a$ for their coordinates at retained index $a$. The comparisons of $s_a$ with $t_b$ and of $s_b$ with $t_a$ are constant for $a<b$. If both comparisons give the same sign then the layers are completely separated in coordinate order: the diagonal comparison also has that sign, since the opposite uniform diagonal sign would give a strict comparison cycle on $s_a,t_a,s_b,t_b$. Uniformity on the diagonal follows from the same pair colour by using an index that occurs as both first and second.

If the two signs differ, the pairs of positions $\{s_a,t_a\}$ occur as successive blocks in increasing or decreasing index order, with the same internal order in every block. Indeed for $a<b$ both positions at $a$ precede both at $b$, or the reverse, by the two comparisons and the uniform diagonal sign. Call the layers **interleaved**. Their counts in every coordinate prefix then differ by at most one.

Interleaving, with equality included, is an equivalence relation. If $S,T$ and $T,W$ are interleaved, their index directions agree because they agree on $T$. In the increasing case $s_1<t_2<w_3$ and $w_1<t_2<s_3$, excluding separation of $S,W$; the decreasing case is identical with order reversed. The equivalence classes, called groups, have disjoint coordinate hulls. Indeed a layer separated from each of two interleaved layers cannot lie between them, so its side relative to a whole outside group is fixed.

If opposite-part layers are interleaved, their adjacency is nonconstant, by the threshold rule on different indices and the absence of chords between different indices. Thus their layer numbers must differ by one. Every group using both parts therefore occupies at most three consecutive layer numbers: each layer in one part must be consecutive to every layer in the other part, so at least one part has just one layer and the other can have only its immediate neighbours.

In contrast, two consecutive layers belonging to **different** groups are separated in coordinate order. The threshold rule is then constant between them. All off-diagonal entries have this same value, so their required table is equality or inequality and every diagonal must be toggled. In particular every vertex of either layer has a chord to its mate in the other. An interior layer cannot have both neighbours in other groups, since chords form a matching. A one-part group can therefore contain only endpoint layers, and cannot contain both because there are eight alternating layers.

It follows that the groups form consecutive blocks in **layer-number** order, each of length at most three. There are at least three groups. Take three consecutive ones in this order, with coordinate hulls $I,J,K$ respectively; these disjoint intervals need not appear in that order along the coordinate line. There are $m$ chords from $I$ to the first layer of the middle group, and $m$ chords from its last layer to $K$. The middle group cannot be a singleton by the matching property. Its first and last layers are interleaved, so the two lists of endpoints inside $J$ have counts differing by at most one in every prefix of $J$.

### 3.2. Packing contradiction

If $I,K$ are on opposite sides of $J$, assume $I$ on the left. At most 16 endpoints from the $I$-bundle can be in the right half of $J$: such chords have length at least half the length of $J$, so the packing observation applies to that half. Likewise at most 16 endpoints from the $K$-bundle can be in the left half. This contradicts the prefix count property since $m>33$. The midpoint may be assigned to either half.

If $I,K$ are on the same side, reflect coordinates if necessary and call the nearer of the two intervals $A$, the farther $B$, both to the left of $J$. Put $L=\operatorname{length}(A)>0$. By packing in $A$, all but at most 16 of the chords from $A$ have length less than $L$. Their endpoints in $J$ lie in the prefix up to $\max A+L$. At least $m-17$ endpoints from $B$ must then lie in the same prefix. Those chords span $A$ and hence have length at least $L$, while the indicated prefix is contained in $[\max A,\max A+L]$. Packing there gives at most 16 such endpoints, again impossible. This proves pattern-freeness.

## 4. Rank-width

The cut-rank of a vertex bipartition is the rank over $\mathbb F_2$ of its cross-adjacency matrix. Rank-width minimizes the maximum cut-rank of an edge cut in a subcubic tree with leaves the graph vertices. Such a tree has an edge with at least a third of the leaves on each side: at a leaf-weight centroid each branch has at most half and some branch has at least a third (for more than two leaves). We show that **every** such balanced cut of $G_N$ has rank $\Omega(\log N)$.

Let the two sides be $A,B$ and the cut-rank $k$. An index $x$ is split if $U_x,V_x$ are on different sides. There are at most $2k$ split indices. For those with $U_x\in A$, $V_x\in B$ the submatrix with these rows and columns in index order is upper triangular with diagonal ones: the deletions are strictly above the diagonal. The same applies with the sides exchanged.

Temporarily ignore the split indices and write $A$ or $B$ on each remaining index according to its two vertices. If this sequence has $q$ runs, we can choose $r=\lfloor(q-1)/2\rfloor$ pairs
$$
 a_1<b_1<a_2<b_2<\cdots<a_r<b_r
$$
with the $a$-indices on side $A$ and the $b$-indices on side $B$ (in the empty case there is nothing to prove). From each successive pair of pairs take $a_{2j-1}$ and one of $b_{2j-1},b_{2j}$ so that the corresponding $U,V$ edge is not deleted. This is possible since each $U$ has at most one deleted partner. The selected cross matrix is upper triangular with diagonal ones. Thus $\lfloor r/2\rfloor\le k$ and $q\le4k+4$. Restoring each split index as a separate singleton part, we have at most $8k+4$ consecutive parts, each an unsplit run or a split singleton.

Across this cut, the **original** threshold graph has rank at most $2(8k+4)$: within any one part, vertices in $A$ of the same kind ($U$ or $V$) have identical neighbourhoods in $B$. The cut matrix of the deleted chords is a partial matching matrix and so has rank equal to the number of crossing chords. It is the sum modulo two of the two cut matrices. Therefore the number of crossing chords is at most
$$
 k+2(8k+4)=17k+8. \tag{2}
$$

We may assume $1\le k\le\sqrt N$ and $N$ large, as the graph is connected and larger ranks suffice. Each side has at least $2N/3$ vertices and hence at least $N/3-k\ge N/6$ unsplit indices. Each side has an unsplit consecutive run of length at least
$$
 L=\frac{N}{6(8k+4)}\ge\frac{\sqrt N}{72}.
$$
For every power of two $d$ with $2d\le L$, each of these two runs contains an index of exact level $d$, i.e. of the form $(2t+1)d$. Apart from at most $2k$ levels containing split indices, the level thus has unsplit indices on both sides. Two consecutive indices **of this level** must change side, giving a crossing chord by (1). Distinct levels give distinct chords. Together with (2) this yields
$$
 \lfloor\log_2 L\rfloor-2k\le17k+8,
$$
which forces $k=\Omega(\log N)$ as required.

For the upper bound use a caterpillar with leaves in coordinate order. Each nonsingleton cut is a prefix cut. The threshold part has rank at most one there and at most two chords per level cross, since they join consecutive indices of that level. There are $O(\log N)$ levels. This proves the theorem. $\square$

## References

* [D] J. Duron, N. Mählmann and S. Toruńczyk, [Hereditary 2-WQO Graph Classes Have Bounded Clique-Width](https://arxiv.org/pdf/2607.10939#page=3), Question 1.5 and Definitions 3.1–3.2.
* [B] R. Brignall, [Hereditary pattern-free classes are not always 2-wqo](https://arxiv.org/pdf/2607.22921), Theorem 1.1, for the separate Question 1.6 and the ordered split-graph approach to pattern exclusion.
