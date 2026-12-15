# Permutation classes of arbitrarily slowly growing unbounded treewidth

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## 1. Statement

A permutation is a finite set of points totally ordered by each coordinate, taken up to isomorphism of the two orders. A permutation class is closed under taking arbitrary subsets (patterns). The **incidence graph** of a permutation has the points as vertices, joining pairs consecutive in either order. Write $\operatorname{tw}_{\mathcal C}(n)$ for the maximum treewidth of the incidence graphs of $n$-point members. This is not the treewidth of inversion graphs.

Opler [O, Conjecture 2.31] asks whether a permutation class has unbounded treewidth if and only if it has the long path property (LPP). The possibility of this equivalence was raised by Jelínek, Opler and Pekárek [JOP, p. 3]. LPP requires containment, for every $k$, of a whole monotone grid class whose cell graph is a path of length $k$. Such classes have treewidth growth $\Omega(\sqrt n)$ by [JOP, Proposition 3; O, Proposition 2.33].

**Theorem.** For any set $S\subseteq\mathbb N_0$ put
$$
 r_S(m)=\max_{u\in\mathbb N_0} |S\cap\{u,\ldots,u+m-1\}|
 \qquad (m\ge1).
$$
There is an explicit permutation class $\mathcal C_S$ satisfying
$$
 \operatorname{tw}_{\mathcal C_S}(n)
 =\Theta\!\left(1+r_S(\lfloor\log_2 n\rfloor)\right)
 \qquad(n\ge2),
$$
with absolute comparison constants.

Thus $S=\mathbb N_0$ gives logarithmic treewidth, disproving the conjecture. Infinite sparse sets $S$ give unbounded growth as slow as desired. These are statements about **hereditary** classes; bounding the width of selected generating permutations without controlling all their patterns would not suffice. We do not decide the complexity of the restricted permutation pattern matching problem. The separate [counting dichotomy](../../../self-posed/r220-counting-permutation-patterns-treewidth/PROOF.md) treats a different question.

## 2. Construction

For each positive integer $i$ include the diagonal point $a_i=(2i,2i)$. If $h=v_2(i)\in S$, also include
$$
 b_i=(2i+1,\ 2(i+2\cdot 2^h)+1).
$$
All first coordinates are distinct. At level $h$ the map $i\mapsto i+2\cdot 2^h$ takes each odd multiple of $2^h$ to the next, so the second coordinates are distinct as well. Let $\mathcal C_S$ consist of all permutations realized by arbitrary finite subsets of these points.

Regard each point as a segment on one line from its first to its second coordinate, possibly of length zero. At level $h$ the length is $\ell_h=4\cdot 2^h$, and the left endpoints are spaced exactly $\ell_h$ apart. Also, for any $L>0$, in an interval of length at most $2L$ the number of endpoints of segments of length at least $L$ is bounded by an absolute constant. Indeed, for the least nonnegative integer $h_0$ with $4\cdot 2^{h_0}\ge L$, every such endpoint is $1$ modulo $2\cdot 2^{h_0}$. This spacing is at least $L/2$ and each coordinate occurs at most twice when endpoints are counted with multiplicity. Both estimates persist under restriction.

## 3. Uniform upper bound on all patterns

Take any $n\ge 8$ selected points. Among the $2n$ endpoints counted with multiplicity, let $[a,b]$ be a shortest interval containing at least $t=\lceil 2n/3\rceil$. Its length $L=b-a$ is positive. For $s$ uniform on $[0,L/4]$, set
$$
 I_s=[a-s,b+s].
$$
Every such interval contains at least $t$ endpoints and at most $2(t-1)$: each of its two halves is shorter than $L$.

Remove the points with exactly one coordinate in $I_s$. We bound the expected number removed.

* Lengths $\ell_h\ge L$ contribute $O(1)$ by the endpoint observation in $[a-L/4,b+L/4]$.
* For any positive length $\ell$, the probability of having exactly one endpoint inside is at most $8\ell/L$: one of the two moving boundaries must meet the segment, and each boundary moves uniformly over an interval of length $L/4$. Thus lengths less than $L/n$ together contribute at most $8$. Zero-length segments never cross.
* For each level with $L/n\le\ell_h<L$, a segment that can cross must have left endpoint in $[a-L/4-\ell_h,b+L/4]$. By spacing, there are $O(L/\ell_h)$ candidates, so this level contributes $O(1)$ in expectation. The possible integer levels lie in an interval of length $\log_2 n$; at most $2r_S(\lfloor\log_2 n\rfloor)$ of them belong to $S$, by covering them with two windows of consecutive levels.

Fix $s$ with at most $O(1+r_S(\lfloor\log_2 n\rfloor))$ points removed. The remaining points are inside in both coordinates or outside in both. There are at most $t-1\le2n/3$ inside and at most $(2n-t)/2\le2n/3$ outside. Additionally place in the separator the first and last of the inside points in each coordinate order, at most four points. Now no edge of the original incidence graph can run between surviving inside and outside points: such an edge in either order would have to use one of the corresponding extremes. The two sides with this separator therefore give a balanced separation of the claimed order.

This holds for every subgraph of the incidence graph, using the same bound in terms of $n$. In fact on any vertex subset the original edges still present are a subset of the incidence edges of the restricted permutation, since consecutive points stay consecutive if both are kept. Apply the argument at the smaller size, using a trivial separator below size eight and monotonicity of $r_S$. By Dvořák and Norin [DN, Theorem 1], if every subgraph has a separation with both exclusive sides of size at most two thirds of its order and separator size at most $q$, the graph has treewidth at most $15q$. This proves the upper bound.

## 4. Matching lower bound

Fix $u\ge0$ and $m\ge1$ and let $k=|S\cap\{u,\ldots,u+m-1\}|$. Assume $k\ge1$. Put $N=k2^m$. Select
$$
 a_{2^u j}\quad(1\le j\le N)
$$
and the point $b_{2^u j}$ whenever $v_2(j)=h<m$, $u+h\in S$, and $j+2^{h+1}\le N$. This uses at most $2N$ points.

Contract each selected $b$ to the $a$ of the same index, consecutive in the first order. In the second order it was consecutive to the $a$ indexed by $2^u(j+2^{h+1})$. Hence the resulting minor, with vertices indexed by $j$, contains the ordinary chain $1,\ldots,N$ from the first order and also the edges joining successive integers of each selected exact valuation $h$. These last edges give $k$ disjoint paths, allowing a one-vertex path. Meanwhile the chain is divided into $k$ disjoint intervals of length $2^m$, each intersecting all $k$ valuation paths, since each interval meets every residue class modulo $2^m$.

It follows that the minor has treewidth at least $k-1$. Indeed take all unions of one valuation path with one chain interval. They are connected and pairwise intersect. In a tree decomposition the bags meeting any connected set form a subtree. By the Helly property for subtrees, some bag meets every one of our unions. A bag of size below $k$ would miss a valuation path and a chain interval and therefore their union. This proves the assertion, which passes to the original incidence graph by minor monotonicity.

To translate this into the estimate for every sufficiently large $n$, put $p=\lfloor\log_2 n\rfloor$ and $m=\lfloor p/2\rfloor$. Choose $u$ attaining $k=r_S(m)$. Three windows of length $m$ cover a window of length $p$ when $p\ge2$, so $k\ge r_S(p)/3$. Also $2k2^m\le 2m2^m\le n$ for all sufficiently large $n$. If $k\ge1$, use the construction above and pad to exactly $n$ points with diagonal points beyond all selected coordinates; this keeps all existing incidence edges. The lower bound $k-1$ together with the trivial bound $1$ for $n\ge2$ gives the claimed order, including when $k=0$. Bounded small sizes are covered by adjusting absolute constants. $\square$

## 5. Slow growth and LPP

For $S=\{s_1<s_2<\dots\}$ with nondecreasing successive gaps, the shortest span of $j$ selected levels is $s_j-s_1$. Thus $r_S(m)$ is the largest $j$ with $s_j-s_1<m$. Given any nondecreasing $g(n)\to\infty$, choose $s_1=0$ and successive gaps large enough, nondecreasing, so that $g(2^{s_j})\ge j^2$ for $j\ge2$. Then the resulting treewidth function tends to infinity but is $o(g(n))$.

For completeness, here is the grid argument behind the incompatibility with LPP. A monotone grid prescribes, in each cell of a rectangular array, either no points or an increasing or decreasing sequence; columns and rows are intervals of the first and second orders respectively. Its cell graph joins consecutive nonempty cells along each row and column. If a path cell graph has long straight runs one gets arbitrary permutations by retaining one point per cell along such a run. Otherwise arbitrarily long paths yield arbitrarily many turns: discard all internal cells of straight runs to make a path turning at every internal cell. This works because all cells in any one row or column form a contiguous subpath of the original path, and restricting to cells gives a grid subclass. More explicitly, in the unbounded straight-run case the permutation class is universal; in the bounded straight-run case use the paths just obtained.

Take a turning path on $2q-1$ cells. Use in succession the diagonals of a $q\times q$ grid of vertices, grouped by the sum of their two grid coordinates. The groups have sizes $1,2,\ldots,q,\ldots,2,1$. Order each group by its first grid coordinate. Consecutive groups can be interleaved so every grid edge between them joins consecutive members of the merged list: for growing sizes interleave the smaller list into the gaps of the larger, and for shrinking sizes do the reverse. In the coordinate order shared by the two cells, use this interleaving or its reversal. The signs can be chosen along the path: at a turn the next shared coordinate is the other one, and its order on the common cell must agree or be reversed according to that cell's monotonicity. The initial sign is free, and an unshared coordinate at a terminal cell is set by its monotonicity. Since no row or column contains a third cell, these orders realize a permutation on $q^2$ points whose incidence graph contains the $q\times q$ grid. Its treewidth is at least $q-1$ by the same intersecting-unions argument on rows and columns. This already contradicts our $O(\log n)$ bound along squares. In particular there is no LPP with either the unrestricted path convention or the turning-path convention.

## References

* [JOP] V. Jelínek, M. Opler and J. Pekárek, [Long Paths Make Pattern-Counting Hard, and Deep Trees Make It Harder](https://drops.dagstuhl.de/storage/00lipics/lipics-vol214-ipec2021/LIPIcs.IPEC.2021.22/LIPIcs.IPEC.2021.22.pdf#page=3), IPEC 2021, 22:1–22:17. See pp. 3–4 and Proposition 3 on p. 7.
* [O] M. Opler, [Structural and Algorithmic Properties of Permutation Classes](https://dspace.cuni.cz/bitstream/handle/20.500.11956/179844/140104079.pdf?isAllowed=y&sequence=1#page=51), doctoral thesis, Charles University, 2022, §2.2.1, Conjecture 2.31 and Proposition 2.33.
* [DN] Z. Dvořák and S. Norin, [Treewidth of graphs with balanced separations](https://arxiv.org/pdf/1408.3869#page=2), Journal of Combinatorial Theory, Series B 137 (2019), Theorem 1.
