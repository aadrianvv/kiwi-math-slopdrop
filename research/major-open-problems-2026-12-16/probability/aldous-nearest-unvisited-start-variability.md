# Sharp start dependence of the nearest-unvisited walk

17 December 2026. Research draft, independently proof-checked. Both strict weighted routes were additionally replayed with exact perturbation weights through ladder rank 7.

Let \(G\) be a finite connected graph with positive edge lengths, and let \(L_G(v)\) be the length of the walk that starts at \(v\), repeatedly goes by a shortest path to the nearest not yet visited vertex, and stops when all vertices have been visited. We give examples in which all unordered pair distances are distinct. Put
\[
 R(G)=\frac{\max_v L_G(v)}{\min_v L_G(v)},\qquad
 C(G)=\frac{\sqrt{\operatorname{Var}(L_G(U))}}{\mathbb E L_G(U)},
\]
where \(U\) is uniform on the vertices and \(G\) has at least two vertices.

**Theorem.** Over all positive edge-weighted graphs with \(n\) vertices, the suprema of \(R(G)\) and \(C(G)\) are respectively \(\Theta(\log n)\) and \(\Theta(\sqrt{\log n})\). The lower bounds already hold among weighted outerplanar graphs of maximum degree three with all pair distances distinct.

This answers negatively Open Problem 5 and Conjecture 6 in §2.4–2.5 of [Aldous's December 2019 preprint](https://arxiv.org/pdf/1912.13175v1#page=7), renumbered Open Problem 4 and Conjecture 5 in [the 2021 revision](https://arxiv.org/pdf/1912.13175v2#page=8). The long tied route is the ladder construction of [Hougardy and Wilde, §2, Lemma 1 and Figures 1–2](https://arxiv.org/pdf/1401.2071#page=3), not a new approximation-ratio example. The point is a **single strictly weighted ladder** with both that long route and a short route, selected solely by the starting vertex. Then tiny pendant paths produce the appropriate uniform distribution of starts. Classical bounds compare the nearest-neighbor route to an optimum (see [Rosenkrantz–Stearns–Lewis, 1977](https://doi.org/10.1137/0206041) and the path formulation in [Pritchard, §2.1](https://arxiv.org/pdf/cs/0702114#page=3)); the start-to-start upper bounds below are immediate variants. Targeted searches for the exact Aldous numbers, starting-vertex variability and coefficient of variation found no prior answer among the sources checked. This is not a claim of exhaustive priority.

## 1. Upper bounds for all graphs

Use the shortest-path metric \(d\). The shortest path to the closest unvisited vertex has no unvisited intermediate vertex, since such a vertex would be closer. Thus the rule on the graph gives exactly the usual greedy ordering in its metric, with the same length.

Write \(S=\min_v L_G(v)>0\). If \(j\ge2\) steps in any greedy ordering have length at least \(t>0\), their departure vertices are pairwise at distance at least \(t\): the later departure was unvisited when the earlier departure chose its next vertex. A walk of length \(S\) visits all these departure vertices, so \((j-1)t\le S\). Also every step is at most the diameter, which is at most \(S\). Sorting the \(n-1\) step lengths gives
\[
 R(G)\le 1+H_{n-2},\qquad H_m=\sum_{i=1}^m i^{-1},\quad H_0=0.
\]
For \(X=L_G(U)\), \(X^2\le(\max_v L_G(v))X\) and \(\mathbb E X\ge S\); consequently \(C(G)^2\le R(G)-1\). These upper bounds do not require distinct distances.

## 2. A single weighted ladder with long and short greedy orders

The full ladder of rank \(k\ge0\) consists of columns \(0,\ldots,w_k-1\), \(w_k=8\cdot2^k-3\), with bottom and top vertices \(B_i,T_i\) at each column. Edges join the two vertices in a column and consecutive vertices of each row. The unweighted distance is Manhattan distance. The \(n_k=2w_k\) vertices are all on the perimeter in its standard embedding, and the degree is at most three.

For clarity we give the full tied long order of Hougardy–Wilde. The rank-zero order is
\[
 B_0,T_0,T_1,B_1,B_2,B_3,B_4,T_4,T_3,T_2.
\]
A block of rank \(j+1\) consists of two rank-\(j\) blocks with three separator columns \(a,b,c\) in between. Its order is the left block's order, then
\[
 T_a,B_a,B_b,B_c,
\]
then the right block's order, then \(T_c,T_b\). Every block's order starts at its bottom-left corner and ends at the top of its middle column. In a recursive step, the two jumps from child ends to \(T_a\) and \(T_c\), respectively, have length \((w_j+1)/2\). All other joining steps have length one. At either jump, the departing child has been completely visited, and all vertices outside it have column distance at least \((w_j+1)/2\) from the departure. Equal-distance competitors can only be the top vertex at the first column just beyond its opposite side: any step to the bottom in an exterior column adds one to the Manhattan distance. This reasoning works regardless of which exterior vertices have already been visited. So the stated order is greedy with ties permitted. Its length \(P_k\) is
\[
 P_0=9,\qquad P_{j+1}=2P_j+5+(w_j+1),\qquad
 P_k=(12+4k)2^k-3.
\]
Our short order starts at \(B_{w_k-1}\), runs right to left along the bottom row, then takes \(B_0T_0\), and runs left to right along the top. Every step is unweighted length one.

We now replace each edge weight by \(1+\varepsilon r_e\), with the following positive perturbation coefficients \(r_e\). Write \(w=w_k\). For bottom horizontals \(B_iB_{i+1}\) put \(b_i=1+(i+1)/(4w)\), also using the dummy values \(b_{-1}=1\) and \(b_{w-1}=5/4\). In column \(i\), choose the vertical coefficient \(v_i\) with
\[
 b_{i-1}<v_i<b_i\quad\text{if the long order leaves }B_i
          \text{ by its vertical edge},\qquad
 b_i<v_i<3/2\quad\text{otherwise}.
\]
Set \(A=4n_k\). A top horizontal edge internal to a rank-zero block has coefficient \(A\). For every rank-\(j\) block with \(j\ge1\), give coefficient \(A^{j+1}\) to its four consecutive top horizontal edges crossing its separator: the two inside the three separator columns and the edges joining the separator to the two children. This labels every top edge exactly once.

Take \(\varepsilon>0\) so small that the total increase on any simple path is less than \(1/100\), for example \(\varepsilon<1/(100n_k A^{k+1})\). The unweighted lengths are integers. Thus every shortest path for the perturbed metric has minimum unweighted edge count, and an unweighted strict nearest-vertex comparison is preserved. For competing unit steps we need only compare their edge coefficients.

For the short order at \(B_i\), \(i>0\), the only possible other unit candidate is \(T_i\), and \(b_{i-1}<v_i\). At \(B_0\) and on the top sweep there is only one unvisited unit candidate. For the long order the bottom vertices occur strictly left to right, so whenever leaving \(B_i\) there is no unvisited unit neighbor to its left. The vertical versus rightward bottom choice is therefore the specified one. A downward choice from a top vertex wins over any horizontal because \(v_i<3/2<A\). The top horizontal unit steps in a rank-zero block have their vertical neighbors already visited. The only other top-edge competitors for those steps are exterior edges at a boundary vertex of that block, which have larger coefficients. To check this directly, the top horizontal departures in the rank-zero order are \(T_0,T_4,T_3\); only \(T_0\) and \(T_4\) can have a second unvisited top neighbor. Finally the separator step \(T_c\to T_b\) has no unvisited vertical or rightward unit competitor: \(B_c\) and the right child are already visited.

For a long jump out of a completed rank-\(j\) child, \(j<k\), any candidate tied in Manhattan distance must be at its first exterior top column on either side, as noted above. Its shortest path in the unweighted graph is the unique straight top-row interval, hence still the shortest path after perturbation. On the prescribed side the exterior edge belongs to its rank-\((j+1)\) parent separator, and all internal top edges have lower rank. The perturbation coefficient sum is at most \(n_k A^{j+2}\). On the other side an exterior edge, if there is one, belongs to a separator of rank at least \(j+2\): that boundary is inherited from a strict ancestor of the child's parent, as the child is flush with its parent on the side away from the parent separator. This opposite interval thus has coefficient sum at least \(A^{j+3}>n_k A^{j+2}\). This breaks every long jump comparison as desired.

Both exact lists are now the strict greedy orders at their respective starts. All of these inequalities persist under a sufficiently small generic open perturbation of the edge lengths. Indeed distances are minima of finitely many linear path lengths, and paths with different unordered endpoint sets have different edge sets; avoid the finitely many hyperplanes equating lengths of distinct simple path edge sets. Diminish the final perturbation so all edge lengths remain at least one and the short path has length at most \(2n_k\). Then the long order has length at least \(P_k\); its ratio to the short one is of order \(k=\Theta(\log n_k)\). This resolves the simultaneous tie issue using only actual ladder edges, not added metric shortcuts.

## 3. Uniform random start via short pendant paths

The following inflation operation is useful on its own. At any chosen base vertex attach a pendant path of total length less than \(\eta\), thereby replacing that vertex for starting-distribution purposes by a cloud consisting of the vertex and its new path vertices. At most one path is attached at any vertex. Take \(\eta\) smaller than the minimum distance between distinct base vertices. On first reaching any cloud, all its vertices are visited before leaving it: an unvisited vertex there is at distance less than \(\eta\), and leaving requires crossing from its base vertex towards another base vertex. Any other cloud is first reached at its base vertex. Once the present cloud is exhausted, the distance to each other base vertex is its distance from the present base vertex plus the same return cost to the connector. Consequently the compressed order of base vertices is exactly the base greedy order, for every starting vertex. The route length differs from its base length by at most \(2N\eta\), where \(N\) is the total number of vertices: the only extra travel consists of steps within clouds and portions of steps from an exhausted cloud back to its connector, each bounded by \(\eta\). We may make that error less than one. All desired strict base and cloud separation properties persist under a sufficiently small generic edge perturbation; the full graph can therefore again have all distances distinct. Pendant paths at the two bottom corners preserve the claimed degree and outerplanarity.

For the rank-\(k\) base ladder put \(m=n_k\). Inflate the long start to a cloud of \(m\) vertices and the short start to a cloud of \((k+1)m\) vertices, leaving the other vertices singleton. The total size is \(N=(k+3)m-2\). Under uniform \(U\), the long cloud has probability \(\Theta(1/k)\), the short cloud probability bounded below, and the singleton remainder probability \(O(1/k)\). Every start has length \(O((k+1)m)\) by §1 on the base and the error of at most one. The short cloud has length \(O(m)\), while the long cloud is separated from it in length by \(\Omega(km)\) for large \(k\). Therefore \(\mathbb E L_G(U)=O(m)\). For an independent copy \(U'\), the variance identity
\[
 \operatorname{Var}(L_G(U))=\tfrac12\mathbb E (L_G(U)-L_G(U'))^2
\]
restricted to the two ordered cloud pairs gives \(\operatorname{Var}(L_G(U))=\Omega(km^2)\). This yields \(C(G)=\Omega(\sqrt{k})=\Omega(\sqrt{\log N})\).

For every sufficiently large specified \(N\), take the largest \(k\) with \((k+3)n_k-2\le N\) and put any unused vertices into the short cloud. The consecutive thresholds have bounded ratio, so the probability orders and \(\log N\asymp k\) are unchanged. This graph also has \(R(G)=\Omega(k)\); thus both lower bounds hold for all sufficiently large \(N\), not just a subsequence.
