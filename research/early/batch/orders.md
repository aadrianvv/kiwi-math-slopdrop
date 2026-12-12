# Consequences of the ordinary two-uniform batch-code bounds

In [the weighted formula](four.md), imposing all costs one gives the minimum vertex count $A_s(R)$ of a simple graph with at least $R$ edges such that every collection of $i\le s$ edges spans at least $i$ vertices. Indeed a violation in either formulation yields $j+1$ edges on at most $j$ vertices for some $j\le s-1$. Thus $A_s$ inverts the classical two-uniform batch-code parameter $m(n,2,s)$ studied by [Balachandran and Bhattacharya, §§4–7](https://arxiv.org/abs/1206.1996), including their account of the parallel bounds of Bujtás and Tuza. By pruning and replacing missing edges as in the weighted proof,
$$
 W_s(R)\le A_s(R)\le (2+o(1))W_s(R).
$$

For $d=\lfloor s/3\rfloor\ge2$,
$$
  W_s(R)=\Omega_s(R^{d/(d+1)}),\qquad
  W_s(R)=\Theta_s(R^{d/(d+1)})\quad\text{if }d\in\{2,3,5\}.
$$
These orders use classical graph results. Indeed a pair of vertices in a graph satisfying (1) supports at most two simple paths of length $d$, since three have a connected union with at least two independent cycles and at most $3d-1\le s-1$ vertices. A connected graph with at most one cycle has at most two simple paths between any pair. Prune vertices of degree below $M/n$ in a graph with $M$ edges on $n$ vertices. The remaining graph is nonempty, and from one vertex we can build at least $(M/n-d)^d$ simple paths of length $d$ if $M/n>d$. Comparison to $2n$ proves $M=O_s(n^{1+1/d})$.

Conversely, girth at least $2d+2$ suffices by Lemma 5.1 of the cited paper. A subgraph with two independent cycles in one component contains either two edge-disjoint cycles or three internally disjoint paths joining the same pair. In the latter case summing the three cycle lengths yields at least $3d+3$ distinct edges, and in the former case at least $4d+4$. Applying this to a minimal violating collection of at most $s\le 3d+2$ edges gives a contradiction. For $d=2,3,5$ take the classical incidence graphs of projective planes, symplectic generalized quadrangles, and split Cayley generalized hexagons of order $q$ respectively. These regular bipartite graphs of girth $2d+2$ have $2\sum_{j=0}^d q^j$ vertices of degree $q+1$ for prime powers $q$. Taking the first power of two at least $R^{1/(d+1)}$ supplies the matching order.

For $d\in\{2,3,5\}$ and $s\ge2d+3$, one even has $W_s(R)\sim A_s(R)$. After pruning to $O(W_s(R))$ vertices the edges not on any cycle of length at most $s-1$ form a subgraph of girth at least $s$. This subgraph has $O_s(W_s(R)^{1+1/(d+1)})=o(R)$ edges by the same path count, now using uniqueness of paths of length $d+1$. Every other edge has both endpoints of cost one by (1) on its short cycle. Keep the vertices of cost one and replace missing edges as above.
