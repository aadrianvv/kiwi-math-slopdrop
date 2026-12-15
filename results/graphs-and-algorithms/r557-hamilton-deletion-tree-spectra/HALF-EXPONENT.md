# A half-exponent lower bound for spanning-tree spectra by simultaneous path encodings

**Scope.** This strengthens a quantitative lower bound. It does not settle the optimal leading constant, the interval problem or the dual prescribed-count problem. The [one-cycle companion](PROOF.md) retains the stronger deletion restriction, with a smaller coefficient.

Let $\tau(G)$ count spanning trees of a simple graph $G$, and let $A_n$ be the set of positive spanning-tree counts on $n$ vertices. Logarithms are natural.

**Theorem.** For all sufficiently large $n$,
\[
 \log |A_n|\ge \tfrac12 n\log n-O(n\log\log n).
\]
More precisely, there is a single labeled $n$-vertex host $H$ such that this bound holds even among counts $\tau(H-E(\mathcal C))$, where $\mathcal C$ is a union of $b=O((\log n)^2)$ edge-disjoint Hamilton cycles. The resulting graphs all have the same labeled degrees and minimum degree $n-O(n/\log n)$.

The result also holds with a balanced bipartite host and minimum degree $n/2-O(n/\log n)$. At odd $n$ the parts have sizes $\lfloor n/2\rfloor,\lceil n/2\rceil$ and the deleted objects in the bipartite case are edge-disjoint Hamilton **paths** with endpoints fixed for each path.

For every fixed $c<1/2$ and $\varepsilon>0$, the lower bound $c n\log n$ holds with $b$ bounded independently of $n$, with minimum degree at least $(1-\varepsilon)n$ or $(1/2-\varepsilon)n$ respectively.

## Context

Sedláček asked about $|A_n|$ in [1966, pp. 221–223](https://www.dml.cz/bitstream/handle/10338.dmlcz/108107/CasPestMat_091-1966-2_13.pdf#page=3) and studied lower bounds in [1969, pp. 217–218](https://dml.cz/bitstream/handle/10338.dmlcz/117654/CasPestMat_094-1969-2_10.pdf#page=2). The $\exp(\Omega(n\log n))$ conjecture of [Chan, Kontorovich and Pak, Conjecture 5.2](https://arxiv.org/pdf/2411.18782#page=17) was proved by [Jain, Theorem 1.1](https://arxiv.org/pdf/2605.25088), with every fixed leading coefficient below $1/4$ (see also the [published IMRN article](https://academic.oup.com/imrn/article-abstract/2026/22/rnag281/9089779)). The upper bound from Cayley's formula is $(n-2)\log n$ on the logarithmic scale.

We use Jain's strategy of reading a word from a pair of continuant determinants and controlling the number of possible divisor pairs. The new construction shares the vertices of many independently ordered paths. Each projective direction over $\mathbb F_3$ supplies two contrast coordinates, and a short twist separates their terminal conditions. We make the graph construction before proving the Hamilton decomposition; the latter is an additional restriction and is not used for the numerical bound.

## 1. Layers and contrast coordinates

Let $k=3^a$ be the smallest power of three at least $\log n$. Write
\[
 X=\mathbb F_3^a,\qquad s=k/3,\qquad g=(k-1)/2,\qquad
 L=\left\lfloor\frac{n-100k^2}{2k^2}\right\rfloor,\qquad
 m=2kL,\qquad r=n-km.
\]
Thus $100k^2\le r<102k^2$ and $L\to\infty$. We will also use the construction with sufficiently large **fixed** $k$.

A layer is a set of $k$ vertices indexed by $X$. Choose one linear form $\ell_j:X\to\mathbb F_3$ from each pair $\{\ell,-\ell\}$ of nonzero forms, indexed by $0\le j<g$. In one layer the $j$-space consists of functions $f(\ell_j(x))$ where $f(0)+f(1)+f(2)=0$. Each such space has dimension two. Distinct ones are orthogonal because two nonproportional forms are jointly uniform on $\mathbb F_3^2$. Together with the constant vector they give all $k=1+2g$ dimensions. A basis for the $j$-space is obtained from the triples of values
\[
 z_+=(1,1,-2),\qquad z_-=(1,-1,0).
\]
Swapping colors 0 and 1 acts by $+1$ and $-1$ on these two vectors.

Between two distinct layers a $j$-link is the set of edges for which the $\ell_j$ colors agree; a twisted $j$-link uses instead that transposition of colors. Each such link is $s$-regular. Its cross-adjacency on the two $j$-coordinates is multiplication by $s$ for an ordinary link, and by $s\sigma$ on $z_\sigma$ for a twisted one. It annihilates every other contrast space: for $i\ne j$, within each $\ell_j$ fiber the $\ell_i$ colors occur equally often. A complete join of two layers annihilates all contrast spaces.

## 2. Independent orders without overlapping links

Use a complete starting graph $F=K_n$, or $F=K_{\lfloor n/2\rfloor,\lceil n/2\rceil}$. In either case designate left and right sides of these sizes. On each side make $k$ classes of $L$ main layers each, called $B_t$ on the left and $D_t$ on the right, with $t$ modulo $k$. The $L$ layers in any class have fixed distinct ranks $1,\ldots,L$. This uses exactly $km$ vertices. Of the remaining $r$, give each $j$ its own three marker layers $a_j,b_j,c_j$, on the left, right, left respectively. This uses $3gk<3k^2/2$ vertices; all remaining vertices are spares, so both sides have ample room.

For $j=0,\ldots,g-1$ take a sequence of $m$ class slots by repeating $L$ times the list
\[
 B_0,D_{2j}, B_{-1},D_{2j-1},\ldots, B_{-(k-1)},D_{2j-(k-1)} .
\]
Each class occurs $L$ times in each sequence. Fill the slots of each class by an arbitrary permutation of its actual layers, with only these constraints: the first layer is $U$, the rank-one layer of $B_0$, and the last is $V_j$, the rank-one layer of $D_{2j+1}$. These choices are independent across $j$. Each resulting path of layers visits every main layer exactly once. The number of choices is
\[
 W=\left((L!)^{2k}/L^2\right)^g.
\]

If a left class $B_t$ and right class $D_u$ are consecutive in this sequence, then $u-t$ is $2j$ or $2j+1$ modulo $k$, including across repetitions. These pairs of shifts for different $j$ are disjoint, leaving shift $k-1=2g$ unused. No unordered pair of layers can therefore be consecutive in two different directions. Nor can one repeat within a direction, since all layers are visited once. The pair $U,V_j$ has shift $2j+1$ but cannot be consecutive in its own path since these layers are the first and last and $m>2$. It cannot be used by any other path either.

Form a graph $G$ by deleting the following edges from $F$:

1. For each $t$ delete complete joins between layers of $B_t$ and $D_{t-1}$ with ranks $u,v$ satisfying $u+v\le L+1$. A layer of rank $u$ loses $k(L+1-u)$ neighbors per vertex.
2. Delete the $j$-link on each consecutive layer pair of the $j$-path, for all $j$. Write $P$ for all these variable edges.
3. On $V_j,a_j,b_j,c_j,V_j$ delete $j$-links, with only the closing link twisted.
4. Delete all edges between $U$ and each $V_j$. Let $\mathcal D$ consist of all $r$ non-main vertices and all vertices of $U,V_0,\ldots,V_{g-1}$. Delete every edge of $F[\mathcal D]$ with at least one spare endpoint.

These deletions do not overlap, by the shift check, disjointness of markers and the spare condition. All deletions except $P$ are fixed. The path degree at a main vertex is $2gs$ except for the fixed start and end corrections. The degree loss from $F$ is thus at most $kL+O(k^2)$ everywhere. Since $kL\le n/(2k)$, the stated degree bounds follow, including the fixed-$k$ version for sufficiently large $k$. All labeled degrees are fixed. The graphs are connected: in the complete case the minimum degree exceeds $n/2$ for all large $n$; in the bipartite case vertices on the same side have common neighbors and there are no isolated vertices.

## 3. Separate integer determinant factors

Delete a spare row and column from the Laplacian of $G$ to obtain $M$ with determinant $\tau(G)$ by the matrix-tree theorem. On vectors supported on a single layer with coordinate sum zero, the original Laplacian of $F$ is the scalar $n$ in the complete case, or the size of the opposite part in the bipartite case. Subtracting the Laplacian of any deleted link subtracts its degree on each incident layer's diagonal and adds its cross-adjacency. Spare deletions affect only the diagonal on contrasts, since the same spares were removed throughout each layer. These actions are unchanged by deleting a spare coordinate.

For each $(j,\sigma)$ use the space with one scalar times $z_\sigma(\ell_j)$ on every main layer and on $a_j,b_j,c_j$, and zero elsewhere. These $2g$ spaces are pairwise orthogonal and invariant. All interactions from other directions contribute to the diagonal but give no cross-adjacency there. The restrictions have integral matrices. On marker layers for other directions the remaining contrast coordinates give scalar integer blocks, and the space of vectors constant on each layer with arbitrary remaining spare entries is invariant and integral in its basis of layer indicators and spare unit vectors. This accounts for every dimension. Thus the product of all $2g$ restricted determinants divides $\tau(G)$ over the integers, by similarity, with no assumption about a unimodular basis. These determinants are positive, since the connected graph's Laplacian cofactor is positive definite.

Write $d_i$ for the contrast diagonal on main layer $i$ of a given path, that is, the original scalar minus all degree losses there. This number determines the rank at its class slot. Indeed for any layer other than $U$ and the $V_j$ the losses are $k(L+1-u)+2gs$ at rank $u$. Each $V_j$ already has rank one and loses strictly more than an ordinary rank-one layer: its missing path incidence saves $s$, but its two marker incidences cost $2s$ and step 4 only increases the loss. Thus it is distinguishable from every higher rank of the same class. The layer $U$ always occupies the first slot, and no other occurrence of its class can be $U$. In particular there is no need to infer $U$ from a degree comparison.

The ordered main part of each restriction is tridiagonal with diagonal $(d_1,\ldots,d_m)$ and successive off-diagonals $s$. Its leading determinants satisfy
\[
 K_{-1}=0,\quad K_0=1,\qquad K_i=d_iK_{i-1}-s^2K_{i-2}.
\]
The marker part is a fixed tridiagonal matrix $J_j$ of size three with successive off-diagonals $s$ and diagonal given by the corresponding scalar minus fixed degree losses. It is positive definite. With $w_\sigma=s(1,0,\sigma)^\top$, the coupling from the path to this block is $e_m w_\sigma^\top$. Put $D_j=\det J_j$ and $\beta_{j,\sigma}=w_\sigma^\top\operatorname{adj}(J_j)w_\sigma$. Taking the Schur complement of $J_j$ and expanding in the last diagonal gives the restricted determinant
\[
 F_{j,\sigma}=D_j K_m-\beta_{j,\sigma}K_{m-1}.
\]
Since $\operatorname{adj}(J_j)_{13}=s^2$,
\[
 \beta_{j,+}-\beta_{j,-}=4s^4,\qquad
 K_{m-1}=\frac{F_{j,-}-F_{j,+}}{4s^4},\qquad
 K_m=\frac{F_{j,+}+\beta_{j,+}K_{m-1}}{D_j}.
\]
The $K_i$ here are for the chosen $j$.

All $d_i\ge n/3$ for large $n$, whereas $s^2=o(n)$. Inductively $K_i/K_{i-1}>s^2$ for $i\ge1$: it is $d_1$ initially, and subsequently $d_i$ minus a number strictly between zero and one. Hence
\[
 d_i=\left\lceil K_i/K_{i-1}\right\rceil,\qquad
 K_{i-2}=(d_iK_{i-1}-K_i)/s^2 .
\]
This recovers the whole rank word in that direction. Consequently the ordered $2g$-tuple of positive integer factors determines all $W$ choices.

## 4. Factorization loss when the number of directions grows

For a fixed tree number $T=\prod_p p^{e_p}\le n^{n-2}$, the ordered $2g$-tuple, together with the unused quotient, gives a factorization into exactly $k=2g+1$ positive integers. There are at most
\[
 \prod_{p\mid T}\binom{e_p+k-1}{k-1}
\]
such tuples; coprimality is unnecessary. For $p\le\sqrt n$ bound each count by $(1+n\log_2 n)^k$ by listing the exponents, at total log-cost $O(k\sqrt n\log n)$. For larger primes the sum of exponents is at most $2n$; assigning each occurrence independently to one of $k$ bins bounds their total by $k^{2n}$. The combined logarithmic cost is $O(n\log k)$ for $k=O(\log n)$, including fixed $k\ge3$.

By the formula for $W$ and Stirling's bound,
\[
 \log W=gm\log L-O(n+g\log L),\qquad
 gm=\frac{k-1}{2k}(n-r).
\]
For $k$ between $\log n$ and $3\log n$, $\log L=\log n-2\log\log n+O(1)$ and $r=O((\log n)^2)$. This proves the half-exponent lower bound after subtracting the factorization cost. For fixed $k$ the lower bound is $((k-1)/(2k))n\log n-O_k(n)$, which yields the stated fixed-$c$ version.

## 5. The additional Hamilton restriction

We now realize all the same outcomes by deleting $b=gs$ edge-disjoint Hamilton cycles (or paths) from a **fixed** host. The first step is to split each $j$-path's links into $s$ pieces. For this direction choose once and for all in every main layer a numbering of each $\ell_j$-fiber by $\mathbb Z/s\mathbb Z$. For each $w\in\mathbb Z/s\mathbb Z$, at step $i$ from layer $i$ to $i+1$ take the matching preserving the color and translating the fiber index by $(-1)^{i-1}w$. The $s$ alternatives on this link partition its entire edge set. Different directions never use the same layer pair. For a fixed $w$, these edges are $k$ disjoint paths between $U$ and $V_j$ which together visit every main vertex. The number $m-1$ of steps is odd, so the resulting endpoint bijection
\[
 R_{j,w}:U\longrightarrow V_j,\qquad (c,t)\longmapsto(c,t+w)
\]
is independent of the order of intermediate layers.

Fix a cyclic permutation $\pi$ of the $k$ vertices of $U$ with one orbit. Close the paths by the matching $V_j\to U$ given by $\pi R_{j,w}^{-1}$. The result is a Hamilton cycle on the main vertices since the return permutation on $U$ is $\pi$. These closing matchings are disjoint: for a fixed vertex of $V_j$, varying $w$ gives distinct images in $U$; across different $j$ the layers $V_j$ are distinct. All closing edges were deleted by step 4 and none belong to $P$.

For each of the $b$ cycles, choose one fixed closing edge to replace by a path through all non-main vertices, using only edges deleted by the spare rule in step 4. Here are explicit existence details which also ensure disjointness across all replacements.

Set $q=\lfloor r/2\rfloor\ge50k^2$. Temporarily omit one right spare if $r$ is odd, leaving $q$ non-main vertices on each side. Work successively, avoiding all connector edges used earlier. Among these $2q$ vertices use only cross-edges with at least one spare endpoint. Each vertex misses at most $3gk+2b<3k^2$ opposite vertices: marker-marker pairs are excluded and each earlier cycle or path uses at most two edges at that vertex. Thus the available bipartite graph has minimum degree greater than $0.9q$.

It contains a Hamilton cycle. For a short proof take a perfect matching by Hall's criterion (minimum degree greater than $q/2$ suffices). Regard the $q$ matched pairs as vertices of a graph, joining two pairs when both cross-edges between them are available. Each pair misses at most $2(0.1q)$ others, so its degree exceeds $q/2$ for our $q$. By Dirac's theorem it has a Hamilton cycle. Traversing every pair from left to right and going from its right vertex to the next left vertex yields the required bipartite cycle.

Among the $q$ linking edges going from right to left in this cycle, choose one whose left endpoint is a spare still available to the chosen vertex in $V_j$, and whose right endpoint is a spare still available to the chosen vertex in $U$. At most $3gk+4b<q$ candidates are excluded by marker endpoints or earlier attachments. Cutting here gives a spanning path from that left spare to that right spare. Join it to the indicated $V_j,U$ vertices in place of the selected closing edge. This uses only fixed step-4 spare edges, disjoint from earlier choices.

If there was an omitted right spare, choose a further linking edge on the interior of this connector with both endpoints spares and both still unused as neighbors of the omitted vertex. Such a choice remains since at most $1+3gk+4b<q$ linking edges are excluded. For the complete host, subdivide this edge with the omitted spare. For a bipartite host remove the edge and attach the omitted spare to its left endpoint alone. In the latter case the cycle becomes a Hamilton path whose two endpoints are the omitted right spare and the exposed right endpoint, fixed independently of the layer orders. This also explains why odd order causes no parity issue.

All connector choices, including retained closing edges, depend only on fixed layer endpoints, never on a word. Call their union $Q$. The simple graph $H=G+E(P)+E(Q)$ is independent of the assignments. By the disjointness just proved, $P\cup Q$ is the required collection of $b$ edge-disjoint Hamilton cycles or paths. Deleting it leaves $G$ exactly, so all counts already proved apply.

## Reproducibility

Run `python3 check-half.py` from this directory. The exact check tests both parities and both host types at $k=9$ using explicit orders. It checks the fixed host, edge-disjoint deletions, determinant factors and rank-word recovery. The replay uses an explicit spare-connector pairing in place of the proof’s existence argument. The asymptotic count is symbolic.
