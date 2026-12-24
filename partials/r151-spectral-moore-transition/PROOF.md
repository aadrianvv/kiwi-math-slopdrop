# Twelve edges at the first bipartiteness transition of the spectral Moore problem

Research draft, 12 December 2026. A refinement of [Gupta, Question 8.3](https://arxiv.org/abs/2611.00591v2). [Badalov, Theorem 1 and §3](https://doi.org/10.6084/m9.figshare.35185486) proved that at the Moore order $2k+4$, bipartiteness is forced for fixed $2\le\theta<5/2$ and all sufficiently large $k$, and exhibited nonbipartite graphs at $5/2$ along an unbounded sequence of degrees. We use his switching, obstruction and path methods. We ask how far the exceptional graphs can be from bipartite.

Put $n=2k+4$ and let $P(k,\epsilon)$ be the maximum, over connected simple $k$-regular graphs on $n$ vertices with second largest adjacency eigenvalue at most $5/2+\epsilon$, of the minimum number of edge deletions making the graph bipartite. This order is extremal for fixed $0\le\epsilon<2\sqrt2-5/2$ and large $k$ by Gupta, and also uniformly for $\epsilon$ in a compact subinterval by monotonicity and the constructions at $\epsilon=0$.

**Theorem.** For every sufficiently large $k$,
$$
P(k,0)=12.
$$
Moreover, uniformly as $k\to\infty$ and $\epsilon\downarrow0$ through positive values, with $H=\log_2(1/\epsilon)$,
$$
\frac{n}{3H+O(1)}-O(1)\le P(k,\epsilon)
\le\max\left\{12,\frac{n}{3H-O(1)}\right\}.
$$
Thus the maximum is asymptotic to $n/(3H)$ if $H=o(n)$. An arbitrarily small fixed relaxation permits a linear number of necessary deletions.

## 1. The switched graph

Use the balanced switch in Badalov §2, based on Gupta Lemmas 5.1–5.3. To fix uniformity, first apply it with threshold $2.6$ throughout. For all sufficiently large orders it gives two equal parts and a graph $F$ of bounded maximum degree obtained by complementing across them. Indeed the mean degree lower bound $2+2|b|-o(1)$ for half-imbalance $b$ and limiting upper bound $1+2.6^2/4<3$ force $b=0$. Each vertex with $a$ same-side neighbors has $2+a$ opposite neighbors in $F$. Conversely this degree prescription suffices for regularity after switching. Writing $A$ for the adjacency matrix of $F$, $J$ for the all-ones matrix and $t=5/2$, the spectral condition is exactly
$$
(t+\epsilon)I-A+J/2\succeq 0. \tag{1}
$$
This follows by conjugating $(t+\epsilon)I-A_G+J/2$ by the cut signs, where $G$ is the original graph. On constants before conjugation its eigenvalue is $t+\epsilon+2$. In the constructions (1) also implies connectedness since $k>t+\epsilon$.

The same-side edge count $p$ equals the minimum deletion number. Changing sides of $j$ vertices, $1\le j\le n/2$ after interchanging part names, increases the same-side count in the complete balanced bipartite graph by at least $jn/2-j^2/2\ge jn/4$. The $F$-edges change this difference by at most $j\Delta(F)$. Thus the displayed partition is the unique maximum cut up to interchange for large $n$.

## 2. Sparse exceptional edges

In any sequence with $n\to\infty$ and $\epsilon\to0$ (including zero), eventually the same-side edges form a matching. Call their endpoints cores. Every other vertex has degree two. Suppressing degree-two vertices leaves cross-edge paths between cores and possibly separate even cycles. Here a cross-edge path has all its edges between the two parts and no internal core. **The minimum length of these paths tends to infinity** whenever cores occur. Returns to the same core are included.

For details, lift a same-side edge into the universal covering tree of its component. Keep the two centers, their central edge, and three infinite disjoint outward rays from each center, possible by the degree lower bounds. The function equal to one at the centers and $2^{-j}$ at distance $j$ along each ray has eigenvalue $t$ on this subtree and finite squared norm. If a center has degree above four we can retain one additional leaf there. If a cross-edge path of bounded length starts at a center and ends at a core, choose one ray to follow it in the lift. The terminal core has degree at least four, again allowing an additional leaf at bounded distance. Giving this leaf a sufficiently small positive value strictly raises the Rayleigh quotient, since the gain in adjacency energy is linear and the increase in squared norm quadratic. Truncation now gives a fixed positive gap above $t$ with bounded support. As in Badalov §2, push to $F$ by taking the square root of the sum of squares in each fiber. This preserves the norm and cannot decrease adjacency energy by Cauchy–Schwarz on the lifted matching of each base edge. Projecting off constants changes the quotient by $o(1)$ by bounded support and degree. This contradicts (1). The argument applies even if the terminal core is another lift of a starting vertex.

## 3. Shortest path and the upper bound

There are $2p$ cores and $3p$ paths. For a path of length $l$ with endpoint values $x,y$, extend by solving $t u_j=u_{j-1}+u_{j+1}$ at interior vertices. With $r=2^{-l}$ and $b_l=(3/2)r/(1-r^2)$, its first neighbor value is
$$
(1/2-b_l r)x+b_l y.
$$
Indeed the solution is
$$
u_j=\frac{2^{-j}-r2^{-(l-j)}}{1-r^2}x+\frac{2^{-(l-j)}-r2^{-j}}{1-r^2}y.
$$
The coefficients are nonnegative and their sums over interior vertices are bounded by two apiece. Put zero on separate cycles. Assign the same value to both cores of each same-side edge. Each core then sees its mate with coefficient one and its three initial path contributions of $1/2$ each. Consequently the entire energy $u^T(A-tI)u$ is
$$
\sum_{\text{paths}} b_l\left(2xy-2^{-l}(x^2+y^2)\right). \tag{2}
$$

Contract the $p$ matched pairs for bookkeeping. Each resulting vertex has six path incidences, counting a loop twice. Choose a shortest path of length $L$, and let $S$ be its one or two incident vertices after contraction. If $p>12$, some vertex $v$ outside $S$ has no path to $S$ in one step. Indeed two adjacent vertices together with their neighbors number at most twelve, and one vertex with a loop covers at most five.

Give value one to $S$, value $-c$ to $v$ and zero to the rest. Choose $c>0$ making the extended vector have sum zero. It is uniformly bounded because a single vertex of value one contributes between two and fourteen to the sum by the coefficient bounds. The squared norm is likewise bounded, since the absolute sum and maximum are bounded. All products $xy$ in (2) are nonnegative. One is one, and the negative terms total at most $O(b_L2^{-L})$ since only a bounded number of paths touch the chosen vertices. Thus
$$
\epsilon\|u\|^2\ge u^T(A-tI)u\ge b_L(2-O(2^{-L})).
$$
As $L\to\infty$, this excludes $p>12$ at zero and implies $L\ge H-O(1)$ otherwise. Finally $n\ge2p+3p(L-1)$ gives the asserted upper bound.

### Rigidity at twelve

At $\epsilon=0$ and $p=12$, for all sufficiently large orders, the contracted path graph must be $K_{6,6}$, with **all 36 paths of the same odd length**, the two sides corresponding to the original cut. This does not specify their choices of endpoints within pairs.

To prove this, argue along any sequence with those parameters and $n\to\infty$. Pass to a subsequence with the same contracted multigraph and fixed side labels, and take limits of every $b_l/b_L\in[0,1]$. Divide (2) by $b_L$. Its limiting matrix $B$ is the adjacency matrix with these limit weights, counting loops twice on the diagonal, and at least one path has weight one. This matrix is nonpositive as a quadratic form on $\mathbf1^\perp$. Indeed the sum of an extended vector is a linear form in the twelve values with all coefficients tending to eight. Each pair contributes two core values and each of its six incidences contributes a coefficient tending to $\sum_{j\ge1}2^{-j}=1$ by the explicit extension. Thus any zero-sum vector can be adjusted by $o(1)$ in one coordinate to have exactly zero sum after extension, and (1) applies.

Every vertex has a nonneighbor. Testing $e_i-e_j$ for nonneighbors forces both diagonal entries to vanish. Moreover the test gives equality, so $B(e_i-e_j)$ is constant by negative semidefiniteness on the subspace. Its coordinate at $i$ is zero, hence the two rows agree. The support is therefore complete multipartite, with the nonadjacent pairs exactly the distinct twins. Every part has at least six members by the degree bound of six, and at least two parts occur. This forces $K_{6,6}$ and uses every path incidence exactly once. Equal rows within each part force every path weight to be one. Since $b_{L+1}/b_L<1/2$, all lengths equal $L$ eventually. Even length would force every core to be on the same side, impossible because the two original parts have equally many same-side edges by regularity. Thus the lengths are odd, proving the assertion by subsequence contradiction.

## 4. Attaining twelve

Take six matched pairs in each part, with indices in $\mathbb Z/6$. For each left pair $i$ and right pair $j$ connect one of their cores by a path of the same odd length $l$, with all interiors disjoint, alternating sides. At **both** ends choose the core specified by the sign $s_{j-i}$ in
$$
s=(+,+,-,+,-,-).
$$
Every core has three paths. The order used is $24+36(l-1)$. Choose the largest odd $l$ fitting in $n$ and leaving at least four unused vertices. Put one alternating cycle on the remainder. Thus $l\asymp n$, all parts balance, and the switched degree prescription holds.

We verify (1) for $\epsilon=0$. Put $r=2^{-l}$, $b=b_l$. Let $P$ denote the matching matrix and $W$ the adjacency of the path endpoints on the 24 cores, counting one edge per path. Eliminating the noncores in $tI-A$ leaves
$$
S=(1+3br)I-P-bW.
$$
The noncore block $C$ is positive definite with $C\succeq I/2$ by maximum degree two. With the correction $J/2$ the Schur complement is
$$
S+\frac{zz^T}{2+\mathbf1^T C^{-1}\mathbf1},
\qquad z=\mathbf1+E C^{-1}\mathbf1,
$$
where $E$ is core-to-noncore adjacency. This follows by minimizing the quadratic form over noncore coordinates or by the rank-one inverse formula. The entries of $z$ are equal and at least one by identical path lengths and nonnegative inverse. On the uniform mode $S$ has eigenvalue $3br-3b$, and the correction contributes at least $24/(2+2n)>3b$ for large $n$.

On the orthogonal complement of constants split into pair-symmetric and pair-antisymmetric spaces, using normalized sum and difference vectors in each pair. The symmetric compression of $W$ has the two off-diagonal blocks $J_6/2$ and zero diagonal blocks, hence is nonpositive on this complement. The antisymmetric compression has norm at most three by regularity. The block between the spaces has norm $\sqrt3$. Indeed its two off-diagonal blocks are half the circulant $(s_{j-i})$ and its transpose, whose unscaled Fourier moduli are $0,2,\sqrt{12},2,\sqrt{12},2$. Thus on vectors with respective component norms $a,d$, the quadratic form of $S$ is bounded below by
$$
3br\,a^2-2\sqrt3\,b\,ad+(2-3b)d^2.
$$
This is positive definite for large $l$ because $b/r\to3/2<2$. This proves (1), and the unique cut gives exactly twelve necessary deletions.

## 5. Positive relaxation

Choose the smallest odd $l\ge H+4$. Use as many disjoint copies as fit of the preceding 24-core construction without its extra cycle, reserving at least four vertices, and put one alternating cycle on the even remainder. Each copy contributes twelve matched edges on $24+36(l-1)$ vertices. To see the bound on the largest eigenvalue of $F$, assign one on all cores and use the extension in §3, with constant one on the separate cycle. This strictly positive vector has adjacency ratio $t$ on path interiors, two on the cycle, and $t+3b_l(1-2^{-l})\le t+\epsilon$ on cores. Hence $A\preceq(t+\epsilon)I$ and (1) follows. Counting copies proves the lower bound.

## Priority and dependencies

The threshold, the balanced-switch framework, the infinite-tree test and a four-core construction at the endpoint come from Badalov. The proposed advances are the sharp twelve-edge bound, rigidity of the contracted paths, its attainment at every large order and the quantitative law on the upper side. Searches on 12 December 2026 of arXiv math.CO titles, DataCite, Zenodo and GitHub repository READMEs for the spectral Moore problem, Yang–Koolen and Gupta's identifier found the above references and no matching quantitative result. The search is incomplete. The proof uses Gupta's cited lemmas as inputs.
