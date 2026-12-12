# A relative estimate near the maximum arc count

Use the notation of the [logarithmic count](digraph.md) and put $r=d-2=2n-2-m$. For every fixed $\epsilon>0$, uniformly for integers $0\le r\le(2-\epsilon)\log n$,
$$
                 A_{n,2n-2-r}\sim n^{n-2+r}\frac{(3\mathrm e-4)^r}{r!}.       \tag{1}
$$
In this range a uniform graph of the given size and arc count consists with high probability of isolated vertices and $r$ triangle fans joined together by bidirected tree edges. Here a triangle fan consists of an arc $a\to b$ with one or more paths $b\to x\to a$.

For $r/\log n\to\alpha$ with $0<\alpha<\infty$ we also have
$$
 \log\left(A_{n,2n-2-r}/n^{n-2}\right)
   \sim \max(\alpha,\alpha^2/2)(\log n)^2.                           \tag{2}
$$
For $\alpha>2$, deleting all bidirected edges leaves with high probability a component accounting for $(1-o(1))r$ of the total deficit $r$, in the additive sense below.

## Decomposition

Each bidirected edge $uv$ in a minimal strong digraph is a bridge of the underlying undirected graph. Indeed, after deleting the pair neither endpoint can reach the other. Each vertex is reachable from at least one of $u,v$ and can reach at least one, by taking segments of simple paths in the original graph. These endpoints must agree, hence there are two strong components with no arcs between them. Conversely, joining disjoint minimal strong digraphs by pairs of opposite arcs along a tree preserves minimality. It follows that removing all such pairs leaves singleton vertices and nontrivial oriented minimal strong digraphs (the blocks), with the original pairs joining these pieces in a tree.

On a block of size $s$ and arc count $m'$ put $j=2s-2-m'$. The $j$ values sum to $r$. Each is positive. Indeed start with any directed cycle of length $l$ and repeatedly adjoin directed paths between old vertices with at least one new internal vertex and no other old vertices, allowing equal endpoints. Such a path exists by strong connectivity until the vertex set is exhausted, and the final strong subgraph must be the whole block by minimality. Thus $j$ starts at $l-2\ge1$ and increases by $k-1$ on a path with $k$ internal vertices.

If $j=1$ all cycles are triangles and all added paths have one internal vertex. Such a path must close a triangle with an old arc, since following any simple return path produces a cycle and a two-cycle is forbidden. After the first addition the graph is a fan with at least two paths. If another path is added along an arc other than the common arc, take the case of closing a triangle along $b\to x$ by adding $x\to y\to b$. Then $x\to a$ has a bypass $x\to y\to b\to x'\to a$ using a different fan vertex $x'$. Reversal handles the other case. Thus precisely the fans occur, and their minimality is immediate from the unique incoming or outgoing arcs at the internal vertices and the common backward arc.

Let $F_{s,j}$ count labelled blocks of size $s$ with given $j$, and set $W_j=\sum_s F_{s,j}/(s-1)!$. We have
$$
 W_1=1+\sum_{s\ge4}\frac{s(s-1)}{(s-1)!}=3\mathrm e-4,             \tag{3}
$$
since a triangle has two orientations and the common arc of any larger fan is unique.

For $k$ ordered blocks of sizes $s_i$ and deficits $j_i$, put $S=\sum s_i$. Their total contribution, dividing by $k!$ to compensate for the ordering when summing over all such lists, is
$$
 n^{n-2}\frac{n^k}{k!}\frac{(n)_S}{n^S}
           \prod_{i=1}^k\frac{F_{s_i,j_i}}{(s_i-1)!},               \tag{4}
$$
where $(n)_S$ is the falling factorial, zero for $S>n$. Indeed there are $(n)_S/\prod s_i!$ label assignments, and weighting every tree edge by the number of choices of its actual endpoints gives $n^{n-S+k-2}\prod s_i$ by the Prüfer code, also valid for one piece. Sum (4) over all lists with $\sum_i j_i=r$, including the empty list for $r=0$.

## Block weights

The preceding logarithmic count gives
$$
           \log W_j=j^2/2+O(j\log(j+1)).                            \tag{5}
$$
For clarity, apply §§1–2 there to a single block with $d=j+2$. No bidirected edges are present, so no vertices are removed. There are $h=O(j)$ distinguished vertices. On fixed distinguished labels the direct arcs have $\exp(O(j\log(j+1)))$ possible descriptions, since there are $O(j)$ arcs. Use the full weak-component and ordered strong-component description from §2, without grouping, at the same cost by assigning two indices to each distinguished vertex. Then at most $B_j=j^2/2+O(j)$ pairs are allowed. For $s=h+t$ there are $\binom{s}h$ choices of distinguished labels and at most $B_j^t$ assignments for the other vertices given the description. Since $\binom{s}h/(s-1)!=s/(h!t!)$, summing over $t$ gives the upper bound in (5).

For the lower bound use the chain construction of §4 there with $h=j+1$, one forced path and $t$ additional paths, without any forest. Fix the chain labels and order and the forced path label. The other $t$ labels have $B'_j=\binom{j+1}2$ choices each. Taking $t=B'_j$ gives
$$
 W_j\ge (B'_j)^t/(t+h)!\ge \exp(j^2/2-O(j\log(j+1)))
$$
by Stirling. This bound uses only $s=O(j^2)$ vertices.

## Transition

Dropping $(n)_S/n^S\le1$ in (4), the total divided by $n^{n-2}$ is bounded by the coefficient of $z^r$ in $\exp(n\sum_{j\ge1} W_j z^j)$, interpreted formally. The contribution with only fans is asymptotic to $(n W_1)^r/r!$ for $r=O(\log n)$. Indeed under the product weights in (3) the fan sizes have bounded second moment, hence $\mathbf E S^2=O(r^2)$, and $1-(n)_S/n^S\le S^2/n$. The ratio of the upper bound to $(n W_1)^r/r!$ lies between one and
$$
             \exp\left(\sum_{j=2}^r n^{1-j} W_j (r/W_1)^j\right)
$$
by bounding each falling factorial of $r$ by the corresponding power. For $r\le(2-\epsilon)\log n$ the sum tends to zero. Indeed $j^2/(j-1)\le j+2$ for $j\ge2$, so by (5) each summand is at most $n^{-\epsilon(j-1)/4}$ for large $n$. This proves (1) and the fan assertion.

For $r/\log n\to\alpha$, the fan term and the single block construction in (5) give both lower bounds in (2), since $S=O((\log n)^2)$ for that single block. Conversely the logarithm of the normalized contribution for a list of deficits, after summing over sizes, is at most
$$
 k\log n+\frac12\sum_i j_i^2+O(r\log(r+1))
 \le k\log n+\frac12(r-k)^2+O(r\log(r+1)).
$$
The second bound uses $\sum_i(j_i-1)^2\le(r-k)^2$. Maximizing the convex quadratic in $0\le k\le r$ and summing over at most $2^r$ compositions proves (2). For $\alpha>2$ the endpoint $k=0$ is the unique maximizer on this scale, so $k/r\to0$ in probability. For $k=o(r)$ the bound $\sum j_i^2\le r\max_i j_i$ forces $\max_i j_i/r\to1$ in probability, as claimed.
