# Approximating the minimum line distortion of general unweighted graphs

Research draft. Proposed proof, not externally reviewed.

Let $G=(V,E)$ be a connected unweighted graph, $n=|V|\ge2$, with shortest-path distance $d_G$. Its line distortion $c$ is the minimum $D$ for which
$$
d_G(x,y)\le |f(x)-f(y)|\le D\,d_G(x,y)
\qquad (x,y\in V)
$$
is possible on the real line.

**Theorem.** There is a randomized algorithm of expected polynomial running time returning a noncontracting embedding of distortion
$$
\widetilde O\big(\min\{n,c^{3/2}\}\big).
$$
In particular this is a $\widetilde O(\min\{\sqrt c,n^{1/3}\})$ approximation. The tilde hides only powers of $\log(2n)$. The output guarantee holds on every successful termination.

**Comparison.** [Sidiropoulos, Bădoiu, Dhamdhere, Gupta, Indyk, Rabinovich, Räcke and Ravi, *Approximation Algorithms for Low-Distortion Embeddings into Low-Dimensional Spaces*, SIAM J. Discrete Math. 33 (2019), pp. 454–473, in particular p. 455 and §§2–3](https://www.contrib.andrew.cmu.edu/~ravi/sidma-2019.pdf#page=2) give $O(c)$- and $O(\sqrt n)$-approximation guarantees on unweighted graphs and already obtain the two improved exponents above for **unweighted trees**. See also [Dragan, Köhler and Leitert, *Line-Distortion, Bandwidth and Path-Length of a Graph*](https://arxiv.org/abs/1409.8389) for general graph bounds and the use of dominating paths. The result claimed here is the transfer of the improved powers to all unweighted graphs, not an improvement for trees, a constant-factor approximation or a result on weighted graphs.

The point is to control the cost of connecting a short bin of a rounded bandwidth layout in the original graph. We give the layout an oriented coarse coordinate and use a separate family of **descendant span constraints** on each enlarged ball. Their validity uses average stretch before rounding; in the final construction we may choose a different spanning tree in each bin.

## 1. Spanning trees used in the constraints

We use a polynomial-size list of spanning trees of $G$ (repetitions allowed), sampled uniformly from the list, with
$$
W=\max_{xy\in E}\mathbb E_T d_T(x,y)=\log^{O(1)}(2n).
\tag{1}
$$
Hence $\mathbb E_T d_T(x,y)\le Wd_G(x,y)$ on every pair. These are actual subgraph trees. The distributional theorem is classical; see e.g. [Abraham–Bartal–Neiman, *Nearly Tight Low Stretch Spanning Trees*, Theorem 1](https://arxiv.org/abs/0808.2017). To specify how to obtain a finite list with polynomial resources, we include a reduction using only the polynomial-time average-stretch theorem of [Elkin–Emek–Spielman–Teng, *Lower-Stretch Spanning Trees*, pp. 2–3](https://arxiv.org/pdf/cs/0411064#page=2) for simple unweighted graphs. No oracle for exact sampling from a distribution on trees is needed.

Given positive rational edge demands $p_e$ summing to one, put $m=|E|$. Replace each edge $e$ by $\lceil m p_e\rceil$ internally disjoint length-two paths on fresh intermediate vertices, obtaining a simple unweighted graph with at most $4m$ edges. In a low-average-stretch spanning tree of this graph, the two-edge paths present in full give, on suppression of their midpoints, a spanning tree $T$ of the original graph: all remaining new vertices are leaves. For each copy of $e=xy$, the sum of the two edge stretches is at least the tree distance between $x$ and $y$, namely $2d_T(x,y)$. Thus $\sum p_e d_T(e)\le B$ for a polylogarithmic $B$ independent of the demands. Here $d_T(e)$ denotes the distance between the endpoints of $e$.

Start with weights one and take $N=n^2$ rounds. In each round normalize the weights to probabilities $p_e$, take such a tree, then multiply each weight by $1+d_T(e)/n$. Total weight increases by a factor at most $1+B/n$, while for each edge the log of its weight increases by at least $d_T(e)/(2n)$. Therefore the uniform list of these $N$ trees has $W\le2B+2n\log(m)/N$. All weights have polynomial bit lengths. This argument uses edge demands, not changes in the lengths defining $d_G$.

## 2. A layout relaxation with local span budgets

We can try all integers $1\le D\le2n$ and all ordered pairs $s,t$ of distinct vertices. Indeed the first visits on a traversal of a doubled spanning tree give a noncontracting layout of span at most $2(n-1)$; and in any given order one may reduce consecutive gaps to the corresponding graph distances without losing non-contraction, so the optimum is attained and integral (maximum expansion is attained on an edge). The value $D=c$ with $s,t$ the first and last vertices in an optimum order is among the guesses.

Fix a shortest $s$–$t$ path $P$ and put $r(x)=d_G(s,x)$. Reject guesses for which some vertex has graph distance more than $D$ to $P$. For the optimum guess every position $f(x)$ lies between the two extreme positions, and along $P$ consecutive values differ by at most $D$, so a vertex of $P$ is within $D$ of $f(x)$ in the layout, and hence in the graph.

Use a metric $\delta$ on $V$ and a scalar $h$ with $h(s)=0$, subject to
$$
\begin{aligned}
d_G(x,y)&\le\delta(x,y)\le Dd_G(x,y),\\
|h(x)-h(y)|&\le\delta(x,y),\\
h(y)-h(x)&\ge\delta(x,y)\quad\text{if } r(y)>r(x)+D,\\
\sum_{y\in V}(R-\delta(x,y))_+&\le3 R^2
\quad\text{for each }x,\quad R=1,2,4,\ldots,2^{\lceil\log_2(16n^2)\rceil}.
\end{aligned} \tag{2}
$$
Use triangle inequalities and the usual linearization of positive parts. In particular for $a\ge1$,
$$
|B_\delta(x,a)|\le24a,
\tag{3}
$$
by taking $2a\le R<4a$ (or using the trivial bound if $a$ is too large).

For each center $v$, put $B'_v=B_G(v,12D)$, using closed graph balls. Root each listed tree at $v$, write $z_e$ for the child endpoint of its edge $e$, and $T_e$ for all descendants including $z_e$. For edges with $z_e\in B'_v$, require nonnegative variables $l_{v,T,e}$ with
$$
\begin{aligned}
 l_{v,T,e}&\ge\delta(z_e,y)\qquad(y\in T_e\cap B'_v),\\
 \mathbb E_T\sum_{e:z_e\in B'_v} l_{v,T,e}&\le400 W D^3.
\end{aligned}\tag{4}
$$
There is a separate budget for every center. This is a rational linear program of polynomial size.

**Feasibility for the optimum guess.** Translate the optimal noncontracting layout $f$ so that $f(s)=0<f(t)$ (reflect if needed), and put $\delta(x,y)=|f(x)-f(y)|$, $h=f$. If $f(y)<f(x)$, on a shortest $s$–$x$ path a vertex has layout position within $D$ of $f(y)$, implying $r(y)\le r(x)+D$. This proves the oriented constraint. Unit separation proves the spreading constraint in (2).

For (4), give $l_{v,T,e}$ the length of the smallest interval containing $f(T_e\cap B'_v)$. The range of $f$ on $B'_v$ has length at most $24D^2$. Cover that range by at most $24D+1$ successive closed intervals $I$ of length $D$, starting at its minimum and stopping at the first interval reaching the maximum. For each $I$ let $I^+$ be its enlargement by $D$ at both ends. There is an anchor $b\in B'_v$ with $f(b)\in I^+$, since $B'_v$ is connected and edge jumps are at most $D$.

For each $T$, if the span interval for an edge $e$ meets $I$, then $T_e$ contains a point $y$ with $f(y)\in I^+$. Indeed take the path in $T_e$ between two extremes defining the span, possibly a single vertex. It need not remain in $B'_v$, but every edge is a graph edge. Thus each such $e$ belongs to the union of paths in $T$ from $v$ to the points of $f^{-1}(I^+)$. The size of that union is at most the distance in $T$ from $v$ to $b$ plus the sum of consecutive distances in $T$ when all points of $f^{-1}(I^+)$ are taken in $f$-order: the indicated paths together give a connected subgraph containing those points and $v$. The expected size is therefore at most
$$
W(12D+3D).
$$
Here the second term uses non-contraction and telescoping over the fixed layout window. No tree-dependent choice of points is made in this estimate. Summing over $I$, each with multiplier $D$, bounds the expected sum of spans by $(24D+1)D\cdot 15WD\le400WD^3$.

## 3. A rounded coordinate

For a feasible guess we construct a rational scalar $g$ with
$$
\begin{aligned}
 |g(x)-g(y)|&\le 3L\delta(x,y),\\
 g(y)-g(x)&\ge L\delta(x,y)\quad\text{if }r(y)>r(x)+D,\\
 \#\{x:\lfloor g(x)\rfloor=i\}&\le H\quad(i\in\mathbb Z),
\end{aligned}\tag{5}
$$
where $L,H$ are polylogarithmic. This is a bandwidth-style spreading argument; compare [Feige, *Approximating the Bandwidth via Volume Respecting Embeddings*](https://doi.org/10.1006/jcss.1999.1682). We give details because the rounding has a deterministic shift and must control all pairs in the extra constraints.

Put $m_0=8\lceil\log_2(2n)\rceil$. For each dyadic $a$ from $1/8$ up to $2^{\lceil\log_2(4n^2)\rceil}$ form $m_0$ independent partitions of $(V,\delta)$ into cells of diameter at most $4a$. Arrange that for every $x$ and every $a$ some partition at that scale contains $B_\delta(x,\tau)$ in the cell of $x$, where $\tau=a/(2m_0)$. Here is a direct construction. In one trial take a radius $R$ uniformly from $a+2j\tau$, $1\le j\le m_0$, and a uniform permutation of centers. Assign each point to the first center within $R$. If the first center in $B_\delta(x,R+\tau)$ belongs to $B_\delta(x,R-\tau)$, padding holds. The failure probability for fixed $R$ is at most
$$
\log |B_\delta(x,R+\tau)|-\log |B_\delta(x,R-\tau)|.
$$
Averaging telescopes to at most $(\log n)/m_0$. Independent trials and a union bound show a constant probability of full success; equivalently one may resample a given scale until all points are padded at least once there. Verify this condition explicitly.

Let $L$ be the total number of partitions. For each cell $A$ of each partition, use the function
$$
\psi_A(x)=\min\{\tau,\delta(x,V\setminus A)\},
$$
with distance to the empty set taken as infinite. Give each cell an independent coefficient $U_A$ uniform on $\{0,1/M,\ldots,(M-1)/M\}$ with $M=2^{\lceil\log_2(4n^2)\rceil}$. Set
$$
g(x)=2Lh(x)+\sum_A U_A\psi_A(x).
$$
The sum for a single partition is $1$-Lipschitz for $\delta$: within a cell this is immediate and across two cells the nonnegative values at the two points are each bounded by their distance. This proves the first two requirements in (5).

For the third, consider an ordered tuple of $k$ distinct vertices. For each $x_i$ after the first, let $a_i$ be its distance to the previous set in $\delta$. Take a scale $a\in[a_i/8,a_i/4)$ and a cell padding $x_i$ at that scale. Its bump has height $\tau$ at $x_i$ and is zero on earlier tuple entries by the diameter bound. Consequently these selected coefficients are distinct and can be exposed in tuple order after fixing the others, without later coefficients affecting earlier values. Conditionally, the probability that $x_i$ joins $x_1$ in its unit bin is at most
$$
1/M+1/\tau\le 20m_0/a_i.
$$
For any nonempty set $S$ of earlier points, (3) and unit separation in $\delta$ give
$$
\sum_{x\notin S}\frac1{\delta(x,S)}
\le \sum_{y\in S}\sum_{x\ne y}\frac1{\delta(x,y)}
\le 24|S|(1+\log n)
$$
by ordering distances from each $y$. With $K=1000m_0\lceil\log_2(2n)\rceil$, summation over all ordered tuples gives expected count of tuples in a common unit bin at most $nK^{k-1}(k-1)!$. Taking $k=\lceil 3\log_2(2n)\rceil$, a bin with at least $H=4Kk$ occupants gives at least $(2Kk)^k$ such tuples. Thus the probability of a violation is less than $1/2$. Check the bin counts and resample coefficients until they pass. All trials use polynomially many rational operations of polynomial bit length and give expected polynomial time.

## 4. Paying for a bin

Partition by $g$ into half-open bins of length $3LD$. Adjacent vertices lie in equal or consecutive bins by (5). In any one bin, or any two consecutive bins, the graph distance between any two members $x,y$ is at most $6D$. Indeed if their radii differ by more than $D$, use the second inequality in (5) and $\delta\ge d_G$. Otherwise choose points of $P$ within $D$ of each. The corresponding radii on the geodesic differ by at most $3D$, so $d_G(x,y)\le5D$.

Let $S$ be a nonempty bin and fix a member $v$. Thus $S\subset B_G(v,6D)$. Take a listed tree minimizing the sum in (4) for this $v$; that sum is at most $400 W D^3$. Call a tree edge active if $z_e\in B'_v$ and $T_e$ meets $S$. There are at most $400 W D^{3/2}$ active edges with $l_{v,T,e}\ge D^{3/2}$. Every other active edge has its own child endpoint within $3LD^{3/2}$ in the $g$-coordinate of some member of $S$, by (4) and (5). Distinct edges have distinct child endpoints. By the unit-bin bound in (5) this counts at most $O(HL D^{3/2})$ more. In total the number $A$ of active edges is $\widetilde O(D^{3/2})$.

These local counts suffice even if the tree paths back to $v$ exit the enlarged ball. Take the forest of $T$ induced on $B'_v$. For each component meeting $S$, connect its points of $S$ in the forest up to the top vertex of that component (the one closest to $v$ in $T$). Every edge used is active. If the top is not $v$, its parent is outside $B'_v$, so its graph distance from $v$ is $12D$. Thus the path from any representative of $S$ in that component to its top has at least $6D$ edges. Connect one such representative to $v$ by a shortest path in $G$ of length at most $6D$. The additional costs sum to at most $A$, since distinct components used disjoint active edges. This produces a connected graph containing $S$ with at most $2A$ edges.

Order the members of $S$ by first visits on a doubled spanning tree tour of this connected graph. The sum of graph distances between consecutive members is at most $4A$. Concatenate the bin orders in increasing order, placing each next point to the right of the last by their graph distance. This is noncontracting by the triangle inequality. There are no empty bins between occupied ones by connectedness and the edge condition. The transition between two successive bins costs at most $6D$, and each edge of $G$ spans at most two bin orders and one transition. The resulting distortion is therefore $\widetilde O(D^{3/2})$.

Take the best of the outputs over feasible guesses and the initial doubled-tree layout. The optimum guess is feasible, the tested rounding terminates in expected polynomial time, and the final expansion is measured exactly on graph edges. This proves the theorem.
