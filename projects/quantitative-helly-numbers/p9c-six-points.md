# The six-point lattice Helly number in every dimension

The [general construction](p9b-exact-small-counts.md) now gives a shorter proof for $d\ge5$. The low-dimensional bounds and certificates below are still needed.

**Proposed theorem.** For every $d\ge1$,
$$
g(\mathbb Z^d,6)=c(\mathbb Z^d,6)=
\begin{cases}
2 & d=1,\\
8 & d=2,\\
20 & d=3,\\
40 & d=4,\\
2^{d+1}+14 & d\ge5.
\end{cases}
$$
Here $g(\mathbb Z^d,k)$ is the maximum number of vertices of a lattice polytope with exactly $k$ other lattice points. The quantitative Helly number $c(\mathbb Z^d,k)$ asks how many sets suffice to preserve an intersection of exactly $k$ lattice points from a finite family of convex sets.

The one-dimensional claim for $g$ is elementary and [Averkov et al., Figure 3](https://arxiv.org/abs/1602.07839) give the planar case. The proposed new values start at dimension three.

This extends the [five-point proof in Wave 2.6](../../partials/wave-2-6-helly-five-all-dimensions/PROOF.md). We use its parity method and opposite-orthant lift. The extra difficulty in dimension five is choosing twelve vectors supported on five coordinates in a way that preserves the vertices supported on three coordinates and simultaneously permits the lift. The [Python certificate](supporting/geom26/check.py) uses only the standard library. Run `python3 projects/quantitative-helly-numbers/supporting/geom26/check.py` from the repository root with assertions enabled. It is part of the proof for dimensions three and four, and checks the small tables used from dimension five onward. The six-point result is a research draft without formal verification or external review.

## Prior upper bound and the dimension needed for equality

[Horace Dong, Paper 28, charging proposition and Remark 1](https://github.com/Horace-Maxwell/ai4math-results/blob/v1.28.0/papers/quantitative-helly-five/note.tex) already gives
$$
g(\mathbb Z^d,k)\le 2^{d+1}+\binom{k}{3}-k.
$$
That paper also proves the exact five-point theorem. We recall the charging proof to analyze equality. Let $S$ be all lattice points of the polytope, including the set $X$ of its $k$ nonvertices. For each parity $r$ in $\mathbb F_2^d$ put $S_r=\{v\in S:v\equiv r\bmod 2\}$. A triple of distinct points of $S_r$ has three distinct pairwise midpoints in $X$. Their parity sum is $r$, and they determine the original triple by adding two midpoints and subtracting the third in all three ways. This is valid for collinear triples too. Consequently
$$
 |S|\le 2^{d+1}+\sum_r\binom{|S_r|}{3}\le 2^{d+1}+\binom{k}{3},
$$
using $m\le 2+\binom m3$ for nonnegative integers $m$. Subtract $k$ to get the bound.

For equality, every $S_r$ must have size two or three and every triple from $X$ must occur. Hence all triples of $X$ have different parity sums. For $k=6$ this requires affine independence of the six parities. Any nonempty even subset with parity sum zero would give two triples with equal sums by splitting it in half and completing both halves with the same unused indices. Thus $d\ge5$ is necessary.

In fact for $k=6$ and $d\le4$ the same argument gives at most $2^{d+1}+8$ vertices. If $|S_r|\ge4$ then its four triples from any four points of $S_r$ give four different triples from $X$ with the same parity sum. Let $w_r$ be the number of triples from $X$ with sum $r$ and put $a_r=(|S_r|-2)_+$. Then $\binom{a_r+2}{3}\le w_r$ and $\sum_r w_r=20$. If the affine rank of the six parities is at most three, at most eight $w_r$ are positive. Since $\binom{a+2}{3}\ge 1+3(a-1)$ for $a\ge1$, this gives $\sum_r a_r\le 8+(20-8)/3=12$. At rank four there is exactly one nonempty even subset of indices with sum zero. It has size $2j$ with $1\le j\le3$. Each triple from $X$ has at most one other triple with the same parity sum, obtained by taking the symmetric difference with that subset. The number of colliding pairs is
$$
 \tfrac12\binom{2j}{j}\binom{6-2j}{3-j}\in\{6,10\}.
$$
Hence $w_r\le2$, so $a_r\le1$ and $\sum_r a_r\le14$. Subtracting six gives the claimed improvement. The argument also shows that the construction below attains the charging bound in the least possible dimension.

## The bound in dimension three

We use the parity capacities of Dong's five-point paper. For each of the $\binom{13}{6}=1716$ multisets of six elements of $\mathbb F_2^3$, count $w_r$ from all twenty index triples, allowing repeated signatures at different indices. Each $|S_r|$ is at most
$$
 b(w_r)=\max\{j\in\{0,\ldots,6\}:\tbinom j3\le w_r\},
$$
where $j\ge7$ is impossible since $w_r\le20$. The maximum of $\sum_r b(w_r)$ is 26. The function `upper(3)` checks this by encoding signatures as integers from zero through seven and using bitwise XOR. Subtracting six gives $g(\mathbb Z^3,6)\le20$.

## Certificates in dimensions three and four

In each case take the convex hull of $B$ and denote the six intended nonvertices by $X$. All coordinates lie in $\{-1,0,1,2\}$. Write $e_i$ for unit vectors.

**Dimension three.** Put $\mathbf1=(1,1,1)$, $X=\{0,1\}^3\setminus\{0,\mathbf1\}$, and $E=\{0,2e_1,2e_2,2e_3\}$. Start $B$ with $E\cup(\mathbf1-E)$. For each $x\in X$ take $u=e_2$ if $x=e_3$ or $\mathbf1-e_3$, and $u=e_3$ otherwise. Add both points
$$
 2u-x,\qquad 2(\mathbf1-u)-x.
$$

**Dimension four.** Split the coordinates into two pairs. Put $C=\{0,1\}^2$, $E=\{(1,0),(0,1)\}$, and
$$
 X=(C\times\{0\})\cup(\{0\}\times E),
$$
where $0$ denotes a zero pair. Start $B$ with the eight points $((i,j),0)$ where one entry of $(i,j)$ is in $\{0,1\}$ and the other is in $\{-1,2\}$. For every $x\in C$ add
$$
 (-x,(1,1)),\quad (x,(-1,1)),\quad (x,(1,-1)).
$$
For each $s\in E$ add $(x,-s)$ for every $x\in C$ and $(\pm x,s)$ for every nonzero $x\in C$.

**Exact check.** The function `certify` checks that $B$ has 20 and 40 elements, respectively, and that every $x\in X$ is the midpoint of two points of $B$. For each integer vector $w\in[-4,4]^d$ compute $m_w=\max_{b\in B} w\cdot b$. Each member of $B$ uniquely attains this maximum for some $w$, proving extremality. Starting with the coordinate bounding box of $B$, remove lattice points violating any inequality $w\cdot x\le m_w$. The survivors are exactly $B\cup X$. These halfspaces contain the hull, so this finite test suffices regardless of whether all facets have been found. The script also checks a planar example with eight vertices.

## A five-dimensional polytope

Work in $\{x\in\mathbb Z^6:\sum_i x_i=1\}$ with indices $V=\{0,1,2,3,4,5\}$, dropping the last coordinate to identify this lattice with $\mathbb Z^5$. Use the following generators for $P$.

* Take all 60 vectors $G=e_i+e_j-e_k$ with distinct indices and unordered positive pair.
* Take the six vectors $Y_i=2e_{i+1}-e_i$, using indices modulo six.
* For each omitted index $o$ and each sign $\sigma$ take a vector $W_o^\sigma$ with coordinate zero at $o$, negative ones on the indicated pair and positive ones elsewhere.

| $o$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| $+$ | 15 | 35 | 04 | 12 | 23 | 34 |
| $-$ | 24 | 02 | 13 | 45 | 05 | 01 |

The twelve negative pairs are distinct. At each omitted index the two pairs are disjoint. For each fixed $k$ form a partial map sending $o$ to the partner of $k$ whenever a pair at $o$ contains $k$. None of these six maps has a directed three-cycle, as can be checked in the table.

Each $Y_i$ is exposed by coordinate $i+1$. The simultaneous minimum $-1$ on a prescribed negative pair isolates its unique $W$, if present. For $G=e_i+e_j-e_k$, restrict to $x_k=-1$ and $x_i+x_j=2$, both supporting equalities. Besides $G$, there is at most one $Y$ on that face. Each $W$ there restricts on the three residual indices $V\setminus\{i,j,k\}$ to $e_s-e_t$ where $t$ is the partner of $k$, $o$ is the omitted index, and $s$ is the third residual index.

The arcs $t\to s$ are acyclic. A two-cycle would require two pairs containing $k$ at the same omitted index. A three-cycle would induce a three-cycle of the partial map $o\mapsto t$ on these same indices. Thus a linear functional increasing along the arcs has strictly positive value on every such residual vector. Both $G$ and any $Y$ on this face have zero residual vector. Consequently a convex representation of $G$ by other generators could use only the lone possible $Y$, which is impossible.

Any lattice point with a coordinate at least two is a $Y$. All others have entries in $\{-1,0,1\}$ summing to one. With two negative entries the point is forced to be a chosen $W$ by the simultaneous minima. With one negative entry it is a $G$, and with none it is a unit vector. Each $e_i$ is the midpoint of two $G$ vectors by exchanging the two indices other than $i$. Thus $P$ has exactly $78=2^6+14$ vertices and six other lattice points.

## Two smaller polytopes and the lift

For each sign take all six $e_i$, all six $W_o^\sigma$ of that sign and one $G$ from each of the twenty index triples. To specify the choices use the following rows of ranks, with entries in each string indexed by $0,\ldots,5$.

| $i$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| $+$ | 034521 | 103452 | 120435 | 541023 | 152304 | 235140 |
| $-$ | 021543 | 402153 | 420315 | 514023 | 453201 | 325410 |

In a triple allow $k$ as the negative index if each of the other two indices ranks $k$ higher in its row than it ranks the other positive index. For every triple one can choose distinct allowed indices for the two signs. This is a twenty-triple check from the table. Also, whenever $i$ is positive in $W_o^\sigma$, the highest rank in row $i$ of that sign outside $\{i,o\}$ belongs to a negative index. These are precisely the two rank tests in [supporting/geom26/check.py](supporting/geom26/check.py).

Denote the two hulls by $Q_+,Q_-$. To expose $e_i$ in either hull give coordinate $i$ weight $3^6$ and each other coordinate weight three raised to its rank in row $i$. A selected $G$ with positive $i$ has lower value by the allowed-index rule. For a selected $W$ with positive $i$ the highest remaining weight on its support is negative in that vector and exceeds the sum of the two remaining positive weights. Every generator with coordinate $i$ nonpositive has smaller value as well. The other selected points are already vertices of $P$. No omitted vertex of $P$ can occur in either smaller hull unless selected. Hence each hull has exactly 32 lattice points, all vertices, and the two selections of vertices of $P$ are disjoint.

For $s=d-5>0$, take the convex hull of
$$
 P\times\{0\},\qquad Q_+\times[0,1]^s,\qquad Q_-\times[-1,0]^s .
$$
The zero layer is $P$. Every nonzero lattice layer uses just one product, as a coordinate of absolute value one forces every term of a convex combination into that product. Each such layer is exposed in the projection by giving weight one on the ones and $-1/(2s)$ on the zeros for a positive layer, or negating these weights for a negative layer. All 32 points in it are extreme. A vertex of $P$ in the zero layer remains extreme since any decomposition must project to that very vertex, which is selected on at most one side. Thus the vertex count is
$$
 78+64(2^s-1)=2^{d+1}+14,
$$
with exactly six nonvertices as before.

Finally [Averkov et al., Theorem 2](https://arxiv.org/abs/1602.07839) give $c(\mathbb Z^d,6)=\max\{c(\mathbb Z^d,5)-1,g(\mathbb Z^d,6)\}$. The cited five-point result yields the claimed Helly number. Indeed the five-point values are $2,7,18,37$ in dimensions one through four and $2^{d+1}+5$ thereafter. This resolves the equality $c=g$ for six points. [Open question 3 of Averkov et al.](https://arxiv.org/abs/1602.07839) concerns the existence of a strict inequality at some parameter pair and remains open here.

**Search scope.** Searches of DataCite, GitHub and recent arXiv combinatorics listings for quantitative Helly results and nonvertex lattice points led to the five-point work and the general upper bound credited above. We did not find an earlier six-point construction meeting this bound. This search does not establish priority.
