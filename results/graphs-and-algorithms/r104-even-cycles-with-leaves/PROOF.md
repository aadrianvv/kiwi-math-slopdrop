# The diagonal Ramsey number of an even cycle with leaves at one vertex

**Research draft, 12 December 2026.** Proposed written proof. No external review or formal verification. The complete argument uses this file and the [unbalanced case](equality.md) and requires no computation.

Write $H_{m,k}$ for a $2m$-cycle with $k$ new leaves attached to a single vertex. Copies need not be induced. Let $R(H)$ denote the least $N$ for which every red-blue colouring of $K_N$ has a monochromatic copy of $H$.

**Theorem.** For all integers $m\ge4$ and $k\ge1$,
$$
R(H_{m,k})=\max\{3m+k-1,\ 2m+2k-1\}.
$$

[Low and Kapbasov, Conjecture 4.2](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf) predict the first term for $k<m$ and the star number $R(K_{1,k+m})$ for $k\ge m$. The latter is $2k+2m-1$ for $k+m$ even and $2k+2m$ for $k+m$ odd. Thus the proposed formula agrees with the small-leaf prediction and removes the parity dependence in the large-leaf range. The lower bounds are theirs. Their Theorem 3.13 gives the small-leaf answer through $k=\lceil(2m+1)/4\rceil=\lfloor m/2\rfloor+1$.

[Shah, Theorem 1.1 and Question 6.1](https://arxiv.org/abs/2612.03131v1) disproves the odd-sum prediction for $m=3$ and asks if the smaller value holds for every $m\ge4$, $k\ge m$ of odd sum. The theorem answers that question affirmatively. Shah's split around a centre and subsequent use of a blue cycle motivate our large-leaf proof. Together with the known hexagon results summarized in Shah's Table 1, the formula also holds for $m=3$.

## Fewer than $m$ leaves

Suppose $1\le k<m$. For the lower bound take two red cliques of sizes $2m+k-1$ and $m-1$, with blue edges between them. The red components are too small and blue has no $2m$-cycle.

For the upper bound assume a colouring of $K_{3m+k-1}$ avoids the target. There is a monochromatic $2m$-cycle by the classical even-cycle Ramsey theorem $R(C_{2m})=3m-1$ of Faudree–Schelp and Rosta (see the references in Shah). Let $X$ be the vertex set of **any** such cycle, say red, and $Y$ the remaining $m+k-1$ vertices. Every vertex of $X$ has at least $m$ blue neighbours in $Y$, since $k$ red ones suffice for the target.

The crucial freedom is that **every** $m$-subset $T$ of $X$ lies on a blue $2m$-cycle alternating between $T$ and $Y$. Indeed the blue bipartite graph has degrees at least $m$ on the $m$-vertex side and $|Y|\le2m-2$, so [Jackson's theorem, quoted as KLZ Theorem 1.1](https://arxiv.org/abs/1905.03758v1) applies.

Fix $x\in X$. Write $a,b$ for its numbers of blue neighbours in $X,Y$ respectively. Choose $T$ containing $x$ so the $m$ omitted vertices include $\min(a,m)$ blue neighbours of $x$. Off the resulting blue cycle, $x$ has at least
$$
\min(a,m)+b-m
$$
blue neighbours. Since $b\ge m$ and $k<m$, avoiding the target forces $a<k$ and $a+b\le m+k-1$.

Thus every vertex of a red cycle of length $2m$ has blue degree at most $m+k-1$. The colour-reversed assertion holds for every blue cycle of that length. But $x$ lies on cycles of both colours, so its total degree is at most $2m+2k-2<3m+k-2$, impossible.

## At least $m$ leaves

Suppose $k\ge m$. Put $h=k+m-1$. Two red cliques of size $h$ with blue edges between them give the lower bound. A red component is too small, and a blue $2m$-cycle uses $m$ vertices of each clique, leaving only $k-1$ blue neighbours off the cycle at each vertex.

Consider now a colouring of $K_{2h+1}$. A cycle of one colour with a vertex having at least $k$ neighbours of that colour off it suffices.

### Balanced colourings

Suppose first every vertex has degree $h$ in each colour. The handshake lemma forces $h$ even, hence $k\ge m+1$. At a fixed vertex $v$ let $A,B$ be its red and blue neighbourhoods. Counting the edges between them by summing red degrees on $B$ and blue degrees on $A$ gives
$$
e_R(B)+e_B(A)=h^2/2.
$$
After a colour exchange, the red graph on $B$ has average degree at least $h/2\ge m$. A longest red path in $B$ has $s\ge m+1$ vertices by the Erdős–Gallai path theorem. We seek a red path on $2m-1$ vertices outside $v$, ending on both sides in $A$ and containing at least $m$ vertices of $B$. Closing through $v$ gives the cycle and leaves at least $h-(m-1)=k$ spare red neighbours of $v$.

**Long path.** If $s\ge2m-3$, take a subpath on $2m-3$ vertices in $B$. Each endpoint has a red neighbour in $A$, since its red degree is $h$ and $v$ is blue to it. If the two neighbours can be chosen distinct, add them at the ends to finish.

Otherwise both endpoints have the same unique red neighbour $a$ in $A$ and are red to all other vertices of $B$. Call a vertex of $B$ special if it has a red neighbour in $A$ different from $a$. Some special vertex exists, since otherwise $a$ is red to all of $B$ and to $v$. If the path contains a special vertex, close it to a cycle using the edge between its two universal endpoints. Open this cycle by deleting an edge between a special and a non-special vertex, which exists since the original endpoints are non-special. If no path vertex is special, prepend any special vertex and discard the final vertex. In either case the new path has one special and one non-special endpoint. They permit distinct red neighbours in $A$ as required.

**Short path.** Suppose $m+1\le s\le2m-4$ and write the longest path as $x_1,\ldots,x_s$. Reserve a red neighbour $a\in A$ of $x_2$. Greedily extend on the right, now using either set but avoiding $v,a$, to a red path $x_1,\ldots,x_L$ with $L=2m-2$. This works since at length $j<L$ at most $j-1+2<h$ red neighbours of the last vertex are forbidden.

If the final vertex is in $A$, prepend an unused red neighbour of $x_1$ in $A$ and finish. Indeed $x_1$ has at least $h-s+1$ red neighbours in $A$ by maximality of the original path, and at most $L-s$ have been used. This step also works after any reordering of the extension that leaves the initial path in place.

Suppose $b=x_L\in B$. If $b$ has a red neighbour $a'\in A$ outside the path with $a'\ne a$, use
$$
a,x_2,\ldots,x_L,a'.
$$
The reserved vertex allows us to discard $x_1$ while retaining at least $s-1\ge m$ vertices of $B$.

Otherwise rotate the extension as follows. In the original path on $s$ vertices, $b$ cannot have a red edge to either endpoint or to two consecutive vertices, since each would yield a longer path in $B$. Thus $b$ has at most $\lfloor(s-1)/2\rfloor$ red neighbours there and at most $h-s-1$ more within $B$. At least $s+1-\lfloor(s-1)/2\rfloor$ red neighbours lie in $A$. Except possibly for $a$, they all occur in the extension $x_{s+1},\ldots,x_L$. More than half of the $L-s$ positions are therefore occupied by such neighbours, since $L-s\le m-3<s$. Each has a successor since $x_L=b$. Some such $x_i$ has successor $x_{i+1}\in A$, as otherwise their distinct successors would all be in $B$. The red path
$$
x_1,\ldots,x_i,b,x_{L-1},\ldots,x_{i+1}
$$
ends in $A$, reducing to the earlier case. This completes the balanced proof.

### Unbalanced colourings

In the unbalanced case choose $v$ with at least $k+m$ red neighbours, exchanging colours if needed. Let $A$ be any $k+m$ of them and let $B$ be the other $k+m-2$ vertices apart from $v$. Edges from $v$ to $B$ are unrestricted. A red $2m$-cycle through $v$ using at most $m$ vertices of $A$ suffices. Assume there is no monochromatic target.

For $k=m$, the [boundary argument](equality.md) produces a blue $2m$-cycle between $A$ and $B$ under this assumption. For $k>m$ we give the argument here. We use [Kostochka, Luo and Zirlin (KLZ), Theorem 1.7](https://arxiv.org/abs/1905.03758v1). With $m$ rows of degrees at least $d>m$ against $2d-1$ columns, failure of a cycle through all rows forces exactly two distinct row neighbourhoods, each of size $d$, meeting in one column.

Take $A'\subseteq A$ of largest odd size $2d-1$, so $d>m$. At most $m-2$ vertices of $B$ have at least $d$ red neighbours in $A'$. Otherwise take $m-1$ of them together with $v$ as rows in the red graph to $A'$. The full row $v$ precludes the two-neighbourhood exception, producing a sufficient cycle.

Let $W$ consist of all rows in $B$ of blue degree at least $d$ into $A'$. Thus $|W|\ge k$. We claim there is a blue $2m$-cycle between $A'$ and $B$. If not, every $m$-subset of $W$ exhibits the two-neighbourhood exception. Since any three rows extend to such a subset, there are exactly two blue neighbourhoods throughout $W$. Write these as $P\cup\{z\}$ and $Q\cup\{z\}$ where $P,Q$ are disjoint of size $d-1\ge m$. Thus each row of $W$ sees one of $P,Q$ entirely in red, and both types occur.

If some row of $B$ has a red neighbour in each of $P,Q$, it lies outside $W$. Use it to join a block of rows from each type in $W$, taking $m-2$ rows of $W$ in total, at least one per type. Close this sequence of $m-1$ rows through $v$ using distinct red columns between successive rows. For each block the columns come from its own red side, with the column incident to the joining row chosen first. Each side needs at most $m$ columns. This is a sufficient cycle. Otherwise each row outside $W$ with red degree at least $d$ into $A'$ contains all of $P$ or all of $Q$ in red. Among $|B|\ge 2m-1$ rows, at least $m-1$ therefore share a whole red side. Together with $v$ these again give a sufficient cycle. This proves the claim.

With this blue cycle in hand, the [uniform unbalanced proof](equality.md) now gives a red target for every $k\ge m$. This finishes the argument.

### Checks and literature

The [earlier small-case check](check_four.py) for $(m,k)=(4,5)$ is retained for comparison with the earlier proof in the branch history. The current proof works without it. The principal review targets are the common-core matching argument and the exchanges on a longest cycle in the companion file.

The target was checked against Low–Kapbasov's original conjecture and Shah's December 2026 preprint, including its discussion of Yu and Li's broom numbers. The balanced path estimate is the classical Erdős–Gallai theorem that a graph on $h$ vertices with no path on $s$ vertices has at most $(s-2)h/2$ edges. Searches of the 2026 arXiv combinatorics lists and arXiv search results for Ramsey numbers and pendant edges, and checks for the source identifiers, authors and subject in the Kiwi catalog and the available solved-conjectures comparison tree, located no earlier matching general formula for these parameters. This is a bounded search. Independent work and results under different terminology remain possible.

## A consequence for two different leaf counts

Let $m\ge4$ and $1\le a\le b\le a+m$. Then the off-diagonal number for a red $H_{m,a}$ or blue $H_{m,b}$ is also $\max\{3m+b-1,2m+2b-1\}$. The diagonal theorem for $b$ gives the upper bound. For $b<m$ take blue cliques of sizes $2m+b-1$ and $m-1$ with red cross edges. For $b\ge m$ take red cliques of size $m+b-1$ each with blue cross edges. Each red clique has fewer than $2m+a$ vertices by the hypothesis, and a blue cycle leaves at most $b-1$ blue neighbours unused. This simple consequence does not claim that every individual off-diagonal case is new.
