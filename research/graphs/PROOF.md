# The diagonal Ramsey number of an even cycle with many leaves

**Research draft, 12 December 2026.** Proposed written proof. No external review or formal verification.

Write $H_{m,k}$ for a $2m$-cycle with $k$ new leaves attached to a single vertex. Copies need not be induced. Let $R(H)$ denote the least $N$ for which every red-blue colouring of $K_N$ has a monochromatic copy of $H$.

**Theorem.** For integers $m\ge4$ and $k\ge m+1$,
$$
R(H_{m,k})=2k+2m-1.
$$

The single pair $(m,k)=(4,5)$ uses the finite supplement below. The proof for all other pairs is independent of computation.

[Low and Kapbasov, Conjecture 4.2](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf) predict the star number $R(K_{1,k+m})$ for $k\ge m$. This is $2k+2m-1$ for $k+m$ even and $2k+2m$ for $k+m$ odd. [Shah, Theorem 1.1 and Question 6.1](https://arxiv.org/abs/2612.03131v1) disproves the odd-sum prediction for $m=3$ and asks if the smaller value holds for every $m\ge4$, $k\ge m$ of odd sum. The theorem answers that question affirmatively throughout its range, since odd sum here forces $k\ge m+1$. The boundary $k=m$ and the small-leaf branch of the original conjecture are outside the claim. Shah's split around a centre and subsequent use of a blue cycle motivate the proof.

## Lower bound and balanced colourings

Put $h=k+m-1$. Two red cliques of size $h$ with blue edges between them give the lower bound. A red component is too small, and a blue $2m$-cycle uses $m$ vertices of each clique, leaving only $k-1$ blue neighbours off the cycle at each vertex.

Consider now a colouring of $K_{2h+1}$. A cycle of one colour with a vertex having at least $k$ neighbours of that colour off it suffices.

Suppose first every vertex has degree $h$ in each colour. At a fixed vertex $v$ let $A,B$ be its red and blue neighbourhoods. Counting the edges between them by summing red degrees on $B$ and blue degrees on $A$ gives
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

## Bipartite cycle tools

We use Theorems 1.6 and 1.7 of [Kostochka, Luo and Zirlin (KLZ)](https://arxiv.org/abs/1905.03758v1). Call the sides rows and columns. For $m$ rows of degrees at least $d\ge m$, the following suffice.

1. With $2d-1$ columns and $d>m$, failure of a cycle through all rows forces exactly two distinct row neighbourhoods, each of size $d$, meeting in one column. The other exception of KLZ Theorem 1.7 requires $d=m$.
2. With at most $3d-5$ columns and a 2-connected graph, there is a cycle through all rows. We use portions of the proof of this second result to accommodate columns of degree one.

Every such cycle has length $2m$.

## Obtaining a blue cycle

In the unbalanced case choose $v$ with at least $k+m$ red neighbours, exchanging colours if needed. Let $A$ be any $k+m$ of them and let $B$ be the other $k+m-2$ vertices apart from $v$. Edges from $v$ to $B$ are unrestricted. A red $2m$-cycle through $v$ using at most $m$ vertices of $A$ suffices. Assume there is no monochromatic target.

Take $A'\subseteq A$ of largest odd size $2d-1$, so $d>m$. At most $m-2$ vertices of $B$ have at least $d$ red neighbours in $A'$. Otherwise take $m-1$ of them together with $v$ as rows in the red graph to $A'$. The full row $v$ precludes the first tool's exception, producing a sufficient cycle.

Let $W$ consist of all rows in $B$ of blue degree at least $d$ into $A'$. Thus $|W|\ge k$. We claim there is a blue $2m$-cycle between $A'$ and $B$. If not, every $m$-subset of $W$ exhibits the first tool's exception. Since any three rows extend to such a subset, there are exactly two blue neighbourhoods throughout $W$. Write these as $P\cup\{z\}$ and $Q\cup\{z\}$ where $P,Q$ are disjoint of size $d-1\ge m$. Thus each row of $W$ sees one of $P,Q$ entirely in red, and both types occur.

If some row of $B$ has a red neighbour in each of $P,Q$, it lies outside $W$. Use it to join a block of rows from each type in $W$, taking $m-2$ rows of $W$ in total, at least one per type. Close this sequence of $m-1$ rows through $v$ using distinct red columns between successive rows. For each block the columns come from its own red side, with the column incident to the joining row chosen first. Each side needs at most $m$ columns. This is a sufficient cycle. Otherwise each row outside $W$ with red degree at least $d$ into $A'$ contains all of $P$ or all of $Q$ in red. Among $|B|\ge 2m-1$ rows, at least $m-1$ therefore share a whole red side. Together with $v$ these again give a sufficient cycle. This proves the claim.

Write $X\subseteq A$ and $U\subseteq B$ for the two sets of $m$ vertices of the blue cycle. Put
$$
\alpha=A\setminus X,\quad \beta=B\setminus U,\quad
D=\alpha\cup\beta,\qquad r=k-1.
$$
Then $|\alpha|=r+1$, $|\beta|=r-1$, $|D|=2r$. For $w\in X\cup U$ let $S_w$ be its red neighbourhood in $D$. Since at most $k-1$ of the $2k-1$ vertices outside the blue cycle are blue neighbours of $w$,
$$
|S_w|\ge r,\qquad |S_w|=r\ \Longrightarrow\ wv\text{ is red}.
$$

## The possible separation

Take any $m-1$ rows of $U$, plus the row $v$, with red edges to $D$. A cycle through the rows would suffice. In this section assume $r\ge 5$. For $r=4$ the finite supplement proves the same two possibilities listed at the end of the section. The row $v$ has neighbourhood $V\supseteq\alpha$, meeting every other row. Remove columns of degree at most one. For clarity we analyse connectivity on the remaining graph while counting neighbourhood sizes in the original graph.

We say the rows are **separated** if deleting one vertex (row or column) leaves two other rows disconnected. The following consequence of the KLZ proof deals with columns of degree one.

**Claim.** If the rows are not separated, then $r=m$, and the $m$ neighbourhoods consist of a common set of $r-1$ columns and disjoint private sets outside it, of size two for $v$ and one for each other row.

Indeed, the graph after removal of columns of degree at most one is connected since $V$ meets every row. If there is no separation, it is 2-connected. Deleting any one vertex leaves all remaining rows connected, and each remaining column still touches one of them. In particular every row lies on a cycle. We apply the longest-cycle argument of KLZ in the **original graph** so that all row degrees remain at least $r$. Choose a longest cycle $C$ of length $2\ell$, and a row $x$ outside it, maximizing $t=|N(x)\cap C|$ over all such pairs. Here $2\le\ell<m$.

* For $t\le1$, Case 1 of the proof of KLZ Theorem 1.6 (pp. 9–11) gives at least $3r-4$ columns. To be precise about using that argument, its use of 2-connectivity in Case 1 is to obtain two paths from $x$ to distinct points of $C$, disjoint except at $x$ and internally avoiding $C$. Those paths exist in the pruned graph. Every possible such pair avoids all removed columns, so the same maximizing choice of endpoints is available. The rest of Cases 1.1 and 1.2 use longest-cycle exchanges, maximality of $t$ and neighbourhood counts, which apply in the original graph. Their bounds count all columns, including private ones.
* For $2\le t<\ell$, KLZ Lemma 2.6 directly gives the same bound without a connectivity assumption.

Both are impossible as $r\ge5$ and there are only $2r$ columns. Thus $t=\ell$. By KLZ Claims 2.2 and 2.3 the $\ell$ rows of $C$ and $x$ have pairwise disjoint neighbourhoods outside $C$. Hence
$$
2r\ge \ell+(\ell+1)(r-\ell)=r+\ell(r-\ell).
$$
For $2\le\ell\le r-2$ the right side is at least $3r-4$. Consequently $\ell=r-1$, $m=r$, and all rows are accounted for. The degree of $v$ adds at least one to the displayed lower bound, now making it exactly $2r$. Equality forces the claimed structure.

In fact the exceptional structure cannot occur for any choice of $m-1$ rows from $U$. If it does, replace one selected row by the omitted row. Each retained row other than $v$ meets $V$ in the common $r-1$ columns. If the new system were separated, deleting $v$ could only separate two groups with disjoint neighbourhood unions of size at least $r$ each. Both unions would have size $r$, impossible since two retained ordinary rows already have distinct overlapping sets of size $r$. Deleting another row cannot disconnect the others. Deleting a column could separate only the newly added row, which would then have at most one neighbour in the union of the retained neighbourhoods including $V$. That union misses just one column, again impossible. Thus the claim applies to every such replacement. The common set is determined by intersecting $V$ with any retained ordinary row. The omitted row must now have its private column in the position freed by the replaced row. Replacing two different rows in turn makes this impossible.

Every choice is therefore separated. A row deletion can separate only at $v$, and then the other rows have just two complementary neighbourhoods of size $r$. If each meets $V$ in at least two columns, this row cut need not be a column cut. We handle this possibility separately below.

A column deletion at $t$ can separate only if some row meets $V$ just in $t$. Cardinalities force $V=\alpha$ and that row has neighbourhood $\beta\cup\{t\}$. Every row in the separated component has this same neighbourhood. Every other ordinary row must avoid $\beta$, so its neighbourhood is contained in $\alpha$.

It follows that there are just two possibilities for **all** of $U$.

1. If no row meets $V$ in a singleton, every choice has a row cut. All rows have one of two complementary neighbourhoods of size $r$, since every pair appears in some choice and its two neighbourhoods must be equal or complementary.
2. If a row meets $V$ in the singleton $\{t\}$, put $P=\beta\cup\{t\}$ and $Q=\alpha\setminus\{t\}$. Every choice containing that row either has a row cut, forcing the other rows to have neighbourhood $P$ or $Q$, or has a column cut necessarily at $t$ by the description above. Thus each row has neighbourhood $P$ or a subset of $\alpha$. At least two rows have neighbourhood $P$, since otherwise a choice consisting entirely of subsets of $\alpha$ cannot be separated.

## Closing the red cycle

First consider the situation where all rows in $U$ have one of two complementary neighbourhoods of size $r$. This includes possibility 1. Every row of $U$ is red to $v$, as is every row of $X$. Hence $v$ has at least $k+2m$ red neighbours and any red $2m$-cycle through $v$ suffices.

If $m$ rows in $X\cup U$ share a whole side of this partition of $D$ in red, alternate them with $v$ and $m-1$ columns of that side. Otherwise some row in $X$ meets both sides in red, since every row has at least $r$ red neighbours in $D$. Both types occur in $U$. Take $m-1$ rows from $U$ including both types, ordered in two blocks. Join the blocks through that row of $X$ using one column of each side, and use further distinct columns of the appropriate sides between successive rows within blocks. Close through $v$ at the two ends. There are enough columns since each side has size $r\ge m$.

It remains to consider possibility 2. Call the rows of $U$ with neighbourhood $P$ the first block and the remaining rows the second block. We may assume the second block is nonempty and some row there sees $t$ in red, since otherwise all neighbourhoods are $P$ or $Q$, covered above.

If some row of the second block is red to $v$, order that block from a row seeing $t$ to a row seeing $v$ in red. Distinct ends can be chosen when the block has more than one row, since each row sees at least one of $t,v$ in red (missing $t$ forces neighbourhood $Q$). Form a red cycle on the $m$ rows of $U$ alternating with columns. Use $t$ and $v$ at the two transitions between blocks, distinct columns of $\beta$ within the first block, and distinct columns of $Q$ within the second. For the latter, each pair has at least $r-2$ common choices in $Q$ and at most $m-3$ are needed. This cycle through $v$ uses at most $m-1$ vertices of $A$.

Finally suppose every row of the second block is blue to $v$. Each then has neighbourhood $\alpha$. If every row of $X$ has neighbourhood $P$, take any $m$ rows from $X$ and the first block together, including at least two from the first block. Alternate them with $v$ and $m-1$ columns of $P$. This uses at most $m-2$ vertices of $X$ and at most one of $\alpha$.

Otherwise some $x\in X$ sees a column of $Q$ in red. Use $x$ and $m-1$ rows of $U$ retaining both blocks, possible since the first block has at least two rows. Starting from $v$, traverse the first block with distinct intervening columns in $\beta$, cross via $t$ into the second block, then continue through that block to $x$ with distinct intervening columns of $Q$. Reserve the red column incident to $x$ first. Close by $xv$. With $v$ as a column this cycle uses $m$ rows, only one of them in $A$, and at most $m-1$ further vertices of $A$. In every case the remaining red neighbours of $v$ yield the leaves, a contradiction. This proves the theorem.

## Finite supplement for the octagon with five leaves

Only the separation argument used $r\ge5$. For $m=r=4$ we need exactly the following implication. On eight columns, fix $\alpha$ of size five and $V\supseteq\alpha$. Given four ordinary rows of size at least four, suppose no three of them together with $V$ admit an alternating cycle through all four selected rows. Then the four ordinary rows satisfy possibility 1 (complementary 4-sets) or possibility 2 (including $V=\alpha$). Only the neighbourhood conclusions of these possibilities are used to close the cycle.

[check_four.py](check_four.py) checks this implication exhaustively. By relabelling within $\beta$ we need just one $V$ per size. The first five bits encode $\alpha$. Ordinary neighbourhoods may coincide, so we consider sorted multisets. For three ordinary rows, the function cycle tries all three circular orders together with $V$ up to reversal. In each order Hall's condition on the four consecutive intersections is necessary and sufficient for four distinct intervening columns. The program stores the failing triples, then enumerates sorted quadruples whose four triples all fail. Each is tested against the two conclusions, with no restriction on the colours of edges to $v$ beyond the set $V$ itself. This overcounts the configurations that need checking.

Run from the repository root with Python 3.10 or later.

~~~sh
python3 research/graphs/check_four.py
~~~

| Size of $V$ | Failing triples | Quadruples tested | Exceptions |
|---:|---:|---:|---:|
|5|210|170|0|
|6|70|35|0|
|7|70|35|0|
|8|70|35|0|

## Scope of the literature check

The target was checked against Low–Kapbasov's original conjecture and Shah's December 2026 preprint, including its discussion of Yu and Li's broom numbers. The balanced path estimate is the classical Erdős–Gallai theorem that a graph on $h$ vertices with no path on $s$ vertices has at most $(s-2)h/2$ edges. Searches of the 2026 arXiv combinatorics lists and arXiv search results for Ramsey numbers and pendant edges, and checks for the source identifiers, authors and subject in the Kiwi catalog and the available solved-conjectures comparison tree, located no earlier matching general formula for these parameters. This is a bounded search. Independent work and results under different terminology remain possible.
