# Prescribing subtree counts in subcubic caterpillars of logarithmic order

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Let $t(G)$ count the nonempty tree subgraphs of $G$, including single vertices. For a tree these are exactly its connected nonempty vertex subsets. A graph is subcubic if its maximum degree is at most three. A caterpillar is a nonempty path with any number of extra leaves attached to its vertices.

**Theorem.** Every integer $k>236$ equals $t(T)$ for some subcubic caterpillar $T$, and every $k>127$ is attained by a subcubic tree. Both thresholds are sharp. In each class, every attainable positive $k$ has a realization on at most
$$
186+6\log_2 k
$$
vertices. For every attainable caterpillar count a spine description can be found in time polynomial in the bit length of $k$.

Consequently Chan and Pak's Conjecture 6.5 [1] holds with the optimal order $O(1+\log k)$ for simple planar graphs: for $1\le k\le127$ one can simply use $k$ isolated vertices, and otherwise a subcubic tree. Conversely, even in a simple planar graph the numbers of edge and vertex subsets together give only $2^{O(n)}$ subgraphs on $n$ vertices.

The planar-graph conjecture by itself has a short weaker solution: a star with $j$ leaves contributes $2^j+j$, and the next star count is at most twice this for $j\ge1$, so greedy subtraction and disjoint union give $O((1+\log k)^2)$ vertices. The point here is the logarithmic bound with a single bounded-degree tree for all large values. Czabarka, Székely and Wagner [2] previously determined the 34 exceptions for unrestricted trees and obtained eventual coverage by caterpillars. We use their distinction between subtrees containing and avoiding a chosen root.

## 1. Three spine extensions

Build a caterpillar along its spine, keeping the final spine vertex as root. Let $R$ be the number of subtrees containing the root and $S$ the number avoiding it. Start with the empty object at $(0,0)$. Append one new spine vertex, either alone ($P$) or with one extra leaf ($B$). The new vertex is the new root. These operations are
$$
P:(R,S)\mapsto(R+1,S+R),\qquad
B:(R,S)\mapsto(2R+2,S+R+1).
$$
A subtree at the new root uses either nothing of the previous tree or a subtree at its previous root, with the new leaf independently optional in $B$. Subtrees avoiding the root are precisely the old subtrees and, in case $B$, the lone new leaf.

Every word gives a subcubic caterpillar. Conversely every subcubic caterpillar has this form: use a longest spine extended at either end through an available leaf. Its internal vertices can have at most one remaining leaf each, and a single vertex is also allowed.

Read blocks from left to right. The following three choices have the same new root count and different increments to $S$:
$$
\begin{array}{c|c|c}
\text{block}&R'&S'-S\\ \hline
PPB&2R+6&3R+4\\
PBPP&2R+6&6R+11\\
BPPPP&2R+6&9R+15
\end{array}
$$

Suppose at fixed $R\ge186$ all $S$ in an integer interval $[l,h]$ occur, with width $w=h-l\ge4R+9$. The three translated intervals overlap or touch, since consecutive starts differ by at most $3R+7\le w+1$. Thus at $R'=2R+6$ we obtain the whole interval
$$
[l',h']=[l+3R+4,h+9R+15].
$$
Its width $w+6R+11$ is at least $4R'+9$. The total-count intervals also have no gap because
$$
R'+l'-(R+l)=4R+10\le w+1.
$$

## 2. Finite base and size

Let $D_r$ be the set of attainable $S$ at $R=r$ in the spine construction. From the last letter,
$$
D_0=\{0\},\quad
D_r=(D_{r-1}+r-1)\;\cup\;
\begin{cases}
D_{r/2-1}+r/2 & r\text{ even},\\
\varnothing & r\text{ odd}.
\end{cases}
$$
The finite base is
$$
[3473,4226]\cap\mathbb Z\ \subseteq D_{186}.
$$
Its width is exactly $4\cdot186+9$. For a compact reproducible check, encode $D_r$ by the integer with bits in those positions set. The following is complete Python code for this inclusion:
```python
d = [1]
for r in range(1, 187):
    a = d[r-1] << (r-1)
    if r % 2 == 0:
        a |= d[r//2-1] << (r//2)
    d.append(a)
assert all(d[186] >> i & 1 for i in range(3473, 4227))
```

Starting with this interval, Section 1 gives every $k\ge3659$. To construct the word, iterate the endpoints until the first interval with upper total at least $k$. Backtrack through any translated interval containing the desired $S$, and use $D_r$ for the final bounded step. There are $O(\log k)$ block steps with $O(\log k)$-bit numbers. Each block adds at most six vertices and more than doubles $R$, so the number of blocks is at most $\log_2 k$. The initial word at $R=186$ has at most 186 vertices because each operation increases $R$ by at least the number of added vertices. Any smaller attainable $k<3659$ automatically takes fewer than 86 vertices: an $n$-vertex tree already has $n(n+1)/2$ paths, including singletons.

## 3. Exact exceptions

For the caterpillar test below 3659, compute $D_r$ for $0\le r\le3658$ and form the union of $r+D_r$ for positive $r$. No larger root count can contribute. It is safe to discard $S>4226$ throughout since $S$ never decreases. There are 61 missing positive integers below 3659, the largest being 236.

For general subcubic trees it therefore suffices to check positive totals through 236. Rooting at a leaf gives a tree with at most two children at each vertex; conversely every such rooted tree is subcubic. Write $E_r$ for its set of $S$ values at $R=r$. Start with $E_1=\{0\}$. For $r\ge2$ include $E_{r-1}+r-1$ and, for each factorization $r=ij$ with $2\le i\le j$, include the sumset
$$
(E_{i-1}+i-1)+(E_{j-1}+j-1).
$$
These are exactly the one-child and two-child cases: root counts plus one multiply across the children, and the avoiding count is the sum of their total counts. Truncate totals above 236, as every parent contains its children's subtrees. There are 45 missing positive integers, the largest being 127.

The [checker](checks/verify.py) contains both complete exception lists and replays these recurrences. The inclusion in §2 and exact finite exception tests here are part of the proof. A second, forward pass organized by total instead of root count confirms the base and both lists. Construction and recounting through 20,000 and two large examples are supplementary. See the [replay instructions](checks/REPLAY.md). $\square$

## References

1. S. H. Chan and I. Pak, [*Computational complexity of counting coincidences*](https://doi.org/10.1016/j.tcs.2024.114776), Theoretical Computer Science **1015** (2024), 114776. [Conjecture 6.5, §6.8](https://arxiv.org/pdf/2308.10214#page=17).
2. E. Czabarka, L. A. Székely and S. Wagner, [*The inverse problem for certain tree parameters*](https://doi.org/10.1016/j.dam.2009.07.004), Discrete Applied Mathematics **157** (2009), 3314–3319. [Preprint](https://www.math.tugraz.at/~wagner/inverse.pdf).
