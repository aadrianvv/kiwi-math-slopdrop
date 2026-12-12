# All equality cases for the exact cross-intersection product

This supplement classifies the maximizers in the [product theorem](PROOF.md). It extends the [Alon–Lubetzky description, Theorem 1.1](https://arxiv.org/abs/math/0608173) from sufficiently large $t$ to every $t\ge1$. The case $t=1$ also follows from the earlier Wave 34.5 classification. The proof here recovers it by the same induction as the other cases.

For $1\le t\le n$, up to permuting coordinates and exchanging the two families, the complete list is as follows.

* If $n\le 2t-1$, one family consists only of $[n]$, and the other is the complete level of $t$-sets.
* If $n\ge 2t-1$, choose $\kappa\in\{2t-1,2t\}$ disjoint nonempty blocks $D_1,\ldots,D_\kappa$, each of size one or two. One family consists of the unions of any $t$ blocks (the **level**), and the other consists of all sets selecting one element in each block (the **transversals**). Partition the unused coordinates arbitrarily between the two families. Each family can add any subset of its assigned coordinates to any of its members, and never uses a coordinate assigned to the other family.

The two descriptions agree at $n=2t-1$. The block construction has intersection size $t$ and product $\binom{\kappa}{t} 2^{n-\kappa}=2^n c_t$. For $t=0$ the two families must be the full power sets on complementary supports, by disjointness.

## Strictness in the irreducible case

Call a pair irreducible when each coordinate occurs with strict majority in both families. The proof of the upper bound gives the following stronger statement for $t\ge1$.

> If an irreducible pair has product $2^n c_t$, then $n=2t-1$, and the first construction holds.

Indeed strict majority and the singleton argument give this whenever a family has size one. Its sole member contains every coordinate, so all opposite members have size $t$ and equality forces the complete level. The possibility $n=2t$ is ruled out by strict majority on that level. For $t=1$ every member of an irreducible pair already has size at most one.

In the three-member estimates of the main proof, the comparison for $w=1$ is strict at $t=3$ and thereafter. For $w=2$ both initial comparisons are strict, and the bound for $w\ge3$ is strict. If $w=1$ and $t=2$, then $o<2$ and $j=1$ is forced. Thus every opposite member selects exactly one point in each nonempty group and none from the common part. Strict majority forces $o=0$ and all three groups to have size one. This gives the first construction with the families exchanged.

For two nonsmall families replace the failure assumption by $\alpha\beta\ge g$. For $t\le8$ the comparison $25/64<2c_t$ is strict. For $t\ge9$ allow $g\le25/64$, and replace strict signs on the entropy deficits and the total forcing probability by weak signs. All bounds (1) through (6) remain unchanged. The final estimate for $t\ge256$ is strict. For the finite range use [check.py](check.py), which keeps parameters attaining the density caps at equality in all four comparisons. Again no feasible parameters remain. This proves the statement.

## Reversing deletion

Fix $t\ge1$ and prove the classification for $n\ge2t-1$ by induction on $n$. Call a coordinate active if both families use it somewhere. If one family never uses it, maximality makes its value completely free in the other family. Removing it halves the product, giving equality at the preceding dimension. This is impossible at $n=2t-1$ because the smaller optimum is strictly below $2^{n-1} c_t$ (or there are no feasible pairs). Otherwise induction applies and adjoining the free coordinate gives the listed form.

Suppose all coordinates are active. By the irreducible case we may assume some coordinate $i$ occurs in at most half the members of $\mathcal A$. Write $\mathcal A_0,\mathcal A_1$ for the projections obtained from members omitting and containing $i$, respectively. Projection of $\mathcal B$ is injective since $\mathcal A_1$ is nonempty. Let $\mathcal B'$ denote this projection. The pair $(\mathcal A_0,\mathcal B')$ has product at least $2^{n-1}c_t$. Thus $n>2t-1$, it is an equality pair, and $|\mathcal A_0|=|\mathcal A_1|$. Use induction to represent it by blocks as above. All its extra free coordinates, say $X$, must be free on the $\mathcal B'$ side, because $\mathcal B'$ still uses every coordinate somewhere.

Let $w(b)$ denote the lost bit of $b\in\mathcal B'$, so $w$ is a binary function that takes the value one somewhere. For every $a\in\mathcal A_1$,
$$
 |a\cap b|=t-w(b) \qquad(b\in\mathcal B').
$$
The crucial fact is that all choices of $a$ give **the same function** of $b$.

### When the projected opposite family consists of transversals

Here $|\mathcal A_0|=\binom{\kappa}{t}$. A set $a\in\mathcal A_1$ contributes one for each whole block it contains. Each partially chosen two-element block and each selected point of $X$ adds a separate freely varying binary contribution, so there is at most one of these. In all cases exactly $t-1$ whole blocks occur, since the minimum of $t-w$ is $t-1$.

If the varying bit comes from a two-element block, its identity and the selected element are fixed by $w$. Thus there are at most $\binom{\kappa-1}{t-1}$ choices of $a$. This is insufficient unless $\kappa=t=1$. In that case $X$ is empty by activity. Writing the block as $\{u,v\}$ with $u$ selected, the original pair is
$$
 \mathcal A=\{\{u,v\},\{u,i\}\},\qquad
 \mathcal B=\{\{u\},\{v,i\}\}.
$$
Exchange sides and use blocks $\{u\},\{v,i\}$.

Otherwise the extra contribution is absent, or it comes from a fixed point of $X$, again determined by $w$. No other point of $X$ can occur by activity. The bound $|\mathcal A_1|\le\binom{\kappa}{t-1}$ forces $\kappa=2t-1$, and all choices are used. Adjoin the block $\{i\}\cup X$, of size one or two. The rule for $w$ means $\mathcal B$ selects one point there, and $\mathcal A$ is now the level of $t$ blocks on $2t$ blocks.

### When the projected opposite family is the level

Let $\tau$ count the two-element blocks, so $|\mathcal A_0|=2^\tau$. For $a\in\mathcal A_1$ put $d_j=|a\cap D_j|$. Every sum of $t$ of the $d_j$ is in $\{t-1,t\}$, by taking the free bits of $b$ zero. The same sums hold for all $a$. If $\kappa>t$, comparing sums differing by one index shows that the vector $d$ is fixed, and that its entries differ by at most one. For $\kappa=t=1$ the vector is fixed directly. Since the minimum of these sums is $t-1$, the entries are zeros and ones with at least one zero.

For $t\ge2$ there is exactly one zero, as two could be selected together. All other entries are one. Some sum is therefore $t$, and no point of $X$ can occur in $a$, whence $X$ is empty by activity. The same reasoning applies for $t=1$ if at least one entry is one, since then $\kappa=2$. In either case the missed block must be a singleton, because missing a doubleton gives at most $2^{\tau-1}$ choices. Every choice in the other blocks is used. Adjoin $i$ to this singleton to get a two-element block. The transversals choose one of its two elements and the level chooses both or neither, as required.

The remaining case is $t=1$ and all entries zero. The intersection function on the free bits determines the entire set $a\subseteq X$. It has size at most one. Hence $|\mathcal A_1|=1$, all old blocks are singletons and $X=a$ by activity. Let $D$ be the union of the old blocks, of size one or two. The two sets of $\mathcal A$ are $D$ and $\{i\}\cup X$, and $\mathcal B$ consists of their transversals. This too is on the list.

## The smaller ground sets

For $t\le n<2t-1$ induct on $t$. If $n=t$ both families consist only of $[n]$. Otherwise equality in the averaging argument for the product bound forces equality for every restricted pair obtained by retaining members containing $i$ on both sides and deleting $i$. As $n-1\le 2(t-1)-1$, each restricted pair is a singleton full set against the complete $(t-1)$st level. The orientations agree for all $i$. Indeed, if the side containing all $t$-sets through $i$ were the singleton side at $j$, a $t$-set through both $i$ and $j$ would have to be $[n]$, impossible for $2\le t<n$. Consequently one family consists only of $[n]$ and the other contains exactly all $t$-sets. This proves the classification.

## Independent finite check

The separate [small-set comparison](equal_small.py) checks all ordered pairs attaining the maximum for $0\le t\le n\le7$. It generates the predicted pairs by partitions into blocks and free coordinates. Independently, it searches the compatibility graph on sets of size at least $t$. Maximal products are closed bicliques. Start with all eligible right vertices and their common left neighbors. Extend by the least new left vertex of a desired closure, intersect the current right side with its neighbors, and take all common left neighbors. Reject a branch that introduces a skipped smaller left vertex. Such a vertex would be forced into the desired closure as well. This generates every possible maximizer, with a product upper bound on the remaining branch used for pruning. The comparison is a sanity check only.
