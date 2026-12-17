# The order-four Erdős–Lovász maximum is 42

**Theorem (computer-assisted).** An intersecting family of distinct four-element sets with covering number four has at most 42 members. This bound is attained.

This answers [Frankl–Ota–Tokushige, JCTA 74 (1996), Problem 1](https://www.renyi.hu/~pfrankl/j79.pdf#page=7), asking if $r(4)=42$. In the notation of [Frankl–Wang–Yang–Zhang, §1](https://arxiv.org/pdf/2610.37315#page=2), who report $42\le m(4)\le64$, this is $m(4)=42$. It is a fixed-order problem, distinct from the asymptotic conjecture. The proof makes a finite reduction to pairs of cross-intersecting triple systems. The accompanying [Python checker](frankl-four-checker.py) uses only integer arithmetic, with no external solver. This upper-bound proof does not need equality classification. Nonuniqueness among size-42 examples was already known by Majumder and Mukherjee, as reported in [Frankl–Tokushige, §7.3](https://www.renyi.hu/~pfrankl/F_T_Invitation.pdf#page=23).

**Lower bound (known).** Here is the four-uniform instance of the construction of Frankl–Ota–Tokushige. Take three disjoint triples $A_i$, $i\in\mathbb Z/3$, each with a marked pair $P_i$. Take the six edges $A_i+\{x\}$ for $x\in P_{i+1}$. These meet pairwise. To hit them, a set missing some $A_i$ must contain $P_{i+1}$; thus no pair suffices. The triple covers are exactly the 27 choices of one per group and the nine choices of $P_{i+1}$ and one from $A_{i+2}$. Add all 36 edges given by these triples with a single common new vertex. The family is intersecting; a three-cover could not use that vertex, and every triple cover of the initial six misses a one-per-group choice. This gives covering number four.

## 1. Minimal support and degree estimates

Suppose there is a counterexample $\mathcal F$ of size $m\ge43$ on a smallest possible support of size $N$. It suffices to consider finite families: take 43 members and adjoin witnesses ruling out covers of size at most three by a tree of depth three. At each node indexed by a partial cover $B$ of size at most three, take an edge disjoint from $B$, and if $|B|<3$ branch by adding one of its four points to $B$. Any cover of those witnesses of size at most three would follow a branch to a contradiction.

We have $N\ge9$ by complementary pairs on eight points. Saturate on this support, so every four-set hitting all edges belongs to $\mathcal F$. This preserves the hypotheses. Every pair of support points is in an edge: otherwise identify two points $u,v$ which never occur together. No edges merge, since if $u+T,v+T$ are edges for a triple $T$, an edge missing $T$ would contain both points. Any new three-cover would use the identified point, hence lift to a four-cover containing $u,v$. This contradicts saturation.

Write $d_B$ for the number of edges containing $B$, $\Delta$ for the largest point degree and $P$ for the largest pair degree. An edge avoiding a triple must contain all its completions, so every triple has degree at most four. By covering the edges through a point with any edge missing it, and by summing incident pair degrees,
$$
 \frac{m-1}{4}+\frac{6m}{\binom N2}
 \ \le\ \Delta \ \le\
 \min(4P,\lfloor(N-1)P/3\rfloor).
 \tag{1}
$$
Indeed, the sum of the squares of the point degrees counts total intersection size over ordered edge pairs and is at most $4m\Delta$. For distinct edges the intersection size $t$ satisfies $t\ge1+\frac23\binom t2$. The sum in question is thus at least
$$ m^2+3m+\frac23\left(\sum_{|B|=2}d_B^2-6m\right)
 \ \ge\ m^2-m+24m^2/\binom N2.$$

As $\binom N2\le6m$ by complete pair shadow, (1) gives $\Delta\ge12$. In fact $P\ge4$. Otherwise $P=3,\Delta=12$; fix a point $a$ of degree 12. Every edge avoiding $a$ has all four of its points $x$ satisfying $d_{ax}=3$ by equality in the covering bound. Every other point occurs in such an edge, since otherwise all edges through that point contain $a$ and number at most three, so can pair that point with at most seven others. Thus $3(N-1)=3\Delta$, giving $N=13$, impossible as $6m\le3\binom{13}2$.

## 2. Split on two points

For a pair $a,b$ write $X$ for the remaining points. Decompose the edges uniquely as
$$
 \{a,b\}+H,\quad K,\quad a+G,\quad b+J,
$$
where $H$ is a graph on $X$, $K$ consists of four-sets in $X$, and $G,J$ are families of triples in $X$. The following properties are necessary:

* $K$ is intersecting and has no common point, as $a,b$ and that point would be a three-cover. The graph $H$ consists exactly of the pairs covering $K$, by saturation. In particular every member of $K$ is a four-cover of $H$, and every nonedge pair of $H$ must be missed by some member of $K$.
* Every triple in $G$ or $J$ covers $K$, and every member of $G$ meets every member of $J$. For each $e\in H$, both $G$ and $J$ have a member missing $e$, by taking witnesses against $\{b\}\cup e$ and $\{a\}\cup e$.
* If a triple $t$ covers both $H$ and $K$, some triple in $G\cup J$ misses $t$; also $t$ cannot belong to both $G$ and $J$, by cross-intersection.

Let $k=\tau(H)$, so $1\le k\le4$, and $p=|H|$. The maximum degree in $H$ is at most four. If some pair link has $k\ge3$, choose such a pair with $p$ largest among those, so $P\le\max(8,p)$ since all links of cover number at most two have at most eight edges. Otherwise choose a pair with $p=P\ge4$.

The case $k=1$ now forces $p=P=4$, a four-edge star. There is a triple $T$ completed by four points forming an edge $L$, and all three pairs of $T$ already have full degree four. Each other edge except $L$ must use exactly one point of $T$ and at least one of $L$: the only edge missing $T$ is $L$. Each of the 12 pairs between $T$ and $L$ has at most three remaining uses. This yields $m\le5+36=41$, impossible.

For $k\in\{2,3,4\}$ let $C$ be the set of nonisolated points of $H$, $c=|C|$. We have
$$ c\le k(6-k). \tag{2} $$
Indeed fix a minimum cover $A$ of $H$. For every independent $I\subseteq A$ the neighborhood $D(I)$ outside $A$ has size at least $|I|$ by minimality (replace $I$ by $D(I)$). For every $x\in A$ choose a four-cover from $K$ missing $x$. The set $I$ of points of $A$ omitted by this cover is independent, contains $x$, and satisfies $|D(I)|\le 4-k+|I|$. Take the union of these at most $k$ sets $I$ in turn. At each step the overlap with the preceding union is independent, so the overlap of their outside neighborhoods is at least the size of that overlap of points. Hence $|C\setminus A|\le k+k(4-k)$, proving (2).

## 3. Bounding the exterior

Let $z=|X\setminus C|$, so $N=2+c+z$. If a point outside $C$ occurs in no member of $K$, then any triple of $G\cup J$ using it needs an edge of $H$ on its other two points. Complete pair shadow therefore implies $z\le1$ in this situation. This settles $k=4$, since its four-covers lie entirely in $C$.

We use a general observation. Suppose $C\subseteq C'\subseteq X$ and every member of $K$ uses at most one point of $Z'=X\setminus C'$. If $|Z'|\ge4$ then $|Z'|=4$ and $H$ is three disjoint edges on its support. Indeed every exterior point occurs in $K$ by the preceding paragraph. No triple of $G\cup J$ lies entirely in $Z'$, as a member of $K$ bearing a fourth point would miss it. Each pair $u,v$ in $Z'$ occurs in some such triple with a marker $x_{uv}\in C'$ by complete pair shadow. Every member of $K$ missing the marker must contain $u$ or $v$, and both alternatives occur since neither $\{x_{uv},u\}$ nor $\{x_{uv},v\}$ is in $H$. Thus the set of exterior points occurring on members missing the marker recovers the pair: all markers are distinct.

A member of $K$ on $u$ contains the markers of every pair not involving $u$. This gives $\binom{|Z'|-1}2\le3$, with equality. No member can have no exterior point, as it would require all six markers. Thus $K$ consists exactly of the four sets given by a point $u$ and the three markers not involving it. The two-covers are exactly pairs of markers indexed by complementary pairs, as asserted.

For $k=3$ each member of $K$ has at most one point outside $C$, so $z\le3$ unless $p=3$, when $z\le4$.

For $k=2$ **every pair link has cover number at most two** by the selection rule. For each $e\in H$ consider the graph of residual pairs of members of $K$ containing $e$. If nonempty it is a star: the full link at $e$ contains $\{a,b\}$ so a two-cover must spend one point on that edge. Moreover the star has at most three edges: four with center $x$ would force an edge missing $e\cup\{x\}$ to be exactly the four leaves, disjoint from $\{a,b\}\cup e$.

Enlarge $C$ as follows for each two-cover $U\subseteq C$ of $H$.
If $U\in H$, add the center of the preceding star if needed. If $U\notin H$, take a member of $K$ missing $U$, and add its exterior points. It contains all of $C\setminus U$ since those points have neighbors in $U$, so this costs at most $6-c$ points. Every member of $K$ with two exterior points has its other two points forming a two-cover $U$ (and cannot have more exterior points by $k=2$). At least one of these exterior points is added, by the star in the first case or intersection with the chosen member in the second. The general observation therefore gives
$$ z\le3+\sum_{U\text{ two-cover of } H}
 \begin{cases}1&U\in H,\\6-c&U\notin H.\end{cases} \tag{3}$$

## 4. Finite verification

The companion checker is the full finite step. Here are the invariants and all rejection rules. Encode a point set by its bit mask and a subfamily by an index mask into its fixed list.

**Link list.** For each $k$ choose the graph on the first $k$ vertices of a fixed minimum cover $A$, then append the remaining vertices in nondecreasing order of their nonempty neighborhood masks on $A$, subject to degree four and (2). There are no edges outside $A$. For every subset $s\subseteq A$ covering the internal graph, append the forced neighbors of $A\setminus s$ outside $A$. This is the least cover with intersection $s$ on $A$, so these sets suffice to test that $\tau(H)=k$ and that every vertex and every nonedge pair of the core is missed by some cover of size at most four. The latter is necessary by $K$, which on restriction to the core still covers $H$. Drop graph duplicates only after an isomorphism by a bijection matching all adjacencies. Take all $z$ from §3 subject to $N\ge9$; when $k=2$ use also (1) with $P=p$ and $m\ge43$.

**Selecting $K$.** The candidate list consists of every four-cover of $H$ in $X$. At each node $S$ denotes the selected subfamily, $A$ (now an index mask) those still available, and $t$ a common pool of triples for both $G$ and $J$, initially all triples on $X$. Adding a member to $S$ deletes disjoint candidates from $A$ and deletes disjoint triples from $t$. Branch first on unsatisfied requirements that a nonedge pair be missed by $K$, taking the first selected option in list order and excluding earlier options of that requirement. This partitions all solutions. When no such requirement remains, test $S$ itself as a final $K$, then likewise branch on the first further selected candidate if any.

For size checks put $P_* = p$ for $k=2$ and $\max(8,p)$ otherwise. Each side can use a point $v$ at most $P_*-\deg_H(v)$ times, by the pair $av$ or $bv$. Bounding these budgets also by occurrences in the pool and dividing their sum by three, rounding down, gives a side-size bound. Use $p+|S\cup A|$ plus twice the side bound (or twice the pool size) to reject if below 43. Reject also when selected members violate triple degree four, pair degree $P_*$ counting also edges $\{a,b\}\cup e$, or the star condition of §3 when $k=2$. An excluded four-cover meeting all remaining possible $K$ members and every pool triple is impossible by saturation.

The following positive requirements apply to the two sides:

1. On **each** side, some triple misses each given $e\in H$, and some triple uses each given exterior point (to cover the pair with the anchor $a$ or $b$).
2. In their **union**, each pair that is neither in $H$ nor contained in a member of $K$ must occur. During selection use only pairs not covered even by $S\cup A$. For final $K$, also require a triple disjoint from each excluded four-cover meeting all of $K$, by saturation.
3. In their **union**, when $K$ is final, each pool triple covering $H$ must be missed by some triple, as in §2. This requirement is not applied before finalizing $K$, since a further member could miss the triple.

An empty option set rejects. For a requirement in 1, any pool triple disjoint from *every* available option is impossible on either side because of the other side's requirement. Iterate these deletions; they persist under extensions of $S$. To bound total side size, match disjoint triples between the two copies of the pool. Each matched pair costs one from the combined size, so **any** matching gives a valid upper bound. The checker uses augmenting paths, stopping as soon as the bound suffices.

**Sides.** For each remaining $K$, branch on the requirements 1–3 with $L,R$ the still allowed triples, including the already selected $G,J$, respectively. Take a requirement with fewest remaining options, counting side and triple together. Again branch on its first chosen option, excluding earlier ones. Selecting a triple rules out all disjoint triples on the opposite side, and, for triples covering $H$, also the identical triple there by §2. Remove the newly satisfied requirements. Reject by the point budgets on selected triples, an empty requirement, or the size bound
$$ p+|K|+|L|+|R|-\#\text{matched pairs}<43.$$
A greedy matching suffices for many nodes. If all requirements have been met, the checker tries augmenting paths and **raises an error** if the bound does not exclude size 43. Thus passing requires an upper bound at every leaf, not success of a heuristic search for examples.

**Transcript.** Run `python3 frankl-four-checker.py` with Python 3.10 or later; there are no inputs or cutoffs. The corrected output below was independently reproduced. The columns count the link cover number, link-and-size cases, $K$ search nodes, calls starting a two-side check, and total two-side nodes, respectively:

```text
4 183 3547 1731 332949
3 412 2003393 155225 3019492
2 48 850988 1349 121139
```

All cases return without an unexcluded leaf. Consequently the hypothesized family of size at least 43 cannot exist.
