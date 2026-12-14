# Well-quasi-order and substitution closure of permutations

Research draft. Proposed proof, pending independent review. This argument uses the two-constants theorem in the companion binary-signature draft [B].

## 1. Statement

A permutation is a finite point set with two strict linear orders $X,Y$, for positions and values. Embeddings preserve both orders, i.e. they are occurrences as patterns. A permutation class is closed under isomorphism and subpatterns. A quasi-order is **wqo** if every infinite sequence contains a forward comparable pair. A permutation class is **lwqo** if for every wqo $Q$, its members with arbitrary $Q$-labels are wqo by embeddings weakly increasing the labels.

An inflation $\pi[\sigma_1,\dots,\sigma_m]$ replaces each entry of $\pi$ by a block inducing $\sigma_i$, keeping the comparisons of different blocks as in $\pi$. Write $\langle\mathcal C\rangle$ for the least class containing $\mathcal C$ and closed under inflating members by members.

**Theorem.** If $\langle\mathcal C\rangle$ is wqo, then $\mathcal C$ and $\langle\mathcal C\rangle$ are lwqo.

This is Conjecture 7.12 of Brignall and Vatter [BV]. It suffices to show that a substitution-closed wqo class $\mathcal S$ is lwqo. We first prove this for all its proper subclasses, using only two inflated markers. We then prove that its simple permutations must lie in a proper subclass. The latter step uses bounded expansion of rectangles followed by a finite Ramsey argument in substitution trees.

An interval of a permutation is an interval in both orders. A permutation is **simple** if there is no proper interval of size at least two. Every permutation can be built by inflations from its simple subpatterns: contract a nontrivial proper interval to one point and recurse on the resulting shorter permutation and the contracted block. By [BV, Theorem 7.4] the substitution closure of an lwqo class is lwqo. We may thus assume $\mathcal S$ contains a simple permutation $\gamma$ of length $g\ge4$, as otherwise the simple subpatterns are drawn from a finite class. In particular $12,21$ both belong to $\mathcal S$.

## 2. Inflated markers

**Lemma 1.** Every proper permutation subclass $\mathcal U\subsetneq\mathcal S$ is lwqo.

We may assume $\mathcal U$ nonempty. Choose $\beta\in\mathcal S\setminus\mathcal U$, and form
$$
 Z=\gamma[\beta,\dots,\beta].
$$
Every interval of $Z$ meeting two distinct $\gamma$-slots is the whole of $Z$. Indeed the set of slots touched is an interval in $\gamma$, hence contains all slots by simplicity. A partially covered slot would have to be extreme both in position and in value among the slots, since all other slots are also touched. But such an entry of $\gamma$ would leave the other $g-1$ entries as a proper interval.

Consider members of $\mathcal U$ with two distinct named points. Inflate both names by $Z$, leaving every other point single. The resulting unmarked permutations are in $\mathcal S$ and hence wqo. We claim any embedding between two such permutations maps the two marker blocks bijectively to the two target marker blocks, possibly interchanging them.

Indeed, in one source marker each of its $g$ copies of $\beta$ must hit some target marker, since the nonmarker points alone induce a member of $\mathcal U$. Thus one target marker meets images of two distinct slots of this source marker. The preimage of that target marker restricted to this source marker is an interval in $Z$, so it is all of $Z$. Equal sizes make the map onto. The other source marker must likewise map onto the other target marker.

In any infinite sequence thin to fix which name precedes the other in $X$. Choose a forward embedding of the inflated permutations; on contracting the markers it respects the two names by their $X$ order. This proves wqo with two names. The companion theorem [B, Section 1], applied to two linear orders, proves lwqo. $\square$

## 3. Uniform growth in simple permutations

For distinct points write $\tau(x,y)$ for the two comparison signs. For a finite palette and a table $F$ of sign pairs on ordered colour pairs, colour a permutation arbitrarily by $a$ and put
$$
 x\to y\quad\Longleftrightarrow\quad x\ne y\ \text{and}\ \tau(x,y)\ne F(a(x),a(y)).
$$

**Lemma 2.** For every fixed palette and table, the finite directed distances are uniformly bounded on $\mathcal S$.

If the palette has $q$ colours, any directed shortest path, viewed as an induced subpermutation, can be partitioned into at most $2q$ monotone subsequences. Group the vertices by colour and parity of path index. Comparisons within a group in path order are given by the diagonal table entry of the colour, since a forward arc skipping a vertex would shorten the path. Thus each group is monotone in both coordinates in path order.

The members of $\mathcal S$ partitionable into at most $2q$ monotone subsequences form a proper hereditary subclass. Indeed $\mathcal S$ contains the direct sum of $k$ decreasing blocks of length $k$, using $12,21$ and substitutions. Every monotone subsequence there has size at most $k$, so take $k>2q$. By Lemma 1 this subclass is lwqo. If arbitrarily long shortest paths existed, take them in strictly increasing lengths as induced permutations, preserving colours and marking the first and last points by additional exact labels. A forward label-preserving embedding would take the shorter path to a directed walk between the endpoints of the longer in its original flip, a contradiction. $\square$

For two points of a permutation start with their closed axis-parallel bounding box $R_0$. Given $R_i$, take all points whose $X$ coordinate belongs to the $X$ projection of $R_i$ **or** whose $Y$ coordinate belongs to the $Y$ projection of $R_i$. Let $R_{i+1}$ be their bounding box. The boxes are nested. At stabilization the points inside form an interval, since no point outside can lie in either coordinate projection.

**Lemma 3.** There is $K\ge1$ such that in every simple member of $\mathcal S$, starting at any two distinct points, $R_K$ contains the whole permutation.

At stabilization simplicity gives the whole permutation. Suppose the last strict expansion is from $R_{t-1}$ to $R_t$, with $t\ge3$. We backtrack points $p_t,p_{t-1},\dots,p_1$. Choose $p_t$ attaining a new extreme. In general $p_i$ attains a new extreme of $R_i$ outside $R_{i-1}$ in one coordinate, in direction $d_i$ (left, right, down or up), and has its other coordinate inside the corresponding projection of $R_{i-1}$.

For $i\ge2$ that other coordinate cannot have been in the projection of $R_{i-2}$, or $p_i$ would already belong to $R_{i-1}$. It therefore lies in a newly added strip of $R_{i-1}$. Choose $p_{i-1}$ attaining the outer extreme of that strip, in direction $d_{i-1}$ perpendicular to $d_i$. Its other coordinate lies in the projection of $R_{i-2}$ by the growth rule. This justifies the recursion. All points so chosen are distinct, since $p_i\in R_i\setminus R_{i-1}$.

For $i=2,\dots,t$, $p_i$ lies outside $R_{i-2}$ in **both** coordinates, in the quadrant given by $d_{i-1},d_i$. Give it that quadrant as colour. Use the fixed four-colour table whose value on an ordered pair is the comparison type from an interior point to a point in the second colour's quadrant. Then all earlier $p_j$ with $j\le i-2$ compare to $p_i$ by the table. But $p_{i-1}$ is strictly farther in direction $d_{i-1}$ than $p_i$, since it attains the extreme and coordinates are distinct. Their comparison differs from the table. Thus on the induced permutation of $p_2,\dots,p_t$ there is a directed path in that order and no forward skip, giving distance $t-2$. Lemma 2 bounds $t$ uniformly. $\square$

## 4. Cofinal simple permutations would force every permutation

Say the simple permutations of $\mathcal S$ are cofinal if every member of $\mathcal S$ is contained in some simple member of $\mathcal S$. Assume this for contradiction.

For a permutation $\sigma$, an **upward extension** consists of an occurrence of $\sigma$ and one additional point per entry, all additional points above the whole occurrence in $Y$, such that the pairs of corresponding original and additional points lie in pairwise disjoint $X$-intervals. There is no condition on the order of the new points in $Y$. Define downward, leftward and rightward extensions by symmetry.

**Lemma 4.** Under cofinality, every nonempty $\sigma\in\mathcal S$ has an extension in at least one of the four directions belonging to $\mathcal S$.

Write $s=K+1$ and $r=4s$. Let $\tau$ be the $r$-fold substitution power of $\sigma$: the first power is $\sigma$, and at each further step inflate each entry of $\sigma$ by the preceding power. For every $r$-colouring of the entries of $\tau$ there is a monochromatic occurrence of $\sigma$. Indeed for $r>1$ either all top blocks contain colour 1, in which case take one such entry per block, or one block avoids that colour, and induction applies there with $r-1$ colours.

Build a tree of depth $s$ with root at depth 0. At each internal node its children are arranged as the entries of $\tau$, and each leaf stands for a copy of $12$. The tree gives a permutation by successive inflation. Adjoin a single point above and to the right by a direct sum with $1$. The result belongs to $\mathcal S$, so by cofinality take an occurrence in a simple member $\pi$ of $\mathcal S$. Each node now has a box, the bounding box of all selected points in its descendant leaf blocks. Sibling boxes have pairwise disjoint projections in **each** order and have the relative order specified by $\tau$. The root box omits the extra point.

For each leaf grow $R_0,R_1,\dots$ in $\pi$ from its two points. For each depth $i=0,\dots,s$ let $e_i$ be the first round at which $R_{e_i}$ is not contained in the box of its ancestor at depth $i$, counting itself at depth $s$. These times lie in $\{1,\dots,K\}$ by Lemma 3 and the extra point. They are nonincreasing with $i$ by nesting. Thus there are adjacent depths $i,i+1$ with $e_i=e_{i+1}=t$.

At this step some point used to form $R_t$ lies outside the depth-$i$ box. In one coordinate it belongs to the projection of $R_{t-1}$ and hence to that of the depth-$(i+1)$ box. In the other it is outside even the depth-$i$ box. Choose such a witness and record the depth $i$ and its outward direction, giving at most $4s$ leaf colours.

Select a subtree of the same depth in which at every internal node the retained children form an occurrence of $\sigma$ among the original children, and all retained leaves have the same colour. This follows by induction from the leaves upwards: first obtain a monochromatic subtree under each child, then colour the children by those respective colours and use the property of $\tau$.

Let $(i,d)$ be the resulting colour and take a retained node of depth $i$. Its retained children form $\sigma$. In each choose one retained descendant leaf and one original point of that leaf. The chosen original points realize $\sigma$. The leaf witnesses are all outside the parent box in direction $d$ and each is aligned in the perpendicular coordinate with its own child box. The corresponding child projections are disjoint, so the witnesses are distinct and give exactly the required extension in direction $d$. $\square$

A **single** direction now works for every nonempty $\sigma\in\mathcal S$. The property of admitting an extension in a particular direction in $\mathcal S$ is inherited by nonempty patterns, by keeping the corresponding witnesses. If no direction worked throughout, take a failure for each of the four directions. Their direct sum belongs to $\mathcal S$ and fails in every direction, contrary to Lemma 4.

Say this common direction is up, the others being symmetric. For any $m$ start with a member of length $m$, thinking of its points as lying in $m$ separate columns in $X$ order. Apply the extension property repeatedly to the **whole current permutation**. At each step retain all old points and one new point above them per column, using the witness for one chosen old point of that column. The columns remain disjoint and in order: in the extension each old point and its witness lie in a separate interval in the original sequence of columns. After $m$ steps the new points form $m$ successive rows, each above the preceding rows and hitting every column. Choosing one point per column in any prescribed permutation of the row numbers realizes every permutation of length $m$.

This contradicts wqo of $\mathcal S$. For completeness, all permutations are not wqo: standardize the first $2t$ entries of $4,1,6,3,8,5,\dots$ for $t\ge3$. Their inversion graph is a path since peak $j$ forms inversions precisely with valleys $j$ and $j+1$ when present. Inflate both endpoints by $12$. The resulting inversion graph is a tree with just two degree-three vertices, at distance $2t-3$, with all other degrees smaller. An induced embedding must match these vertices and their unique path, forcing equal $t$. Pattern embeddings induce inversion-graph embeddings.

Thus the simple permutations are not cofinal. Their downward closure is a proper subclass of $\mathcal S$ and hence lwqo by Lemma 1. Its substitution closure is all of $\mathcal S$ by the interval contraction argument, so [BV, Theorem 7.4] proves the theorem. $\square$

## References

* [BV] R. Brignall and V. Vatter, [Labelled well-quasi-order for permutation classes](https://escholarship.org/uc/item/8579b1dq), *Combinatorial Theory* **2**(3) (2022), #14, Theorem 7.4 and Conjecture 7.12; [preprint](https://arxiv.org/abs/2103.08243).
* [B] [Two constants and labelled well-quasi-ordering for finite binary signatures](../pouzet-two-named-vertices/BINARY.md), companion research draft.
