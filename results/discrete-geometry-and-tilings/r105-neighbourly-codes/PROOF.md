# The maximum size of a neighbourly code and the equality case

**Research draft.** This is a proposed proof, without formal verification or external peer review.

A *neighbourly $k$-code* is a finite family of words in $\{0,1,*\}^L$ with exactly $k$ bits per word, all supports distinct, and exactly one conflict per pair. A conflict is a position with opposite bits. We may permute positions, reverse the two bits in any position, and add or delete all-star positions.

Let $T=\{00*,1*0,*11\}$. Starting with $G_2=T$, form $G_{k+1}$ from two copies of $G_k$ on disjoint positions, using stars outside each copy and adjoining one new position with bit 0 throughout one copy and 1 throughout the other.

**Proposed theorem.** For every $k\ge 2$ and every length,
$$
|V|\le g_k:=3\cdot 2^{k-2}.
$$
Equality holds precisely for $G_k$, up to the operations above.

**Prior work and proposed advance.** [Kisielewicz and Przesławski, §3](https://arxiv.org/abs/1902.05597v1) conjectured the size bound. [Grytczuk, Kisielewicz and Przesławski (GKP)](https://arxiv.org/abs/2611.35194v1) restate it as Conjecture 2.2. Their Theorem B proves it through weight eight and gives the general bound $(35/46)2^k$. This proof uses their exchange, rank and volume arguments.

[Lluis Eriksson, 30 November 2026, v1](https://doi.org/10.5281/zenodo.24731706), Theorems 2.1–2.3, gives the inductive exchange for uniqueness, the terminal reciprocal correction $2/[g(g-2)]$ and uniqueness through weight seven, including the consequences $S_4\le23$, $S_5\le47$, $S_6\le95$. His Theorem 3.1 presents a conditional argument for all weights involving a class of compatible $(2,2)$ columns with private pairs on both sides, denoted $c_2^0$. The present proof uses his exchange principle and correction, with a different argument for the exchange step.

The proposed extensions are the size bound for $k\ge9$ and uniqueness for $k\ge8$, including the remaining case of GKP §7, item 4. GKP Lemma 6.11 already counts incidences outside private pairs and assigns zero to columns with two private pairs, including Eriksson's $c_2^0$ class. In §§3–4 we use two instead of four as the bound for a compatible $(2,2)$ column with one private pair. We also strengthen the unit estimate in GKP Lemma 6.12 by proving that a $(2,2)$ column with no private pairs marks at least $3/2$ units of uncovered volume. The key is that two matches of the reduced patterns across such a column would force private pairs.

## 1. Extremizers and proper exchanges

The construction gives the lower bound. Put $n=|V|$, $g=g_k$, $Q=2^k$, and $\Delta=Q-n$. A word represents the cylinder of bit strings agreeing with it. Measure volume by uniform probability times $Q$, so each word has volume one. Cylinders of conflicting words are disjoint, and a maximum over all lengths exists since $n\le Q$.

We use two choices of $V$.

* For the size bound, suppose some code beats $g$. Doubling preserves this strict inequality, so take a weight $k\ge5$ where this occurs. Choose a maximum code with as many triangles as possible.
* Once the bound is proved, suppose uniqueness fails and take the least such $k$. Choose a noncanonical code of size $g$ with as many triangles as possible. Weight two has a unique extremizer since three pairwise intersecting distinct edges either form a triangle or share a vertex, and three bits at a shared vertex cannot be pairwise opposite. Thus $k\ge3$.

Here a triangle consists of three words with $k-2$ common bits, their *core*. The remaining two bits per word form a copy of $T$. In either choice $V$ is maximum. By GKP Lemma 6.1 and Corollary 6.2 each outside word conflicts with the core exactly once and has stars throughout the three local positions. In particular triangles are disjoint and their cores conflict pairwise once. Write $t$ for their number and $N=n-3t$. If $N=0$, the disjoint cores give $4t\le Q$, hence $n=g$. They then form a full partition of weight $k-2$, which by GKP Lemma 5.3 is the complete binary tree with independent positions at its internal nodes. Restoring the isolated triangles gives $G_k$. Thus $N>0$.

For a word $v$, let $c_i(v)$ be the number of words with the opposite bit at a support position $i$. Sort these counts as $c_1\le\cdots\le c_k$. Their sum is $n-1$. Given $j\ge2$ chosen positions, delete $v$ and all words hitting it there, and insert a copy of $G_j$ on fresh positions prefixed by the unchanged $k-j$ bits of $v$. The surviving words conflict once with this prefix. Maximality gives
$$
\sum_{a\le j}c_a\ge g_j-1.
$$
For $v$ outside triangles we have the stronger inequality
$$
\sum_{a\le j}c_a\ge g_j \qquad(2\le j<k). \tag{1}
$$
Indeed, equality in the weaker bound gives a size-preserving exchange. Each old triangle is deleted entirely or survives intact, by isolation. The deleted set contains $v$, hence fewer than $g_j/3$ triangles, and the fresh words add $g_j/3$. This is GKP Lemma 6.3 in the size argument.

For uniqueness this is Eriksson's Theorem 2.1. Here is a proof using just the root split. We must exclude the possibility that the new code is canonical. Suppose it is. Its root position has bits on all words, so on the inserted copy it must belong to the unchanged prefix. Indeed there are surviving words since $j<k$, and all those words have stars on every fresh position. Therefore the entire opposite root half survived. The cores of the triangles in that half tile the opposite half-cube. Those triples were already triangles of the old code. By isolation every deleted word conflicted with each of their cores, hence its cylinder was disjoint from the entire opposite half-cube. Thus it too had the root bit of the inserted copy. The old code consequently had a root splitting it into two halves of size $g/2$. Removing this root gives two extremizers of weight $k-1$, canonical by minimality. Their active positions are disjoint since every active position of a canonical code is mixed, and cross pairs already conflict at the root. This contradicts noncanonicity and proves (1).

At $j=k$ the stronger bound holds in the size argument. In the uniqueness argument the sum equals $g-1$.

## 2. Rank and volume bookkeeping

We detail the estimates to make the dependence on the final prefix explicit. Use the notation of GKP §6. A mixed column has profile $(a,d)$ if its side sizes are $a\ge d\ge1$. A $(1,1)$ column outside triangles joins a *private pair*. By (1) each outside word has at most one count below two. Hence the $m$ private pairs are disjoint.

Erase the private bit on both ends of each pair and contract each triangle to its core. In the resulting packing, different groups have disjoint cylinders, as all conflicts between groups survive. Each private pair now occupies volume at least three, since two distinct supports of weight $k-1$ give intersection volume at most one. A core occupies four. The uncovered volume is therefore at most
$$
E=\Delta-m-t\ge0. \tag{2}
$$

For uniqueness at $k=3$, a triangle would give a root by isolation and hence the canonical code. Otherwise (1) and the total five force every word to have counts $(1,2,2)$. All profiles are then $(1,1),(2,1),(2,2)$. If $e$ and $c'$ count the last two types, then $6=2m+2e$ and $12=e+4c'$. Thus $e=0$, $m=3>\Delta=2$, contradicting (2). In what follows $k\ge4$.

Among the $N$ outside words let $z$ count those with $c_1=0$, $b$ those with $c_1\ge2$, and $s$ those with $c_1=1$ that are outside private pairs. Thus $N=2m+s+b+z$. Let $h$ count mixed columns. Let $r$ be the rank over the reals of the following difference matrix. Rows are indexed by private pairs, columns by the two sides of each mixed column other than the private and triangle-local columns. Entries are differences of the two ends' membership indicators. GKP Lemma 6.6 gives
$$
h\ge n+t-1+r,\qquad r\ge1\text{ if }m>0. \tag{3}
$$
Indeed, after contraction and erasure the side indicators give a matrix $B$ with $BJB^T$ the adjacency matrix of the complete multipartite graph having the private pairs and singletons for parts. Here $J$ interchanges the sides of each column. The negative index on the row space is at least the number of parts minus one, by taking zero-sum combinations of representatives. The private differences span an $r$-dimensional totally isotropic space orthogonal to that negative space. The negative index of $J$ is $h-3t-m$, giving (3). The differences are nonzero by distinct supports and (1), which excludes a nonmixed bit on an end.

Define
$$
F(v)=\frac12\sum_{i=1}^k\frac1{\max(1,c_i)},\qquad
D=\begin{cases}
0 & n>g,\\
N/[g(g/2-1)] & n=g.
\end{cases}
$$
For $z,s+2m,b,3t$ respectively the comparison sequences of GKP Table 5 begin
$$
(1,3,3),\quad(1,2,3),\quad(2,2,2),\quad(1,1,3)
$$
and continue with $6,12,24,\ldots,g/2$. For triangle words the first two counts are one and the others at least three by isolation and the weaker exchange bound. For outside words use (1), raising any zero to one. Following Eriksson, Proposition 1.1(c) and Theorem 2.2, in the uniqueness case lower the last comparison entry by one for outside words only. The resulting sequences are sorted and their prefix sums are bounded above by those of the actual positive counts. The comparison sequence thus gives an upper bound for the reciprocal sum by GKP Lemma 6.4. Indeed, for a sorted positive sequence $x$,
$\sum_i (u-x_i)_+=\max_j(ju-\sum_{a\le j}x_a)$, including $j=0$. Integrating against $2u^{-3}\,du$ on $(0,\infty)$ gives $\sum_i1/x_i$. The last-entry adjustment costs at most $1/[g(g/2-1)]$ per outside word in $F$. Summing gives
$$
\sum_v F(v)\le n(1-1/g)+t+(2m+s-b)/12+D.
$$
A mixed column contributes $1+(a-d)^2/(2ad)$, with excess at least $a/8$ for $d=1$, $a\ge2$. Nonmixed bits contribute $z/2$. Combining with (3) yields
$$
b+6z+s/2+12r+12(n/g-1)\le2m+12D. \tag{4}
$$
If $m=0$ the left side is at least $N/2$, and $12D\le N/5$ for $k\ge4$, impossible. Thus $r\ge1$. At $k=4$ we are in the uniqueness argument, so $2m\le2\Delta=8$ and $12D\le12/5$, contradicting (4). Hence $k\ge5$.

## 3. Counting small sides

Let $e$ count $(2,1)$ columns and write $s=2e+H$. By (1), a word counted in $b$ has at most three counts equal to two, and a word counted in $s$ at most one. Let $\rho$ and $\sigma$ be the respective total shortfalls from these maxima. Let $J_2$ count entries equal to two in these groups arising from profiles $(a,2)$ with $a\ge3$.

The refinement of (4) in GKP Lemma 6.10 gives
$$
b+6z+e+\tfrac53H+\tfrac23\rho+\tfrac45\sigma+
\tfrac13J_2+12r+12(n/g-1)\le2m+12D. \tag{5}
$$
For clarity, with two, one or zero counts equal to two in the $b$ group, use first four entries $(2,2,3,5),(2,3,3,4),(3,3,3,3)$ respectively. These lower the upper estimate for $F$ by at least $1/18$ per missing two. In the $s$ group with no two use $(1,3,3,5)$, saving $1/15$. The final adjustment at $k\ge5$ is unchanged. The column excess is $1/4$ on $(2,1)$, at least $2a/9$ on $(a,1)$ with $a\ge3$, and at least $a/36$ on $(a,2)$ with $a\ge3$. Substitution gives (5).

Call a nonprivate mixed column compatible when neither of its sides separates the ends of any private pair. Write $e_0$ for the number of compatible $(2,1)$ columns. For compatible $(2,2)$ columns let $u$ count those with no end of a private pair, and $w$ those with one private pair. Set
$$
C=u+w/2.
$$
This weighting counts one quarter per incidence outside private pairs. We claim
$$
e\le e_0+2r,\qquad
3b+e+H-\rho-\sigma\le J_2+12r+4C. \tag{6}
$$
As in GKP Lemma 6.11, incompatible $(2,1)$ columns can only separate a pair at the singleton side. These singleton sides give signed unit vectors on at most $r$ rows, and each end has at most one count equal to two by (1). For $(2,2)$ columns a basis of their side vectors covers at most $2r$ rows since each vector is supported on at most two rows. At most $4r$ such columns are incompatible, by the same restriction on the ends. Each contributes at most three of the entries being counted. The total $3b+2e+H-\rho-\sigma$ includes at most $e$ entries on singleton sides of $(2,1)$ columns. The remaining contributions give (6).

We use the first inequality of GKP Lemma 6.12,
$$
e_0\le E. \tag{7}
$$
Its hypotheses used in the proof hold here also in the equality argument. Compatible $(2,1)$ columns contain only uncontracted single words. Each word on a larger side is on only one such larger side and occurs as a singleton at most once, by (1) at lengths two and three. The directed components in that proof are therefore trees or unicyclic. Equal projected patterns on a directed triangle would contradict isolation. The tree and cycle estimates of that lemma use only these properties, distinct supports, exact single conflicts and the packing (2). In particular they require no strict exchange at length $k$. The appendix includes the details.

## 4. A stronger volume bound

We prove
$$
3e_0+3C\le 10E. \tag{8}
$$

For a compatible $(2,1)$ column, flip the two words on the larger side in that column and mark the portion outside the singleton. This marks at least one unit of uncovered volume. For a compatible $(2,2)$ column with one private pair, flip the enlarged union of the pair and mark the part outside the other two cylinders. This again marks at least one unit. Indeed all groups outside the column have stars there and retain their conflict with each flipped cylinder.

Now consider one of the $u$ remaining columns $i$, with words $A,B$ on one side and $C',D'$ on the other. Let $p$ be the conflict of $A,B$ and $q$ the conflict of $C',D'$. The opposite side must have stars at each such conflict, since every cross pair already conflicts at $i$. In particular $p\ne q$. Delete $i,p,q$ to obtain four patterns of weight $k-2$. They are mutually consistent, and within each side the two supports are distinct.

**At most one cross pair of reduced patterns is equal.** Otherwise the two equalities are a matching, and after relabeling the words have the form
$$
\begin{array}{c|ccc|c}
 &i&p&q&\text{remaining pattern}\\\hline
 A &0&0&*&R\\
 B &0&1&*&S\\
 C'&1&*&0&R\\
 D'&1&*&1&S
\end{array}
$$
Every outside word has a star at $i$. Comparing its number of conflicts with $A$ and $C'$ shows that a bit 1 at $p$ occurs exactly with a bit 1 at $q$. Comparing with $B,D'$ gives the same assertion for bit 0. Both orientations cannot occur among outside words, since they would conflict twice. If any outside word uses these positions, its two opposite counts there are consequently both one. By (1) it must lie in a triangle, whose two local columns must then have profile $(1,1)$ by isolation. This is impossible as both $p,q$ already have two original bits and an outside bit. Hence there are no outside bits on $p,q$, making both sides private pairs, contrary to the choice of column.

Flip all four words at $i$ and mark the parts outside the original four cylinders. The overlap of a flipped word with an original word on the opposite side has volume at most $1/2$ for equal reduced patterns, and at most $1/4$ otherwise. Indeed the union of their supports includes $i,p,q$ and at least $k-2$ or $k-1$ further positions respectively. The four cross overlaps in one direction thus sum to at most $1/2+3/4=5/4$. The same holds in the reverse direction. All flipped cylinders are mutually disjoint. Hence this column marks at least
$$
4-2(5/4)=3/2
$$
units, all uncovered.

To bound multiplicities, fix a point marked by $h_1$ columns of type $(2,1)$ and $h_2$ of type $(2,2)$. At each marker take one witnessing word, with its private bit erased if applicable. It disagrees with the point only at that marker. Different markers give distinct words, and compatibility prevents choosing two ends of one pair. Thus any two witnesses still conflict once, necessarily at one of their markers. Each marker can account for at most the number of words on the opposite side, so
$$
\binom{h_1+h_2}{2}\le h_1+2h_2.
$$
This gives $3h_1+2h_2\le10$ since at total five all markers have type $(2,2)$, and at total four at most two have type $(2,1)$. Integration gives
$$
3e_0+3u+2w\le10E,
$$
which implies (8).

## 5. Conclusion

Using $n=2m+3t+2e+H+b+z$ and $\Delta=m+t+E$, apply (5) three times and then (6) to obtain
$$
\begin{aligned}
6(n-3\Delta)
&=6b+12e+6H+6z-6m-18E\\
&\le 3b+9e+H-12z-2\rho-\tfrac{12}{5}\sigma-J_2
-36r-36(n/g-1)+36D-18E\\
&\le 8e+4C-12z-\rho-\tfrac75\sigma
-24r-36(n/g-1)+36D-18E.
\end{aligned}
$$
By (6)–(8),
$$
8e+4C\le 4e_0+4(e_0+C)+16r\le \tfrac{52}{3}E+16r.
$$
Consequently
$$
6(n-3\Delta)\le -\tfrac23 E-8r-36(n/g-1)+36D<0.
$$
Here $r\ge1$ and either $D=0$ or $D\le1/(g/2-1)\le1/11$. But $n\ge g$ implies $n\ge3\Delta$. This rules out the size counterexample first, and then the uniqueness counterexample, proving both assertions.

**Geometric consequence.** If every two simplices of a family of full-dimensional $d$-simplices in $\mathbb R^d$ intersect in dimension $d-1$, GKP Lemmas 2.3 and 5.6 give a neighbourly $(d+1)$-code without a triangle for $d\ge2$. Since $G_{d+1}$ contains triangles, the family has at most $3\cdot2^{d-1}-1$ members. For $d=4,5,6$ this recovers Eriksson's Theorem 2.3(a). The extension starts with $S_7\le191$. For a family based on a common facet hyperplane with all simplices on the same side, deleting the common bit gives a neighbourly $d$-code. A triangle in this code would restore to a triangle in the original one. Thus the same argument gives at most $3\cdot2^{d-2}-1$ members, extending the bound of Eriksson's Theorem 2.3(b) to $d\ge8$. The exact geometric extremum in dimension four and the rainbow-transversal question for arbitrary codes remain open in this draft.

## Appendix. The structural and packing lemmas used above

Here are proofs of the three inputs from GKP for which the main text gave only references. These arguments are due to GKP.

**Triangle isolation (GKP Lemma 6.1).** On its three local positions normalize the triangle to $00*,1*0,*11$. A word conflicting with the core must have stars on all three positions. Any other outside word must hit each of the three triangle words locally, so its local pattern is $010$ or $101$. Only one of these patterns can occur since they conflict three times. If such a word exists, remove it and the triangle. Its remaining $k-3$ bits conflict exactly once with every surviving word, so they can be prefixed to $G_3$ on fresh positions. This replaces four words by six, contradicting maximality. Thus all triangle-local positions are unused outside. Two words in a triangle share $k-1$ support positions, while any outsider shares at most $k-2$ with either. This proves disjointness of triangles, and their mutual conflicts must be between cores.

**Full partitions (GKP Lemma 5.3).** Suppose $2^j$ words of weight $j$ conflict pairwise once, allowing equal supports. Their cylinders tile the cube. For $j>0$, fix a support $S$ and sum the sign $(-1)^{\sum_{i\in S}x_i}$ over the cube. The total is zero and each word of a different support contributes zero. As a result each word on $S$ must have a partner there. Three bit strings on $S$ cannot be pairwise at Hamming distance one. Thus words pair off, and each pair differs in just one coordinate. Every outside word has a star there, or its conflict totals against the pair would differ. Erase that coordinate and merge the pair. Merging all pairs gives a full partition of weight $j-1$. Starting from the unique empty pattern at weight zero, reversal gives the asserted binary tree.

**The bound $e_0\le E$ (GKP Lemma 6.12, first inequality).** On the words participating in the $e_0$ compatible $(2,1)$ columns draw an arc from each word on a larger side to the singleton opposite it. Outdegree is at most one, and any vertex with an outgoing arc is a singleton in at most one column. The graph has no double edges by the single conflict rule. Erase all these columns. Only adjacent words can now overlap, and no new overlaps with any other groups of the packing are possible. We show that each component using $a$ columns gains at least $a$ in union volume. The available gain is bounded by the uncovered volume in (2).

An internal vertex with an outgoing arc has two children. If both are leaves, their enlarged cylinders have volume two each and are disjoint. They have distinct supports because they lost just the same one position. They cannot both be contained in the enlarged parent cylinder of volume four, as then they would be complementary halves with identical supports. Thus some leaf has at least one unit of volume outside its parent, by the intersection sizes of cylinders. This unit is covered only once.

A tree has $2a+1$ vertices. If the root was singleton in $d$ columns, the sum of enlarged volumes is
$$
2^d+4(a-d)+2(a+d)\ge6a.
$$
The two classes of the bipartition each consist of disjoint cylinders, so unless both sums equal $3a$, their integer maximum is at least $3a+1$. If they are equal and there is a nonroot internal vertex, take one farthest from the root. The preceding leaf argument adds at least one unit outside the class of this parent. If only the root is internal, the leaves alone give $4a\ge3a+1$.

A component with a cycle has $2a$ vertices, all with outgoing arcs, and $a$ are singletons. Enlarged volumes sum to $6a$. Multiplicity is at most two unless the cycle is a triangle, since any clique of three must be a directed cycle. In that case the three cycle cylinders each have volume four. They cannot be identical, since this would give a triangle of the original code with local columns of profile $(2,1)$, violating isolation. Their triple overlap is thus at most two.

If that overlap is positive, the three projected cycle patterns are mutually consistent. Each cycle vertex has one child off the cycle. A branch with a nonleaf child gives one unit covered only once by the deepest internal vertex argument. A leaf child also gives such a unit unless contained in the parent. There cannot be two contained leaf children at different cycle vertices. Each contained child would fix one extra bit beyond its parent. Its conflict with the other parent must be at that bit since the parents are consistent. The two extra positions must be different, each present in one parent and absent from the other. The children would consequently conflict twice. Thus at least two units are covered only once, offsetting the possible triple overlap. The union has volume at least $3a$ also in this case, as required.
