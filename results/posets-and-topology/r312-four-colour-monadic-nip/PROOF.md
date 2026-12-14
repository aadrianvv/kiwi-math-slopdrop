# Four colours suffice to witness failure of monadic NIP under quantifier elimination

See the [review report](../../../review/reports/r312.md) for proof scope and prior work.

## 1. Statement and comparison with the corrigendum

**Theorem.** Let $T$ be a complete theory with quantifier elimination in a relational language with finitely many constants. If $T$ is not monadically NIP, then $\operatorname{Age}(T)$ is not $4$-wqo.

Precisely, **one model** $M\models T$ has **one expansion** by four unary predicates partitioning its universe whose finite substructures are not well-quasi-ordered by embeddings. Embeddings preserve and reflect relations, hence preserve arbitrary quantifier-free formulas, and respect the original constants. The age contains finite substructures with all the original constants. We allow relations of arbitrary finite arities, without assuming that there are only finitely many relation symbols.

This is the withdrawn well-quasi-ordering clause of Braunfeld and Laskowski [BL, Theorems 1.2 and 5.3], with their convention [BL, Definition 5.1]. Their 2024 corrigendum [Corr, Section 2] points out that the formula used to recover edges in the original argument need not be preserved by embeddings. We do not use that formula or any preservation claim for formulas with universal quantifiers. We use their tuple-coding characterization and their idea of minimizing the sizes of coding tuples. The principal issue is that an embedding may send different entries of one tuple into many other tuples. We split the proof according to whether the two grid coordinates can be detected by order comparisons or only by equality.

## 2. A coding array and the four colours

By the corrected tuple-coding characterization [BL, Theorem 4.1, (1) and (3), and Definition 3.9], non-monadic NIP gives, in a model of $T$, tuples $a_i$, $b_j$ indexed by two copies $I,J$ of the rational order, single elements $c_{kl}$ indexed by $I\times J$, and a formula with finitely many parameters such that
$$
 \phi(a_i,b_j,c_{kl})\quad\Longleftrightarrow\quad i=k\ \text{and}\ j=l . \tag{1}
$$
Quantifier elimination gives a quantifier-free $\phi$. Include the original constants and the parameters in a finite set $P_0$.

We may and do take an array with the following indiscernibility over $P_0$: on any finite selection from the array, the quantifier-free type is determined by the chosen coordinate slots and the relative orders, including equalities, of row indices and of column indices separately. Here an entry of $a_i$ has only a row index, an entry of $b_j$ only a column index, and $c_{kl}$ has both. For completeness, impose these conditions by compactness, retaining (1). For a finite fragment, colour finite row and column selections of each required pair of sizes by the finite truth tables in question, with indices listed in increasing order. The finite product Ramsey theorem yields arbitrarily large finite subarrays homogeneous for each of the finitely many selection sizes. For one pair of sizes this follows by first making the columns homogeneous simultaneously for each row selection from a sufficiently large fixed finite row set, then thinning the rows by ordinary Ramsey; iterate for the finite list of sizes. This proves finite satisfiability, also for an infinite language.

Minimize $p+q$, where $p=|a_i|$ and $q=|b_j|$, among such quantifier-free indiscernible arrays with (1), allowing parameters. Both lengths are positive. All array entries are distinct and outside $P_0$. Indeed within-tuple repetitions could be identified, and constant slots could be absorbed into the parameters. Coincidences across different rows of the row tuples force constant slots by indiscernibility and density, and similarly for columns. Coincidences across the two families likewise force constants. The $c_{kl}$ are pairwise distinct by (1); a coincidence with a row entry would persist on varying $l$, a contradiction, and likewise on the other side. The same observations exclude coincidences with parameters.

Write $A$ for the union of the entries of the $a_i$, and $B$ analogously. Each member of $A$ has a well-defined **slot** in $[p]$ and a row index, and likewise for $B$. The **shape** of an ordered list of $s$ distinct elements of $A$ records its slots and the weak order of its indices. There are at most $p^s s^s$ shapes, and similarly for $B$. A list is **coherent** if all its indices agree.

We will use open subintervals $I_0,J_0$ of $I,J$ for the active indices. We may enlarge $P_0$ to a finite set $P$ by including finitely many entries of $A,B$ with indices outside the respective active intervals. Once these choices are made, in this one model give the four colours to:

* $P$;
* the entries of the active row tuples;
* the entries of the active column tuples;
* the active grid elements $c_{kl}$.

Assign all remaining elements the fourth colour; no remaining elements will be used. If $P$ would be empty, we can reserve an unused row outside the active interval and add one of its entries to $P$. For a finite bipartite graph $E\subset X\times Y$ on finite active row and column sets, use the induced substructure
$$
 M_E=P\ \cup\ \bigcup_{i\in X} a_i\ \cup\ \bigcup_{j\in Y} b_j\
       \cup\ \{c_{ij}:(i,j)\in E\}, \tag{2}
$$
where a tuple in a union means its set of entries.

It suffices to construct an infinite sequence of such substructures with no forward embedding **fixing $P$ pointwise**. Indeed, if the age of this expansion were wqo, infinite Ramsey on comparable pairs gives an infinite forward embedding chain. Choose embeddings of successive terms. They act by permutations of the common finite set $P$, since they preserve its colour. Two composites from the first term induce the same permutation, so the intervening composite fixes $P$ pointwise. This is impossible for the sequence we will construct. In particular we need neither extra colours for slots nor an extra predicate for each parameter.

## 3. The index tests

Throughout this section, a test is a quantifier-free formula on entries from $A,B$ and **one** grid element $c_{uv}$, with parameters in $P_0$. It may use any number of entries of $A,B$, including as fixed arguments, but no other grid element. We allow arbitrary repetitions and order of arguments.

Say that the row direction is **ordered** if some test, with all its tuple arguments and the column $v$ fixed, takes different values on moving $u$ from just below to just above one of its row indices $i$. Here the two sides are chosen so close that no other row index of the test intervenes; indiscernibility makes the two values well-defined. Otherwise call the direction **equality-only**. In the latter case the test has the same value at all $u$ missing its finitely many row indices: the value is constant in each complementary interval by indiscernibility, and consecutive interval values agree. Define the two possibilities in the column direction symmetrically.

In an ordered direction choose a test witnessing the difference between the two side values with the minimum number $s$ of distinct entries at the crossed row $i$. In an equality-only direction choose a test with a difference between the value at $u=i$ and the common side value, again minimizing that number. The second choice exists by (1). In either case $1\le s\le p$.

We explain how to put the chosen row test in the form
$$
 \theta\big(a_i|_D,\, b_l|_H,\, c_{kl};P\big),\qquad i,k\in I_0,\quad l\in J_0, \tag{3}
$$
where $D$ lists $s$ distinct slots and $H$ may be empty. Take the entries of the test at the crossed row as the first argument, and those at the fixed column $v$ of the tested grid element as the second. All remaining arguments from $A,B$ can be put in $P$, choosing small open intervals about $i,v$ missing all their respective indices. By indiscernibility the truth in (3) depends only on the comparison of $k$ with $i$, and is the chosen three-value table (three Boolean entries). The column test is prepared in the same manner. Both preparations may use the **same** active intervals: by independent increasing reindexings of the two rational orders in each finite test, place all its lower background indices below and upper background indices above predetermined active intervals. Use the union of the resulting finite parameter sets. Adding these parameters does not change the minimality assertions, since they are entries of $A,B$ already allowed as fixed arguments.

Here and below the preparations are only needed in cases using the tests. In the equality-only case for both directions we shall instead use (1) directly.

### 3.1. The effect of splitting a test tuple

Consider an embedding of two structures (2) fixing $P$, with a finite set $S$ of source rows. Let $d_i$ be the image of $a_i|_D$ for $i\in S$, and suppose the $d_i$ have a common shape. They are lists in the target row tuples and are disjoint as $i$ varies. For a fixed source edge $(k,l)$ let $e_l$ be the image of $b_l|_H$ and $c_{uv}$ the image of $c_{kl}$. There is **no** coherence requirement on $e_l$. The answers for $i\in S$ are preserved:
$$
 \theta(a_i|_D,b_l|_H,c_{kl};P)
   =\theta(d_i,e_l,c_{uv};P), \tag{4}
$$
writing truth values as bits.

Suppose the common shape is not coherent. In the right-hand expression let the active row coordinate $u$ of the tested grid element vary, keeping everything else fixed. Each index of $d_i$ contains fewer than $s$ of its entries. In the ordered case, crossing any such index cannot change the side value by minimality of $s$. In the equality-only case, there is also no change at the index itself, by the corresponding minimality. The background row indices in $P$ are outside the active interval. Thus in the ordered case the answer has a common generic value away from the indices of $d_i$, and in the equality-only case it is constant throughout the active interval. The generic value is the same for all $i\in S$: evaluate below all the selected active indices and use their common shape. For a fixed $u$, at most $p$ of the disjoint lists $d_i$ can contain an entry at $u$.

Consequently, if $|S|\ge 2p+3$ and every row in $S$ belongs to some selected edge, the common shape **must be coherent**. In the ordered case take an edge with $k$ having more than $p$ rows of $S$ on either side. The two sides give opposite answers on the left of (4), which the generic value with at most $p$ exceptions cannot realize. In the equality-only case a single edge with $k\in S$ suffices, since the left isolates $k$ or its complement, while the right would be constant.

### 3.2. What is recovered

For the common coherent shape write $\gamma_i$ for the target row of $d_i$. For a fixed source edge $(k,l)$ the right side of (4) has a table of three bits according to the comparison of $u$ with $\gamma_i$. This table is independent of $i\in S$: the slots are fixed and all background row parameters are outside $I_0$. Its entries are defined by the array even for comparisons not realized in the finite target. It may depend on the edge through $e_l$ and $v$.

* In the **equality-only** case, for **every** selected edge $(k,l)$ with $k\in S$, we have $u=\gamma_k$. Indeed the table has equal side values and the answer at $k$ differs from that on every other row. Some other row avoids $u$ since at most $p$ lists meet it. This forces equality at $k$, and no other row in $S$ can have that same target index.
* In the **ordered** case, take one edge for each $k\in S$ and suppose their three-bit target tables agree. Then their target grid rows $u$ recover the order of $k$ on $S$, either directly or in reverse. To see this, the common table cannot have equal side values: use the middle edge as in Section 3.1. With opposite side values the one-sets of (4) over the rows $i\in S$ are nested monotonically in $u$, in one of the two directions (the equality bit merely chooses the boundary convention). On the source they are **strictly** nested in $k$, since the two side values differ and every $k$ is represented among the test rows. Hence the target rows are distinct and ordered as asserted.

Both conclusions apply with rows and columns interchanged. The finiteness needed to make the tables agree is elementary: for an individual edge record the image shape of the tested row list at its own row, and, if coherent, the three-bit table just described for that shape and the image of that edge. Use a dummy value if incoherent. The table for the shape is obtained by taking a hypothetical row list in those slots and varying the tested row coordinate on either side of, and at, its index. Its other arguments are the actual $e_l,v$ and the fixed background. This record, made **before** selecting $S$, uses at most $9p^{2p}$ possibilities. The analogous column record uses at most $9q^{2q}$.

## 4. Both directions equality-only: recovering cycles

Here use whole tuples and (1), not the shorter probes. We record a consequence of minimal $p+q$ closely related to [BL, Lemma 4.11]. Let $d$ be a list of $p$ distinct entries of $A$ and $e$ a list of $q$ distinct entries of $B$. Suppose that
$$
 \phi(d,e,c_{u'v'})\quad\Longleftrightarrow\quad (u',v')=(u,v)
$$
in some open rectangle about $(u,v)$. Then $d$ consists of all entries of $a_u$ and $e$ of all entries of $b_v$, possibly permuted. Indeed shrink the rectangle to exclude every other index of $d,e$. There must be an entry at each of $u,v$ by indiscernibility. Freeze all entries at other indices as parameters. Varying the remaining entries together by their respective row and column in the rectangle gives a coding array of the form (1) by indiscernibility: the truth table near the distinguished cell is transported to each new pair of indices. The subarray is indiscernible over the frozen parameters, which lie outside the respective open intervals. By minimality no entries could have been frozen.

Now let an embedding fixing $P$ take whole source tuples to lists $d_i,e_j$, potentially split. Call a row good if its image shape occurs more than $p$ times among source rows, and a column good if its image shape occurs more than $q$ times among source columns. At most
$$
 b=p^{2p+1}+q^{2q+1}
$$
rows and columns in total are not good. If $(i,j)$ is an edge with good ends and $c_{ij}$ goes to $c_{uv}$, we have $\phi(d_i,e_j,c_{uv})$. There is another list $d_{i'}$ of the same shape as $d_i$ missing row $u$, since all such lists are disjoint and at most $p$ meet that row. Likewise take $e_{j'}$ of the same shape as $e_j$ missing column $v$. Replacing either or both lists by these alternatives gives false at $c_{uv}$ by (1) and preservation of quantifier-free formulas.

It follows that $\phi(d_i,e_j,c_{u'v'})$ isolates $(u,v)$ in a small rectangle. In detail, for $u'$ avoiding the indices of $d_i$, the answer with $d_i$ at $u'$ is the same as with $d_{i'}$ at $u$, all column arguments unchanged: for each list the row direction is equality-only, so move the test row to a common position below both lists, then apply shape equality and indiscernibility. Likewise for $v'$ avoiding the indices of $e_j$, independently of the row arguments. Choose the rectangle avoiding all other list indices; this gives exactly the three false cases and one true case required. By the preceding paragraph $d_i,e_j$ are the full tuples at $u,v$.

Use in (2) a sequence of graphs $E$ each consisting of $b+1$ disjoint even cycles of the same length, with these lengths strictly increasing through the sequence. In a forward embedding fixing $P$, an entire source cycle has good vertices. Its incident cells force the same target row for all edges at a given row, and likewise for columns. Different such rows go to different target rows since their image lists are disjoint full tuples, and likewise for columns. Images of grid elements belong to target edges by (2). Thus the source cycle embeds as a subgraph of a disjoint union of strictly longer cycles, impossible. This settles the first case.

## 5. A permutation device for the remaining cases

We will use simple permutations $\pi_n$ of strictly increasing, arbitrarily large sizes such that no earlier one occurs in a later one, even after reversing either of the two orders or interchanging them. A permutation is a finite point set with two linear orders, and occurrence means restriction to a subset. Simplicity means no proper common interval of size at least two.

Here is an explicit construction. For $m\ge8$ use points $V_1,\dots,V_{m+1}$ and $m+2$ points $U$ associated with intervals
$$
 [i,i+1]\ (1\le i\le m),\qquad [1,3],\quad [m-1,m+1].
$$
In the first order insert each $U$ just before the $V$ of its left endpoint in the increasing $V$ list; in the second insert it just after the $V$ of its right endpoint. Break ties in the same order of the $U$'s sorted by left, then right endpoint. Both endpoint sequences are nondecreasing. Thus the inversion graph (disagreement of the two orders) is bipartite with each $U$ adjacent exactly to its interval of $V$'s. It is connected with distinct neighbourhoods on each side. Any common interval is a module of the inversion graph: every outside point sees all or none of it. A proper module meeting both sides would have no external neighbour, while a nontrivial module in one side would force equal neighbourhoods. Hence these permutations are simple.

There are exactly six degree-three vertices, the two extra $U$'s and $V_2,V_3,V_{m-1},V_m$; the rest have degree two. The extra $U$'s have distance at least $(m-2)/2$, by giving a numbered $V$ its subscript and each $U$ its left endpoint, so each edge changes the number by at most two. An induced embedding must hit all six degree-three vertices. Choosing $m_{n+1}>4m_n+6$ precludes a forward embedding, since a path through the source between preimages of the target extra vertices would have length at most $2m_n+2$. The order symmetries preserve or complement the inversion graph; the complements have minimum degree greater than three. Thus the resulting $\pi_n$ have the required property. Choose the first size at least $2\max(p,q)+3$.

Define $\pi^{[1]}=\pi$ and let $\pi^{[h+1]}$ replace each point of $\pi$ by a copy of $\pi^{[h]}$ as a block in both orders. We use two facts.

1. Every $h$-colouring of the points of $\pi^{[h]}$ has a monochromatic occurrence of $\pi$. Induct: if a top-level block misses a colour, apply induction inside it; otherwise take a point of the same colour from each block.
2. Every simple pattern of size at least three in $\pi^{[h]}$ occurs in $\pi$. Indeed intersections with the top-level blocks are common intervals of the pattern. Either descend inside one block or take at most one point per block. This holds also up to the order symmetries.

Set
$$
 h=4\big(81p^{2p}q^{2q}\big)^2,\qquad \sigma_n=\pi_n^{[h]}.
$$
This common bound suffices to colour a point by the row and column records of Section 3 for up to two edges and a binary half indicator for each. These are auxiliary colours on **points of a permutation** assigned after an embedding is given. They are not predicates or labels on the structures.

## 6. At least one ordered direction

**Two ordered directions.** Choose the parameters and tests of Section 3. For each $\sigma_n$ take one row per point in first-order sequence and one column per point in second-order sequence, and as $E$ take the matching corresponding to the permutation. Thus in position-value notation the selected cells are $(i,\sigma_n(i))$, with the indices identified increasingly with finite active sets.

Given a forward embedding fixing $P$, colour each source point by the two records of its cell from Section 3. Take a monochromatic occurrence of $\pi_n$. Its rows and columns both exceed the respective size thresholds. The conclusions of Section 3 apply to the selected rows with their edges, and independently to the selected columns with their edges. In particular the row indices of the image grid elements recover the first order up to reversal and their column indices recover the second up to reversal. These grid elements are selected target cells, not arbitrary points of the whole infinite array. This realizes $\pi_n$ up to the order symmetries inside a later $\sigma_{n'}$, contradicting Section 5.

**One ordered direction.** By symmetry suppose rows are ordered and columns equality-only. For each point of $\sigma_n$ take one column, and **two** rows. Place the first rows in a lower half in the first order of the permutation, and the second rows in an upper half in the second order. The columns may be listed in first order. Join each column to just its two corresponding rows and use (2). Each target column then has exactly two selected cells, one in each half.

Given a forward embedding fixing $P$, colour each source point by the records of its two cells and by the target half of each image grid row. Take a monochromatic occurrence of $\pi_n$. Apply the equality-only conclusion of Section 3 to its columns, using both incident cells of every selected column. The two cells of each point must go into the same target column, and different selected points go to distinct target columns. Hence the two images are exactly the two cells of that column. The half indicators are constant across the occurrence, so the two source halves go consistently to the two target halves, possibly interchanged. Apply the ordered row conclusion separately to the selected rows in each half. The order within each is recovered up to reversal. Consequently the selected target columns realize $\pi_n$ up to order symmetries in a later $\sigma_{n'}$, again a contradiction.

In all cases we obtained a sequence with no forward embedding fixing $P$ inside the age of a single four-coloured model. Section 2 now proves the theorem. $\square$

## References

* [BL] S. Braunfeld and M. C. Laskowski, *Characterizations of monadic NIP*, Trans. Amer. Math. Soc. Ser. B **8** (2021), 948–970. [Corrected version](https://arxiv.org/abs/2104.12989v3), especially Definition 3.9, Theorem 4.1, Lemma 4.11, Definition 5.1 and Appendix A.2.
* [Corr] S. Braunfeld and M. C. Laskowski, [Corrigenda to “Characterizations of monadic NIP”](https://doi.org/10.1090/btran/209), Trans. Amer. Math. Soc. Ser. B **11** (2024), 1226–1232. [Author PDF](https://math.umd.edu/~laskow/Pubs/Corrigenda.pdf), abstract and Section 2.
