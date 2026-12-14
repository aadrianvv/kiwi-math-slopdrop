# Unlabelled age antichains from tuple coding

Research draft. Proposed proof, pending independent review.

## 1. Statement

**Theorem.** Let $T$ be a complete theory in a relational language with finitely many constants, with quantifier elimination. If $T$ is not monadically NIP, then the finite substructures of a single model of $T$ contain an infinite antichain under embeddings, with **no auxiliary labels**. The original constants, if any, belong to every substructure. There is no bound required on the arities of the relation symbols.

Embeddings preserve and reflect relations. In particular if $M$ is countable, homogeneous and $\omega$-categorical in a relational language, then
$$
 \operatorname{Age}(M)\text{ wqo}\quad\Longrightarrow\quad M\text{ monadically NIP}.
$$
Indeed such a structure has quantifier elimination: at any fixed tuple length there are finitely many orbits, distinguished by atomic diagrams by homogeneity, so each can be isolated by finitely many atomic tests. The same argument realizes in $M$ every finite diagram occurring in another model of its complete theory.

This is direction $3\Rightarrow1$ of Braunfeld–Laskowski [BL, Conjecture 1]. It implies in particular the withdrawn 4-wqo conclusion in [BL, Theorems 1.2 and 5.3]; see [Corr] and corrected [BL, Appendix A.2]. We do not assume the parameters or the tuple slots of a coding configuration to be individually preserved. The proof below is independent of any companion wqo or growth theorem.

We use a grid of singletons coded by two families of tuples. In the absence of usable order tests, graphs of high density and girth give too many **distinct signatures** of cells to permit an embedding. When an order test is available, a different device is needed. We inflate permutation points into dense rectangles of a fixed size. The Marcus–Tardos theorem forces a substantial part of each rectangle into one target rectangle. A minimality argument then anchors all the entries of the necessary probe tuples to that target rectangle. This is what allows recovery of orders even under embeddings that may split tuples among arbitrary roles.

## 2. The array and the meaning of an ordered direction

By corrected [BL, Theorem 1.1(3), Definition 3.9], in a model of $T$ there are tuples $a_i,b_j$, singletons $c_{kl}$ and a formula with parameters such that
$$
 \phi(a_i,b_j,c_{kl})\quad\Longleftrightarrow\quad (i,j)=(k,l). \tag{1}
$$
Use quantifier elimination to take $\phi$ quantifier-free. Include the parameters and constants in a finite set $P_0$. Take the index sets to be two copies of $\mathbb Q$, called rows and columns. We may require that the full atomic diagram over $P_0$ of any finite selection from the array depends only on the slots used and all comparisons, including ties, of their row indices and separately their column indices. An entry of $a_i$ has just its row, one of $b_j$ just its column, and $c_{kl}$ has both. This is the usual finite product Ramsey and compactness extraction, keeping (1). For a finite fragment, colour the pairs of a finite row subset and a finite column subset of given sizes by the required finite diagram in index order. First make the rows homogeneous simultaneously for all choices from a sufficiently large fixed set of columns; then homogenize the columns. Iterate for the finitely many sizes. This also works in an infinite language since the fragment uses only finitely many atomic tests.

Absorb constant tuple slots into $P_0$ and identify repeated slots. The elements of the resulting array are all distinct and outside $P_0$: a coincidence across two different indices of one tuple family forces constant slots by indiscernibility and density, and likewise a coincidence across the two families. The cells $c_{ij}$ are distinct by (1), and coincidence with a tuple slot would persist on varying the other coordinate. Write $p_0,q_0$ for the resulting lengths of $a_i,b_j$, both positive.

A **test** is a quantifier-free formula on specified array entries and parameters in $P_0$. For the following definition single out one cell argument $c_{uv}$ and fix all other entries used in the test.

* The row direction is **ordered** if in some test the value changes as $u$ passes from just below to just above a row index $i$ used by the other entries, with $v$ fixed, and **none** of the other entries is $c_{iv}$.
* Define orderedness of the column direction by interchanging the coordinates. Call a direction not so ordered **unavailable**.

The two side values are well defined by the ordered-array diagram. The exclusion of $c_{iv}$ is essential. A test requiring another cell in the very same column at the crossed row need not give a row probe independent of the active column. In an unavailable direction crossings at such jointly used cells are still allowed.

For any finite selected structure, we call elements of $P_0$, row slots, column slots and cells its **roles**, distinguishing the slots and individual members of $P_0$. These are descriptions of the construction, never extra predicates.

## 3. Neither direction ordered

For a finite bipartite graph with row vertices $X$, column vertices $Y$, and edges $E$, take the induced structure on
$$
 P_0\ \cup\ \bigcup_{i\in X} a_i\ \cup\ \bigcup_{j\in Y} b_j\
       \cup\ \{c_{ij}:(i,j)\in E\}.
$$
Tuples in a union stand for their entries. Write $v=|X|+|Y|$. Suppose this structure embeds into a later one of the same form. Mark the images of $P_0$ and all row and column tuples, at most
$$
 m=|P_0|+(p_0+q_0)v
$$
elements. Denote the sets of their represented row and column coordinates by $U,V$, with $|U|,|V|\le m$, and the set of marked cells by $Z$, with $|Z|\le m$.

A target singleton has a **signature** given by its answers to all the tests (1) on the images of these named tuples and parameters. The images of the $|E|$ source cells must have pairwise distinct signatures. Here and below this is only a counting argument in an assumed embedding: the fixed lists of arguments are their actual images, whatever their roles.

The elements in $P_0$ and the one-coordinate target roles give at most $|P_0|+(p_0+q_0)(2m+1)$ signatures. This follows by partitioning each axis into its marked positions and complementary gaps. For cells we give the counts explicitly:

* If neither coordinate is marked there is at most one signature. Moving one coordinate between gaps while the other is unmarked cannot cross a jointly used cell, and passage across any other mark cannot change any generic side value by unavailability.
* For each $u\in U$ and a variable column outside $V$, the signature across column gaps changes at most at the columns of cells in $Z$ on row $u$. Thus this case has at most $|U|+|Z|$ signatures in total. Similarly the case of a marked column and unmarked row gives at most $|V|+|Z|$. The bound is simultaneous for the entire test list: even the union of its possible change locations is contained in the marked cells.
* With both coordinates marked there are at most $2m$ actual target cells provided the target graph has girth greater than $2m$, since the graph on the marked coordinates is a forest.

In sum there are at most $|P_0|+(p_0+q_0)(2m+1)+6m+1$ signatures. Choose graphs with $|E|$ exceeding this expression and with girth greater than twice the mark bound of **each** preceding graph, increasing the structure sizes strictly. Such bipartite graphs exist: for any fixed girth requirement $g\ge4$ take two parts of size $n$ with edge probability $n^{-1+1/(2g)}$. The expected edge count is $n^{1+1/(2g)}$, whereas the expected number of cycles of lengths up to $g$ is $O_g(n^{1/2})$. Delete an edge per short cycle from a realization with the difference at least its expectation. This proves the theorem in this case.

## 4. Ordered probes and minimal packets

Suppose at least one direction is ordered; after interchange suppose rows are ordered. We specify the choices made **once, before** any of the finite structures or embeddings.

An admissible packet system is built on the same infinite array as follows.

* Choose disjoint-in-order small row intervals, one for each rational index $i$, and similarly column intervals for $j$. That is, the intervals are pairwise disjoint on a given axis and in the indicated order; such a family exists by embedding the countable lexicographic sum of rational intervals into $\mathbb Q$. Keep them inside a common active region on each axis. In each choose an active coordinate $u_i$ or $v_j$ and a finite ordered pattern of further coordinates, allowing ties with the active one. The pattern is the same at each index. Write $w_{ij}=c_{u_i,v_j}$.
* The row packet $D_i$ is a fixed list of distinct entries whose row coordinates are in its interval. Each entry is a row slot or a cell with its other coordinate fixed outside the active column region. Dually use column packets $E_j$. A common finite parameter tuple $P$ includes $P_0$ and may use arbitrary entries with all their coordinates fixed outside the respective active regions.
* There are quantifier-free tests $\theta,\eta$ with
$$
 \begin{aligned}
 \theta(D_t,E_j,w_{ij};P)&=F(\operatorname{cmp}(t,i)),\\
 \eta(D_i,E_s,w_{ij};P)&=G(\operatorname{cmp}(s,j)),
 \end{aligned} \tag{2}
$$
as bits for **every** $i,j,t,s$. Each of $F,G$ is nonconstant and has different strict-side values in each ordered direction. An unavailable direction uses a nonconstant table with the two strict values equal.

Such systems exist. For an ordered row test as in Section 2 put the entries at the crossed row into $D_t$, those at the fixed cell column into $E_j$, and all others among the parameters. No entry needs both active coordinates, by the exclusion in that definition. Use a single active row position in each interval here, and similarly for the column. Indiscernibility transports the table uniformly. For an unavailable axis use (1), varying just its tuple index. Prepare both tests together, taking unions of the requisite slots. Their finite background indices can be placed outside the same two active regions by independent order-preserving reindexings in each test. Conversely, a packet test with different strict-side values witnesses orderedness as defined in Section 2: move the tested cell coordinate across the packet interval from just before to just after all its marks. Some individual crossing must change the side value, and no entry has both active coordinates.

Minimize $|D_i|+|E_j|$ over these systems, allowing the stated parameters, slots and internal patterns. Fix the resulting system, write $p,q$ for its packet lengths, and also retain the original coding tuples $a_{u_i},b_{v_j}$ in finite constructions for signature counting. They need not belong to the minimal packets.

## 5. What a canonical rectangle forces

In an arbitrary embedding, consider a subrectangle of source indices with $D_i,E_j,w_{ij}$ and $P$ present. Write $d_i,e_j,z_{ij},P'$ for their respective images. Suppose the images $z_{ij}$ are cells $c_{x_{ij},y_{ij}}$, all in one target rectangle of coordinate intervals. Assume that on every two rows and two columns the roles and all pairwise coordinate comparisons among the images of packets, cells and parameters have the same diagram in increasing index order, also for smaller selections. We may assume at least nine rows and nine columns. The use of product Ramsey to get such a subrectangle is justified in Section 7.

**Lemma 1 (anchoring).** In the interior, each entry of $d_i$ has a coordinate in the row interval of the target rectangle and each entry of $e_j$ has a coordinate in its column interval, or the axes are interchanged throughout. The interchange is impossible if only rows are ordered. More precisely the required coordinate lies between two cell coordinates on that axis in the rectangle.

**Proof.** For a slot of $d_t$ carrying a row coordinate $f(t)$ in the target, call this projection active if the comparison of $f(t)$ to $x_{ij}$ is nonconstant as a function of $\operatorname{cmp}(t,i)$. The comparison is such a function by the diagram hypothesis. Define active column projections of $d_t$ using $y_{ij}$, still varying $t$ against $i$, and define active projections of $e_s$ by varying $s$ against $j$.

There is an active projection of $d_t$. Otherwise varying $t$ in the first line of (2) changes none of the roles or coordinate comparisons of the image arguments: those among $d_t,e_j,P'$ are fixed, and only $z_{ij}$ could register a change. This contradicts the preserved nonconstant table. Likewise $e_s$ has an active projection.

Any active projection $f(t)$ is strictly increasing or strictly decreasing in $t$, since the diagram makes it constant or strictly monotone. Its two strict comparisons with $x_{ij}$ (or $y_{ij}$ as applicable) are opposite. Indeed neither can be equality, by strict monotonicity and multiple indices on that side. If the two were the same, the central comparison would have to be equality to have any change consistent with monotonicity, which itself forces opposite side comparisons. Thus each cell coordinate lies strictly between the projections from earlier and later packet indices. In particular, for two row indices with an index between them the associated cell coordinates on this axis are strictly ordered, independently of the column. An active projection from $e_s$ on the same axis would order these coordinates by column independently of row, impossible by considering two separated rows crossed with two separated columns. Therefore precisely one target axis is active for the row packets and the other for the column packets.

We show that **every** packet entry has an active projection. The following reconstruction is important because the original embedding need not take any coherent packet to a coherent packet.

For exposition take the row packets active on target rows and the column packets on target columns; the reversed assignment is treated by interchanging their names and tests. Every inactive projection of any slot compares constantly with all the cell coordinates on its axis. This includes all coordinates in $P'$ by the diagram hypothesis. Such a comparison must be strict since the cell coordinates vary. Hence the projection is outside their full range. Each active projection at an interior index, on the other hand, is strictly between cell coordinates of an earlier and a later index, in one orientation or the other. The relative weak order of all active projections at a common index and the cell coordinate there is fixed, independently of the opposite index. At well-separated interior indices the entire groups of projections and cell coordinates are in strictly disjoint ordered ranges, by comparison with intermediate cells. All assertions here involve only comparisons of two packet indices or one packet index and one cell index on each axis; using several indices to infer inequalities uses transitivity of the actual rational orders.

Make new packets on the original infinite array. Freeze all inactive projections, and the parameter coordinates, at the values in one fixed interior pair of packets and its parameters. This preserves their comparisons within one packet and between the two packets and parameters, since those are fixed by the diagram. They are outside the ranges of the active projections. Place copies of the active patterns in disjoint intervals ordered by their target coordinates, reversing the respective packet order if necessary. In each interval use a single cell coordinate in the recorded weak order relative to all active projections of that packet. The possible dependence of its exact location on the opposite index is irrelevant, because all these comparisons are fixed. This prescription can be repeated at all rational indices within the two open ranges, with every frozen coordinate outside. Slots with no active projection become fixed parameters, as do any entries from $P_0$. An active slot is a slot on its assigned axis or a cell with its other coordinate now frozen, exactly as required in Section 4.

More explicitly, the new tests use the old image roles and the old argument positions of $\theta,\eta$, inserting the newly fixed parameters at the frozen slots. Include the original base parameters $P_0$ as well. Every use of either test in (2) involves just **one** row packet, **one** column packet, one cell and the parameters. Their entire role and coordinate diagram has been preserved for each comparison, after the indicated reversals or axis swap. Comparisons of frozen projections belonging to different copies of the same packet are not needed in either test. Consequently the new tests have (2) for all indices, with nonconstant tables and the same strict-side status on the assigned axes. If an ordered direction had been transferred to an unavailable axis this alone would contradict the converse observation in Section 4. Otherwise the system is admissible, so minimality of $p+q$ rules out any frozen whole packet entry. This proves the lemma. $\square$

## 6. Permutations and target layouts

A permutation is a finite set with two linear orders. A pattern is a restriction to a subset. It is simple if no proper subset of size at least two is an interval of both orders. We use a sequence $\pi_n$ of simple permutations forming an antichain even up to interchanging and reversing orders. We recall the construction to specify also the avoidance property needed later.

For $m\ge8$ form a bipartite graph $H_m$ on $V_1,\ldots,V_{m+1}$ and $U_1,\ldots,U_m,U_-,U_+$. The neighbourhoods of the $U$-vertices in the numbered $V$-list are the intervals
$$
 [i,i+1],\qquad [1,3],\qquad [m-1,m+1],
$$
respectively. Order the $U$-vertices by increasing left and then right endpoint; both endpoint sequences are nondecreasing. Insert them just before their left endpoints in the first order and just after their right endpoints in the second, with the specified tie order. The inversion graph, joining pairs on which the orders disagree, is $H_m$.

These permutations are simple: a proper nontrivial common interval would be a module in $H_m$, with each outside vertex adjacent to all or none of it. A proper module meeting both sides is impossible by bipartiteness and connectedness, and a module in one side would give identical neighbourhoods, excluded by the lists. The six degree-three vertices are $U_-,U_+,V_2,V_3,V_{m-1},V_m$; all others have degree two. An induced embedding must map those six onto the six. But the distance between $U_-$ and $U_+$ is at least $(m-2)/2$, since each edge changes the number by at most two when the extra vertices are numbered $1,m-1$. Take $m_1\ge8$, $m_{n+1}>4m_n+6$, and let $\pi_n$ be the permutation for $m_n$. The earlier connected graph could only supply a path of length at most $2m_n+2$ between the two later extra vertices. Interchanging the orders or reversing either preserves or complements the inversion graph. Any induced subgraph of a complemented member on $k$ vertices has minimum degree at least $k-4$, since its complement has maximum degree three. As our source sizes exceed seven, no sparse member embeds in such a complemented member, giving an antichain up to all the stated symmetries.

Put $\pi^{[1]}=\pi$, and form $\pi^{[h+1]}$ by replacing each point of $\pi$ by a copy of $\pi^{[h]}$ as a block in both orders.

* Every $h$-colouring of $\pi^{[h]}$ has a monochromatic copy of $\pi$. Induct inside a top-level block missing some colour, or else choose one point of the same colour from every block.
* Any simple pattern of size at least three in $\pi^{[h]}$ occurs already in $\pi$: intersections with the top-level blocks are common intervals, so either descend into one block or take at most one point per block.

Consequently all $\sigma_n=\pi_n^{[h]}$ avoid a **fixed** simple permutation $\rho$, independently of $h$: take $\rho$ to be $\pi_1$ with one order reversed. Its inversion graph contains a triangle, whereas every $H_m$ is bipartite. The inverses of the $\sigma_n$ avoid $\rho^{-1}$, and the identity orders also avoid these nonmonotone patterns.

We next give the layouts. Two constants $B,h$ will be chosen in this order: $B$ by Section 7 independently of $h$, and $h$ by Section 8 using $B$. In each finite structure include the parameters $P$, and for each chosen row index $i$ the packet $D_i$ and coding tuple $a_{u_i}$, and analogously $E_j,b_{v_j}$ for the columns. Only the following **core cells** $w_{ij}$ are added. In particular the parameter and packet cells outside the core are confined to a fixed finite set of auxiliary rows or columns.

* If both directions are ordered, for each point of $\sigma_n$ allocate one block of $B$ consecutive chosen row indices and one block of $B$ consecutive chosen column indices. List row blocks in first order, column blocks in second order. Include every core cell in each point's own $B$ by $B$ rectangle and no other core cells.
* If just rows are ordered, allocate **two** row blocks and one column block per point. The first row blocks form one half, in first order; the second blocks form a later half, in second order. Place the column blocks in first order. Include both full rectangles from the point's two row blocks to its common column block.

Blocks on each axis occupy disjoint ordered coordinate intervals including their packet microintervals. These finite structures, as $n$ increases, have strictly increasing sizes: all point packets and core cells have a common positive total size per point, counting any overlaps within packets and coding tuples just once, and the background is fixed.

## 7. The dense rectangle lemma

We prove a size-uniform extraction fact for embeddings between such structures. It applies even if the target is arbitrarily larger than the source.

**Lemma 2.** For every fixed $t$ there is $b_*(t)$ independent of $B,h,n$ and of the target size with the following property. In any source rectangle take any $b$ of its rows and $b$ of its columns with $b\ge b_*(t)$. Some $t$ of those rows and $t$ of those columns give a subrectangle all of whose cell images are **core cells in one target rectangle**, with the canonical role and coordinate comparisons of Section 5.

**Proof.** Mark just the images of $P$, the chosen $b$ row and $b$ column packets and their original coding tuples. There are at most $ab$ marked elements, where one may take
$$
 a=1+|P|+p+q+p_0+q_0 .
$$
There are at most $ab$ distinct marks on each coordinate axis. By (1), the $b^2$ source core cells have pairwise different signatures on the images of the corresponding coding tuples and parameters. We bound the numbers of these signatures in different regions. The marked elements need not lie in the target rectangles being tested.

1. There are at most $C_0 b$ signatures on all target elements **outside** core cells, for a fixed $C_0$. Indeed row and column slots of each kind have at most $2ab+1$ comparison patterns. All remaining noncore cells have at least one coordinate in a fixed finite set of auxiliary indices (depending only on the chosen packets and parameters). For each such fixed coordinate the other one again gives at most $2ab+1$ patterns. Together with $P_0$ these are all possibilities. This bound uses the entire target, not a local bound on the number of actual target elements.
2. For a target rectangle $R$ write $x_R,y_R$ for the numbers of row and column marks in its two block intervals. If $x_R=y_R=0$, its possible signatures are determined solely by the two gaps between consecutive marks in which its intervals lie, allowing the two end gaps. The number of occupied gap pairs of this kind is at most $C_1 b$ for fixed $C_1$. To see this, restrict first to one row half if there are two. Form the $0$-$1$ matrix of gap pairs occupied by such rectangles, of dimensions at most $ab+1$ by $ab+1$. Its ones come from the graph of a permutation on blocks, namely $\sigma_n$ for the target index $n$, its inverse, or the identity, up to which axis is listed first. A permutation pattern in this matrix lifts to that block permutation: choose a realizing rectangle for each required one, since distinct gaps in each direction force distinct blocks in the same orders. Thus the matrix avoids a fixed permutation matrix by Section 6. The linear bound of Marcus–Tardos [MT] gives the assertion, padding with zero rows or columns if necessary and adding the bounds for the two halves. Its constant does not depend on the inflation depth.
3. For a rectangle with $x_R+y_R>0$ the signature count is at most
$$
 (2x_R+1)(2y_R+1).
$$
Indeed every mark outside a block interval compares constantly with all coordinates in it. We have $\sum_R(x_R+y_R)\le 3ab$ because a row block occurs once and a column block at most twice. Hence for any $\delta>0$, summing this product over the marked rectangles with $\min(x_R,y_R)<\delta b$ gives at most
$$
 12a\delta b^2+9ab .
$$
This uses $x_R y_R\le\delta b(x_R+y_R)$ there, and at most $3ab$ marked rectangles.

Take $\delta=1/(48a)$ and then $b$ sufficiently large. At least $b^2/2$ of our source cells must map into rectangles with both counts at least $\delta b$. There are at most $3a/\delta$ of these. Thus one target rectangle receives at least $\delta b^2/(6a)$ source cell images.

A positive fixed fraction of a $b$ by $b$ array contains a full subrectangle of any fixed desired size once $b$ is large. Indeed for density $\epsilon$ at least $\epsilon b/2$ columns contain at least $\epsilon b/2$ hits. Count incidences of those columns with $k$-sets of hit rows and divide by $\binom b k$ to find a $k$-set common to at least $k$ columns for each fixed $k$ and large enough $b$. Use this for the entries mapped into the one chosen rectangle.

Finally take $k$ large enough for finite product Ramsey on two rows and two columns, also including the smaller sizes. Colour by the image roles and weak orders of all coordinate projections of the indicated $d_i,e_j,z_{ij}$ and $P'$. The colour count depends only on $p,q,P$ and the original array slots, not on the target index ranges. The extraction gives the desired $t$-subrectangle. This proves the lemma. $\square$

Choose $t=9$. In the two-ordered case take $B\ge b_*(t)$. In the one-ordered case put $t'=\max(t,b_*(t))$ and take $B\ge\max(t',b_*(t'))$. For each source point apply Lemma 2 first to its first rectangle with output size $t'$, then to the second with those $t'$ columns and any $t'$ rows, with output size $t$. Restrict the first output to the same columns and $t$ rows. Thus both outputs retain the canonical comparisons and have **identical column sets**. No shared-choice requirement between different source points is needed.

## 8. Recovering both block orders

Take any purported embedding of the structure for $\sigma_n$ into that for $\sigma_m$, $n<m$. For each source point $p'$ use the outputs of Section 7. In the two-ordered case the chosen target rectangle belongs to one target point $\gamma(p')$. In the one-ordered case the two outputs also belong to **a single target point**: Lemma 1 does not allow an axis interchange in this case, and every entry of an interior common column packet has a column coordinate within both target column blocks. These blocks are disjoint unless identical. We do not assume that the two target rectangles are in different halves.

Retain at each point the packets and cell at one interior row and column of the output, one per rectangle with the **same** interior column for the two outputs if applicable. By Lemma 1, every slot of every retained packet, and each retained cell, maps to an element with at least one coordinate inside a block of $\gamma(p')$. Such an element belongs to the following bounded list of possibilities:

* A row or column slot at that point's active indices, including the within-packet offsets.
* An auxiliary cell with one such coordinate and one of the fixed outside coordinates.
* A core cell of that point.

Indeed the only cells with both coordinates in active ranges are the chosen core cells. Even if a target column occurs in two rectangles, both rectangles belong to the same target point. There are only a bounded number of possible relative addresses of the displayed kinds for fixed $B$: use the axis, half if applicable, position in the block, microinterval offset and slot or auxiliary coordinate as needed. The upper bound is independent of $\sigma_m$.

Colour $p'$ by the ordered list of those target relative addresses of the retained vertices in the given source argument order, and their comparisons to all coordinates of the common parameter images $P'$. Include the roles and comparison diagram of $P'$ itself. There is a fixed bound $H(B)$ on the number of colours, depending only on $B$ and the fixed packet system and base array. For example let $L(B)$ be the number of elements in one point’s entire finite layout with all auxiliary entries, including $P$. List the possible relative addresses in this layout. There are at most $d=2p+2q+2$ retained argument slots per point, so a bound is $(L(B)+1)^d(1+|P_0|+p_0+q_0)^{|P|}4^{2(d+|P|)^2}$: pad unused slots, record parameter roles, and use one of three comparisons or “not applicable” for each axis on each ordered pair of slots and parameters. This is an auxiliary colouring **after** the embedding, not part of either structure. Use $h\ge H(B)$ in the constructions of Section 6. This choice is not circular since Lemma 2 was independent of $h$.

Take a monochromatic occurrence of $\pi_n$ among the source points. The target points $\gamma(p')$ for these selected points are distinct: equality of a target point and of the address of even the first retained cell would identify two images under an injective embedding. On any ordered pair of different selected points, every target role and coordinate comparison for the retained vertices and the parameter images is determined by the common colour and the pair of comparisons in the **two target point orders**. Indeed across blocks, row comparisons either use a fixed half order or the corresponding point order in that half, and column comparisons use their defining point order. Fixed auxiliary coordinates are outside the active ranges, and comparisons to the possibly displaced parameter images were recorded separately.

The two source orders are recovered from (2) on the retained vertices. If both axes are ordered, to compare points $p',q'$ in the first order use the retained row packet at $p'$ against the column packet and cell at $q'$, and in the second order use the column packet at $p'$ against the row packet and cell at $q'$. If just rows are ordered, use the first test separately in each half, comparing the row packet at $p'$ in that half to the column packet and corresponding cell at $q'$. The strict-side values distinguish the comparisons since different points use disjoint source blocks.

Consequently the ordered pair of source comparison signs is a **single function** of the ordered pair of target comparison signs, for all pairs in the selected occurrence. All four source sign pairs occur because $\pi_n$ is neither increasing nor decreasing. The function on the four target sign pairs must therefore be a bijection and commute with simultaneous negation (reverse the two points). Every such bijection is given by interchanging the two coordinates and/or reversing either sign: there are four choices for the image of $(+,+)$ and two for that of $(+,-)$, and these eight maps give all of them.

Thus $\pi_n$ occurs in $\sigma_m$ up to order symmetries. By simplicity and Section 6 it would occur in $\pi_m$ up to those symmetries, a contradiction. This proves the theorem. $\square$

## 9. Boundary checks

* In a grid with just row and column equivalence on cells, neither strict-side test is available. A marked cell can contribute one exceptional location on its own row and column, but it cannot multiply that allowance by the number of predicates tested. This is precisely the simultaneous count in Section 3.
* With a row order and column equality, there is no reason for a map to carry the two chosen row rectangles into opposite halves a priori. The shared column packet forces only a **common point**. The sign argument recovers both orders even without a half-preservation assumption.
* With two ordered coordinates the target axes can exchange roles, and comparisons with auxiliary cells can in principle mix both orders. The four-sign bijection, not a presumption that each test directly reads its namesake target axis, is what handles this.
* A comparison available only between two cells in the same column need not provide an independent row packet. Section 2 excludes that crossing. When both axes are unavailable, crossings involving a jointly used cell are paid for by the marked-cell term in Section 3.

## References

* [BL] S. Braunfeld and M. C. Laskowski, [Characterizations of monadic NIP, corrected version](https://www.math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf), Trans. Amer. Math. Soc. Ser. B 8 (2021), 948–970, especially Theorem 1.1(3), Conjecture 1, Definition 3.9 and Appendix A.2.
* [Corr] S. Braunfeld and M. C. Laskowski, [Corrigenda to “Characterizations of monadic NIP”](https://doi.org/10.1090/btran/209), Trans. Amer. Math. Soc. Ser. B 11 (2024), 1226–1232, Section 2.
* [MT] A. Marcus and G. Tardos, [Excluded permutation matrices and the Stanley–Wilf conjecture](https://web.math.princeton.edu/~amarcus/papers/permmat/MarcusTardos_permmat.pdf), J. Combin. Theory Ser. A 107 (2004), 153–160.
