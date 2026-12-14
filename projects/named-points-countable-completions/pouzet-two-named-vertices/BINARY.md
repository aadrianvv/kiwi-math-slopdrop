# Two constants and labelled well-quasi-ordering for finite binary signatures

> **Verification campaign (2026-12):** VERIFIED (internal full read, not formal verification or external peer review) · [Report](../../../review/reports/r295.md)

This answers [Pouzet–Zaguia, Problem 3](https://arxiv.org/pdf/2112.02633v2#page=3) for finite relational signatures of arity at most two. The convention permitting coincident names is equivalent: thin a sequence to a fixed equality pattern, then in the repeated case choose any distinct second point on members of size at least two. The smaller diagrams have only finitely many possibilities. This is a companion to [G]; the specific lemmas used there are identified below.

## 1. Statement

Fix a finite relational signature of arity at most two. Relations need not be symmetric, and there may be several independent binary relations. Embeddings are isomorphisms onto induced substructures. A class is hereditary if closed under isomorphism and induced substructures.

**Theorem.** For a hereditary class $\mathcal C$ of finite structures in this signature the following are equivalent:

1. Its members with two distinct named elements are well-quasi-ordered under embeddings respecting the names.
2. Its members with arbitrary colourings by two colours are well-quasi-ordered under colour-preserving embeddings.
3. For every well-quasi-order $Q$, its members with arbitrary $Q$-labels are well-quasi-ordered under embeddings weakly increasing the labels.

This answers the binary-signature case of Pouzet's two-constants question [P, slide 32], not the full question allowing relations of higher arity. It includes, for instance, tournaments, posets, ordered graphs and arbitrary fixed finite lists of directed or undirected relations. The graph-only binary-colouring equivalence is due to the results of Dumas–Lopez and Duron–Mählmann–Toruńczyk; see [DM] and [G] for context. We prove the theorem by transferring several arguments from [G], but **not** by assuming that an auxiliary graph class inherits the named-point or colour hypothesis.

The implications $3\Rightarrow2\Rightarrow1$ are immediate except possibly the ordering of the names. For the latter, mark both names by one colour and all other elements by the other. From a hypothetical bad sequence for the two ordered names, extract an infinite forward embedding chain for the colourings, using infinite Ramsey on comparable pairs. The successive maps restrict to bijections on the two names, and the composites from the first term induce permutations of their two positions. Two permutations agree, so the intervening composite respects the ordered names, a contradiction.

We prove $1\Rightarrow3$. Unary data, including diagonal bits of binary relations, are finite labels to be matched exactly. Nullary bits can be handled by passing to one of finitely many subclasses. For distinct $x,y$ write $\tau(x,y)$ for the list of binary relation bits in both directions. Reversing the arguments applies a fixed involution. Identify the finite set of possible types injectively with elements of a finite field $\mathbb F$ with involution, so that $\tau(y,x)=\overline{\tau(x,y)}$. For example take $\mathbb F_{q^2}$ with $z\mapsto z^q$ for a sufficiently large prime power $q$, assigning fixed types to distinct fixed elements and two-element orbits to distinct two-element orbits. Take zero on the diagonal of the resulting Hermitian matrix $M$. Write $\lambda(S)$ for the rank over $\mathbb F$ of its submatrix from $S$ to the complement.

## 2. Two consequences of two named points

**Directed distances.** For every finite palette $\Sigma$ and every ordered table $F:\Sigma^2\to\mathbb F$, all finite directed distances are uniformly bounded in the digraphs
$$
 x\to y\quad\Longleftrightarrow\quad x\ne y\ \text{and}\ \tau(x,y)\ne F(a(x),a(y)),\qquad a:V\to\Sigma. \tag{D}
$$
In particular the table may have values that are not types.

Here is the precise adaptation of [G, Lemma 1]. On a directed shortest path forward types equal the table except at consecutive positions, where they differ. Center long such paths and take a minimal subshift as there, using the finite alphabet of colours with the actual consecutive type also recorded at each position (pad the last position). The graph of any finite interval with its binary data is realized by heredity; one can record the unary data as well. Choose $R$ so every occurring colour occurs in every interval of length $R$. For $d$ the field rank of the table on occurring colours, all prefix cuts have rank at most $d+1$. The switch bound of [G] is unchanged: at switches of a fixed ordered colour pair in one direction, subtract the constant table entry to get a triangular matrix with **nonzero** diagonal, not necessarily ones. A long run on each side in succession gives a copy of the table and an extra pivot from the first run's last position and its successor. A return to the first side after the second run gives the next pivot, since the column of the last vertex of the second run agrees with the representative of its colour on the previous rows, but differs on its successor's row by the conjugate of a nonzero difference. Reversal uses conjugate transpose. Thus the same constants and the same two deep named positions as in [G, Section 2] give a bad sequence if (D) fails. This uses full-type preservation only, not preservation of the palette or of the path order.

**Excluded patterns.** Call a binary $(m,r)$-pattern an array of distinct elements in $r$ consecutive layers indexed internally by $[m]$, with the following properties:

* In one layer the ordered type is constant for increasing pairs.
* From an earlier to a nonconsecutive later layer the type is constant.
* Between consecutive layers the ordered type is a **nonconstant** function of the comparison of the indices (less, equal, greater).

No condition on unary data is needed. There are $m,r$ for which no such pattern occurs in $\mathcal C$.

For clarity we detail how [G, Lemma 2] applies to this more general pattern. If all sizes occur, compactness of the finite descriptors gives the rational-index layers of that proof. Ignore within-layer bits in the skeleton, retaining just the ordered nonconsecutive types $H(i,j)$ for $i<j-1$. A vertex is mixed to a pair when its two ordered types towards them differ. From any previous pair one can choose two new vertices both mixed to it: take indices strictly between the previous ones when the two strict side values differ, or copy the previous indices when equality differs from the common side value. This works in either direction. A used layer has its pair occupied, and an extra vertex with index smaller than all selected indices is never mixed to any of the layer pairs, including one in its own layer. Hence naming the first pair forces pair alignment as in [G], regardless of the ordering inside a pair. This forces prefix agreement of the retained skeleton, and the finite-ray argument there gives a tail period $p$ under simultaneous translation.

For each phase $a$, aligned strips on $[0,2s]$ with the extra vertex in layer $s\equiv a\bmod p$ still give unbounded shifts $D$ agreeing in
$$
 H(a-d,a)=H(a-d,a+D)\qquad(2\le d\le s)
$$
for arbitrarily large $s$: the extra vertex must go past $2s$ in the target chosen with its own extra vertex farther away. If first failures at finite $d=t$ are unbounded, take the backward pairs in layers $a-t,\dots,a-1$ and name vertices in $a,a+D$ as in [G, Section 3]. At least one member of the nearest pair can be made mixed to the two names by nonconstancy, and both members of the farthest pair are mixed by the failure. No intermediate pair is mixed to the names. The constant-size mixed-set bijection and finite permutation argument of [G] forces the terminal pair onto the terminal pair and some nearest vertex onto a nearest one, contradicting propagation from the terminal pair when $t$ increases. Thus sufficiently long returns are full. Taking two full shifts congruent modulo $p$ for each phase gives the same distance periodicity as in [G]. The ordered nonconsecutive types are therefore determined by residues modulo a common period. Choosing one vertex per layer greedily to disagree on each consecutive pair with this residue table gives unbounded finite directed distances in (D). This proves the exclusion.

## 3. Monadic dependence from directed distances

We establish the following intermediate result without a colouring assumption.

**Lemma 1.** If the hereditary binary class satisfies (D), then its common universal theory is monadically NIP.

Assume not. Apply Braunfeld–Laskowski [BL, Definition 3.18 and Corollary 3.20]. There are, in a model of this universal theory with finitely many added parameters, disjoint tuples without repetitions
$$
 A_i,\quad B_j,\quad C_{ij}=(c^0_{ij},c^1_{ij},\dots,c^{s-1}_{ij})
$$
on two ordered index sets, which we can take to be two copies of the rationals. A quantifier-free formula $\psi$ holds on $(A_i,B_j,C_{ij})$. If the first cell entry $c^0_{ij}$ is kept, no choice for the remaining cell entries makes $\psi$ true after replacing $A_i$ by $A_{i'}$ with $i'<i$, or after replacing $B_j$ by $B_{j'}$ with $j'>j$. The array is indiscernible in the two ordered indices: in particular binary types of any slots depend only on the slots and comparisons of their shared index sorts. This last property also follows by ordinary product Ramsey and compactness applied to finite rectangles, keeping the positive and negative split conditions. All finite substructures of the original-language reduct belong to $\mathcal C$, since otherwise a forbidden finite diagram in this finite signature would contradict its universal theory.

Call a cell slot $t$ **row-sensitive** if at least one of the following holds:

* The type between a slot of $A_u$ and $c^t_{ij}$ varies with the comparison of $u,i$.
* For some cell slot $v$, possibly $t$, the type from $c^v_{u l}$ to $c^t_{ij}$ varies with the comparison of $u,i$ while the comparison of $l,j$ is fixed to one of its two **strict** values.

Define column sensitivity symmetrically. In either case of row sensitivity we have a row probe $a(u)$, using either one row slot or one cell slot with the column fixed outside the active column interval. For active indices its ordered type to $c^t_{ij}$ is a nonconstant function of the comparison of $u$ with $i$ alone. The same holds for a column probe $b(v)$.

Make an auxiliary graph on the $s$ cell slots, joining distinct slots when their mutual binary type is nonconstant as the two index comparisons vary, including equalities. The component containing slot zero has both a row-sensitive and a column-sensitive slot. Indeed if it had no row-sensitive slot, replace $A_i$ by an earlier $A_{i'}$, keep all slots of this component in $C_{ij}$, and take all other slots from $C_{i'j}$. Within the kept group nothing changes. Between that group and the moved cell slots the types are constant by absence of an auxiliary edge. Between it and the new row tuple they are constant by absence of row sensitivity. The rest of the diagram agrees by indiscernibility, also over the parameters. Since the signature is binary, this verifies the entire quantifier-free diagram and contradicts the negative split condition. The column argument uses a later column.

Take a shortest auxiliary path from a row-sensitive slot to a column-sensitive slot, say $t_1,\dots,t_d$, allowing $d=1$. Every path edge has a type that is constant on **different cells** and different at the same cell. Indeed no such edge can have both ends row-sensitive, or both column-sensitive, by shortestness. Variation in one index comparison with the other fixed strict would make both endpoints sensitive in that direction, by the second probe rule and reversal. Thus in the $3\times3$ comparison table each line with the other comparison strict is constant. These lines intersect to give a common value on all eight off-centre entries. The centre differs since we have an auxiliary edge.

We now build a long directed walk. In each index sort take successively increasing disjoint active subintervals $I_1,\dots,I_n$ and $J_1,\dots,J_n$; all lie inside intervals excluding the fixed coordinates of the two probes. Take $u_i\in I_i$, $v_i\in J_i$. Denote the selected list of cell slots in a cell $Z$ by $C(Z)$, and its reverse by $C(Z)^{\rm rev}$. For each $i=1,\dots,n$ append the following **four** blocks in order (a probe is a singleton block and a cell list is one block):
$$
 a(u_i),\quad C(D_i),\quad b(v_i),\quad C(E_i)^{\rm rev},
 \qquad
 D_i\in I_i\times J_i,\quad E_i\in I_{i+1}\times J_i ,
$$
omitting the last block $C(E_n)^{\rm rev}$. Number these $4n-1$ blocks consecutively. The palette consists of the two probe roles and the $d$ selected cell roles. For blocks whose numbers differ by at least **four**, every forward ordered type is a fixed function $F$ of the two roles. In fact the active row coordinates in $I_i$ occur only in blocks $4i-4,4i-3,4i-2$ (when present), and the active column coordinates in $J_i$ only in blocks $4i-2,4i-1,4i$. Thus in either sort, when both vertices use active coordinates, their comparison is strictly increasing at these distances. A probe using a fixed outside coordinate compares constantly to all active coordinates in that sort, and two occurrences of that same probe use equal outside coordinates. If a probe has no coordinate in a sort, no comparison is needed there. These generic comparisons define $F$ for all ordered pairs of roles; no claim is made for all pairs of nearby blocks.

Choose the row of $D_i$ so that the type from $a(u_i)$ to its first cell slot differs from the generic forward value, and the row of $E_{i-1}$, when present, for the analogous difference from its last listed slot to $a(u_i)$. These are independent choices in $I_i$ and are possible by the nonconstant row comparison, choosing $u_i$ with room on both sides. Choose the columns of $D_i,E_i$ similarly for the two contacts with $b(v_i)$ inside $J_i$. The intervening same-cell edges already differ from their generic values by the preceding paragraph. All selected vertices are distinct: the cells are in different rectangles, and probes taken from cell slots have the appropriate fixed outside coordinate. Thus in the flip on the induced structure every successive pair gives a forward arc. Other arcs may be present, including between cells sharing an active subinterval, but none can advance by more than three blocks. The directed distance from first to last is finite and at least $(4n-2)/3$, contradicting (D). $\square$

## 4. Insulation of a graph of copies

Encode a structure $S$ by a simple graph $G_S$ having one centre $x^0$ for each element $x$ and, per binary symbol $R$, two arms $x^{R,+},x^{R,-}$. Join each centre to its own arms. Join $x^{R,+}$ to $y^{R,-}$ exactly when $R(x,y)$ holds. There are no other edges. Denote the number of arm roles by $a$. The term *role* specifies one of the $a+1$ copies, independently of any colouring.

By Lemma 1 the class of structures is monadically dependent: otherwise a first-order transduction using finitely many unary predicates could code all finite graphs, giving IP in a unary expansion of a model of its universal theory by compactness. The class of graphs $G_S$ is therefore monadically dependent by [DMT, Corollary 19.10], since this encoding is a fixed first-order transduction with copying. Indeed the copy matching permits referring to each arm's original element, and finitely many tags specify the roles. Unary symbols can equivalently be coded by diagonals.

### 4.1. The input from the insulation theorem

We spell out the properties used, in the notation of [DM, Appendix D]. They follow from [DMT, Definition 5.2, Observation 5.3, Definitions 7.1–7.2 and Theorem 13.1]. In particular the orderless case can use the same properties by [DMT, Observation 5.3].

For each height $h$ there is a colour bound $k$ so that given any desired number of columns and any sufficiently large set $W$ of vertices of $G_S$, an insulator of height $h$ and cost at most $k$ exists with at least that many columns, each meeting $W$ in its bottom cell. It consists of pairwise disjoint cells indexed by columns $1,\dots,n$ and rows $1,\dots,h$ (bottom to top), with a colouring of the whole graph and a symmetric colour flip $G'$ of $G_S$. The interior excludes the top row and the first and last columns. We use the following properties:

* Each vertex above row one has a neighbour in $G'$ one row lower in the same column.
* A vertex outside the grid is homogeneous in $G_S$ to each colour in the interior.
* For an interior vertex $x$ in row $j$, column $i$, and a grid vertex $y$ in row $t$, column $l$, if $|t-j|>1$ then they are nonadjacent in $G'$. Also they are nonadjacent in $G'$ if $t=j+1$ and $l>i$, or if $t=j-1$ and $l<i$.
* Still assuming $x$ interior, for $|i-l|>1$, adjacency in $G_S$ is determined by the two colours, rows, and which column is earlier. In the remaining close-row cases this is the ordered colour table of [DMT, (O.4.3)–(O.4.4)]; the other cases use the preceding property.

### 4.2. Pulling profiles back to the full binary signature

Fix an excluded binary pattern size $(m,r)$ from Section 2; enlarge it if necessary so both parameters are at least two. Set $h=5r+5$ and take $k$ for this height.

**Lemma 2.** There is a uniform bound on the number of columns with a nonempty top cell in any such insulator of $G_S$.

Otherwise take arbitrarily many such columns. Discard columns within three of the two boundaries and take a subsequence spaced by at least seven. In each chosen column $i$ descend from a top vertex along the guaranteed neighbours in $G'$, retaining one vertex $v_{ij}$ at each row $1\le j\le h-3$. Write $x_{ij}$ for the underlying element of $v_{ij}$. By pigeonholing the finite lists of colours and roles, obtain arbitrarily many columns with the same list. For each fixed $j$, the $x_{ij}$ are pairwise distinct since their selected copies have the same role.

We give the localization argument in detail. Suppose we have vertices of one role and one colour in a common interior row, in distinct increasing columns. For any one of them except the two extremes, its mate in a role joined to that role by the **centre–arm matching** lies in the grid, within one row and one column of it. Indeed the mate sees that vertex and none of its peers. It cannot be outside the grid by the second property above, nor in a distant row by the third and the common colour. If its column were more than one away, take a peer farther from the mate in the same direction. By the fourth property, the mate would see the chosen vertex and this peer alike. This proves localization.

Apply this fact first to get the centres of all $x_{ij}$, using $v_{ij}$ itself when it is a centre. Remove the extreme selected columns, and thin again so that for each row $j$ the centres have common colour and common row and column offsets from $(i,j)$. These centres lie in interior rows and columns; the original spacing keeps their columns distinct and in the same order. Apply localization to them for **each** arm role, removing extremes once more. Every copy of $x_{ij}$ is now in the interior within two rows and two columns of $(i,j)$. Thin once more to fix all their colours and offsets as functions of $j$ and role. All thinnings are by bounded-size records at fixed $h,k,a$ or removal of boundedly many extremes, so arbitrarily many columns remain.

This has three consequences:

1. Underlying elements in different selected columns are distinct, since their centres lie in disjoint column ranges.
2. If $|j-t|\ge6$, the full ordered type from $x_{ij}$ to $x_{lt}$ is constant over **all** choices of $i,l$, including $i=l$. Their centres are distinct, and the two arms reading any specified relation bit are at row distance at least two. Hence their adjacency is determined by the common colours under the fixed flip.
3. For successive rows $j,j+1$, the ordered pair data of their underlying elements, now including whether they are equal, are nonconstant as we compare $i=l$ with $i<l$. Indeed the corresponding selected copies have an edge in $G'$ for $i=l$ and no edge for $i<l$. The fixed copy roles, colours and the underlying pair data determine that answer. Unary and diagonal bits may be fixed first by a further finite pigeonhole on column records.

By finite Ramsey on the selected columns, retain $m$ columns so that all pair data for levels $j,t$ depend only on $j,t$ and the comparison of the column indices. Explicitly, first fix all same-column data by pigeonhole, then colour unordered pairs of columns by the complete cross diagram read in increasing column order. The number of colours depends only on the signature and $h$, so starting with arbitrarily many columns suffices.

Identify two levels if their underlying elements coincide in the same column, a condition now independent of the column. On the resulting classes put an edge when the full cross comparison table is nonconstant. This is well-defined because identified levels agree pointwise. Successive levels are equal or adjacent by item 3. Every edge spans at most five levels **for any representatives** by item 2, and levels $1$ and $h-3$ are distinct classes. A shortest path between their classes therefore has at least $(h-4)/5$ edges, by choosing these representatives at the ends. Take $r$ consecutive vertices of this induced path and one level representing each. We obtain distinct underlying elements forming a binary $(m,r)$-pattern: consecutive comparison tables are nonconstant, all other cross tables are constant, and within levels the data are homogeneous for increasing pairs. This contradicts the choice of $m,r$. $\square$

### 4.3. A separator in the original universe

**Lemma 3.** There is a constant $K$ so that for any $b$, any sufficiently large element set $X$ of any $S\in\mathcal C$ can be spread across a partition $P_1,\dots,P_b$ of $S$, meeting every part, with rank of $M$ between the parts before and after each omitted part at most $K$.

We follow the folding argument of [DM, Sections 5–6 and Appendix D], and include the transfer through the matching. Apply insulation to centres of $X$. By Lemma 2 one can obtain any prescribed number $t$ of consecutive columns with empty top by taking sufficiently many columns. These give $t$ graph parts in order; put the earlier columns and all vertices outside the grid in the first part, and the later columns in the last part. Each part meets the designated centres. Between the parts strictly between any two omitted parts and all parts strictly outside those two, the binary adjacency rank over $\mathbb F_2$ is at most $kh$: the inner vertices are interior, and those of the same colour and row have identical adjacency to every outer vertex, by the second and fourth properties of Section 4.1.

Use $t=6b$ and fold by merging part $i$ with part $t+1-i$, for $1\le i\le3b$. The graph rank between parts before and after any single omitted folded part is at most $kh$, by the just-proved two-omission bound. Write $c=kh$. Group the folded parts into consecutive triples and assign each original element to the triple containing its centre. This is the desired partition.

Indeed, fix the omitted triple of indices $l,l+1,l+2$. Among elements with centres strictly before the triple, at most $c$ per arm role have that arm at index at least $l+1$, since their centre–arm matching submatrix across the cut omitting $l$ is an identity matrix. Likewise among centres strictly after the triple, at most $c$ per arm role have that arm at index at most $l+1$, using omission of $l+2$. Remove these at most $2ac$ exceptional elements for the moment. For the others all directed relation bits across the cut are read from arms on opposite sides of the middle omission $l+1$. Each directed bit matrix has binary rank at most $c$, hence at most $2^c$ row types. Thus the joint type matrix has at most $2^{ac}$ row types, and rank at most that value over $\mathbb F$. Restoring exceptions increases rank by at most $2ac$. This proves the claim with $K=2^{ac}+2ac$. $\square$

## 5. Width and arbitrary labels

The cut function $\lambda$ is symmetric by the Hermitian condition and submodular by the proof of [G, Section 4]: the space of vectors $(v,Mv)$ supported on a set $U$ has dimension $|U|-\lambda(U)$, since column and row cut ranks coincide. These spaces respect intersection and their sums lie in the space for the union.

We recall explicitly why [G, Lemma 3] holds for $M$. For fixed $s$, if every cut separating two disjoint $s$-sets $A,B$ has rank at least $s$, there is an induced witness of bounded size containing them and retaining this property. In an inclusion-minimal witness, for every other vertex $v$ deletion yields an $A$-side $U_v$ of rank $s-1$ after deletion, with $U_v$ and $U_v\cup\{v\}$ both minimum sides before deletion. By submodularity, minimum sides are closed under unions and intersections, and form a chain from $A$ to the complement of $B$ adding a single vertex at each step, in the sense that such a chain can be selected: for a minimal enlargement $S\subset T$ intersect $U_v$ and $U_v\cup\{v\}$ with $T$ and adjoin $S$, for $v\in T\setminus S$.

In the step $S\to S\cup\{v\}$ the rank between $S$ and the complement of $S\cup\{v\}$ is below $s$. Indeed put $W=S\cap U_v$. Both $W$ and $W\cup\{v\}$ are minimum sides, and row $v$ is independent of the rows of $W$ on columns outside $W\cup\{v\}$ since this already holds for the larger row set $U_v$ on the smaller column set outside $U_v\cup\{v\}$. Thus column $v$ is essential in the cut at $W$, hence also at $S$ by restriction of any proposed dependence.

Choose row bases at each chain cut. For two increasing cuts colour their pair by the matrix expressing the earlier basis restricted to columns beyond the later cut in the later basis. These are $s\times s$ matrices over the fixed finite field, of rank below $s$ by the rank drop. If the chains had unbounded length, finite Ramsey gives arbitrarily many cuts with the same transfer matrix $T$ on all pairs. For $D$ a common bound in (D) for the finitely many tables
$$
 F_T((\xi,\eta),(\xi',\eta'))=\xi T\eta'
$$
on pairs of an $s$-row and an $s$-column over $\mathbb F$, take $D+2$ such cuts. Colour each element by its row coordinates at the right boundary of its block and basis column evaluations at the left, filling missing entries with zero. Then forward entries between nonconsecutive blocks equal $F_T$. The first block cannot reach the last by (D); its reachable set separates $A$ from $B$ with rank at most $\operatorname{rank}T<s$, impossible. This proves the bounded witness claim.

Call $W$ well-linked if every cut has rank at least the smaller number of elements of $W$ on its two sides. There cannot be arbitrarily large well-linked sets. Indeed use $s=K+1$ from Lemma 3, take more than $2s$ plus the witness bound many parts there, and spread a sufficiently large well-linked set across them. Taking one representative from each of the first $s$ and last $s$ parts gives $A,B$ with the required linkage. A bounded induced witness misses an intermediate part, so the separator at that omission restricts to a separating cut of rank at most $K$, impossible.

For clarity, bounded well-linked sets give a bounded-width rooted binary decomposition directly in this matrix setting. Fix $b\ge2$ such that there is no well-linked set of size $b$. Recursively divide every nonsingleton $U$ of cut rank at most $b$, starting with the entire universe. If its cut rank is smaller than $b$, peel off one element: the remainder's rank goes up by at most one. Otherwise choose $b$ outside columns $W$ independent on $U$. A cut $S$ witnessing failure of well-linkedness of $W$ splits $U$, since if it did not, the columns of $W$ on the opposite side to $U$ would already force the required rank. As the columns in $W\setminus S$ remain independent on $U\cup S$,
$$
 \lambda(U\cap S)\le \lambda(U)+\lambda(S)-\lambda(U\cup S)
 \le b+\lambda(S)-|W\setminus S|< b.
$$
The complementary piece of $U$ satisfies the same estimate, proving the decomposition bound.

Finally apply the construction and proof of [G, Proposition 5, Sections 5.1–5.4] with these changes:

* A subtree uses at most $|\mathbb F|^b$ colours, indexing exact rows to the outside. The table at a binary node gives the **ordered type** from left to right on the two child colours, with reverse entries given by conjugation. It is well-defined by changing one endpoint at a time, using the Hermitian property. Arbitrary unused arguments can be filled from the field.
* In the branch surgery a side leaf's response vector $\beta$ takes values in $\mathbb F$ and gives the type **from that leaf** to a leaf below the next cut. If the side leaf is on the right, use the conjugate of the corresponding table entry. Thus $F_e((\alpha,\beta),(\alpha',\beta'))=\beta(e(\alpha'))$ is exactly the ordered entry required on forward distant blocks. In the split into reachable and unreachable sides, (D) again gives (5) of [G] from the upper retained side to the lower. This verifies every crossed pair after duplication; the reverse entry follows by conjugation. All within-copy, exterior and bottom comparisons depend only on the same upward transfers as before.
* The guarded edge, level, termination and gap-embedding arguments use only finite palettes and maps, so are unchanged. Keep unary and diagonal bits as exact finite leaf labels alongside the $Q$-labels. At a matched least common ancestor the same ordered table entry yields all binary bits in both directions.

This gives property 3 and completes the proof. $\square$

## References

* [G] [Two distinguished vertices suffice for labelled well-quasi-ordering of hereditary graph classes](../pouzet-two-named-vertices/PROOF.md), companion graph proof, especially Lemmas 1–3 and Proposition 5.
* [P] M. Pouzet, [2020 open-problem slides](https://algos2020.loria.fr/wp-content/uploads/2020/08/openprob-27-18h-maurice-pouzet.pdf), slide 32 of 54.
* [BL] S. Braunfeld and M. C. Laskowski, [Existential characterizations of monadic NIP](https://arxiv.org/abs/2209.05120), Definition 3.18 and Corollary 3.20 in the [author version](https://math.umd.edu/~laskow/Pubs/ExistNIP.pdf).
* [DMT] J. Dreier, N. Mählmann and S. Toruńczyk, [Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes](https://arxiv.org/abs/2403.15201), especially Sections 5, 7, 13 and 19.
* [DM] J. Duron, N. Mählmann and S. Toruńczyk, [Hereditary 2-WQO Graph Classes Have Bounded Clique-Width](https://arxiv.org/abs/2607.10939v2), 2026, Sections 5–6 and Appendix D.
