# A growth gap and unlabelled antichains in homogeneous binary structures

Proposed proof. See the [internal review and prior-work report](../../../review/reports/r211.md); no formal or external specialist verification is claimed.

## 1. Statement and dependencies

Let $M$ be countably infinite and homogeneous in a finite relational language of arity at most two. Homogeneity means that every isomorphism between finite induced substructures extends to an automorphism. Let $\mathcal A=\operatorname{Age}(M)$ be its class of finite induced substructures up to isomorphism. Write $f_M(n)$ for the number of isomorphism types in $\mathcal A$ of size $n$, equivalently the number of orbits on $n$-element subsets. Embeddings preserve and reflect all relations. We allow any fixed finite list of directed, undirected and unary relations.

**Theorem.** The theory of $M$ is monadically NIP if and only if $f_M(n)\le C^n$ for some $C$ and every $n$. In the monadically NIP case its age has bounded Hermitian cut-rank width, as defined in §4. Otherwise, for some $c_M>0$ and all sufficiently large $n$,
$$
 f_M(n)\ \ge\ \left(\frac{c_M n}{(\log n)^2}\right)^n ,
$$
and its age contains an infinite antichain under unlabelled embeddings. In particular unlabelled WQO implies monadic NIP.

Monadic NIP means that no expansion by unary predicates has a formula with the independence property. A countable homogeneous $\omega$-categorical structure in a possibly infinite binary relational signature reduces to the finite case: retain one relation symbol for each distinct unary or binary relation, of which there are finitely many because each is a union of orbits of singles or pairs. Dropped predicates are mere copies.

This settles the monadic NIP–growth equivalence and one WQO direction in the binary setting of Braunfeld–Laskowski's Conjecture 1; it does not assert that exponential growth implies WQO, or any result for arbitrary label sets. Braunfeld–Laskowski already proved the growth obstruction in weaker quantitative form; the new negative-side claims are the stronger displayed bound in the homogeneous setting and the **unlabelled** antichain. The finite-width decomposition gives the positive growth direction. The corrected [BL] withdraws the 4-WQO argument in the original text; the proof below does not use it.

## 2. From simultaneous distinctions to a grid

Record the unary and diagonal data of an element as its unary colour. On distinct $x,y$ write $\tau(x,y)$ for all binary bits on the two ordered pairs $xy,yx$; write $\tau(y,x)=\tau(x,y)^*$, a fixed involution. Put a separate equality symbol at $\tau(x,x)$. A list of distinct vertices is **uniform** if it has constant unary colour and the same type on every increasing pair. A vertex $u$ cuts a list if the types from the list to $u$ are not all equal.

Consider the following condition:

**(P)** For arbitrarily large $N$ there are disjoint uniform lists $A,B$ of length $N$ with a constant type from $A$ to $B$, and a single vertex $u$ cutting both lists.

Such a $u$ necessarily belongs to neither list. By taking sublists containing the two distinctions, any instance with both lengths at least $N\ge2$ gives one with both lengths exactly $N$.

**Lemma 1.** If $M$ is not monadically NIP then (P) holds.

Homogeneity in a finite relational language gives quantifier elimination: at any fixed arity only finitely many complete atomic diagrams occur, and each determines the truth of every formula on the tuple by homogeneity. Every finite diagram in a model of $\operatorname{Th}(M)$ occurs in $M$ by the corresponding existential sentence.

Apply [BL, corrected Theorem 1.1(3), Definition 3.9]. There are two mutually indiscernible sequences of tuples $(\bar a_i),(\bar b_j)$ over the parameters of a formula $\phi$ and **singletons** $c_{ij}$, with
$$
 \phi(\bar a_i,\bar b_j,c_{kl})\quad\Longleftrightarrow\quad (i,j)=(k,l).
$$
Fix $i,j$ and $u=c_{ij}$. Changing $\bar a_i$ to a different member of its sequence changes the truth value. All atomic data not involving both the changed tuple and $u$ are unchanged, by indiscernibility. By quantifier elimination and arity at most two, the type to $u$ therefore changes in some single coordinate of the tuple, allowing equality. Likewise a coordinate of $\bar b_j$ changes type to $u$ on a replacement of that tuple. Each of the two selected coordinate sequences is uniform and has no repetitions by indiscernibility and the witnessed variation. They have constant cross-type and are disjoint by mutual indiscernibility (constant cross-equality is impossible). Taking finite sublists witnessing both variations proves (P). $\square$

**Lemma 2.** If (P) holds then there are arbitrarily large grids of distinct singletons
$$
 a_1,\ldots,a_t,\qquad b_1,\ldots,b_t,\qquad c_{ij}\quad (1\le i,j\le t)
$$
with the following fixed data, independent of $t$:

* The probe lists $A=(a_i)$ and $B=(b_j)$ are uniform with constant cross-type.
* For fixed nonconstant functions $F,G$ of a comparison,
$$
 \tau(a_s,c_{ij})=F(\operatorname{cmp}(s,i)),\qquad
 \tau(b_s,c_{ij})=G(\operatorname{cmp}(s,j)).
$$
* The cells have a common unary colour and their pair types depend only on the two comparisons of their coordinates, including ties.

**Proof.** Pass in (P) to unbounded sizes with fixed data for the lists without $u$. Fix one instance, marking an increasing pair in each list cut by $u$. Map these four marked elements, **not yet $u$**, to interior positions of arbitrarily long copies of the two lists of this same kind, leaving arbitrarily long wings before and after each marked pair. The map is a partial isomorphism, so by homogeneity we can transport $u$ along it. The transported vertex is outside both enlarged lists because it still cuts both.

Thin each of the four wings to a long list having a single type to this vertex. On each side retain just one of the two marked elements between its wings, chosen so that the triple of types (left wing, centre, right wing) is nonconstant. This is possible because the two marks differ. Fix these triples for unbounded lengths by passing to a subsequence.

On two fixed long lists of the given kind, realize an extra vertex for **every** pair of designated centre positions, having the indicated types on the lists. Indeed for each such pair take sufficiently many elements from the two wings on either side of each centre in the source configuration. The order-preserving map of the two resulting lists to the fixed lists extends by homogeneity; take the image of the extra vertex. No simultaneous extension requirement is involved. Use only alternate positions as candidate centres, retaining the intervening probes for now. Distinct pairs give distinct extra vertices: differing centre coordinates are separated by an intervening probe if the strict-side types differ, and by the probe at a centre if the strict-side types agree. None is itself a probe, since each sees variations on both lists (leave margins).

Discard unused probes. Finite product Ramsey applied to the two index sets now gives the final uniformity. Explicitly, for $1\le p,q\le2$ colour each pair of a $p$-subset of row indices and a $q$-subset of column indices by the entire diagram on the corresponding small rectangle and probes in increasing index order. For one $(p,q)$, start with sufficiently many columns, then enough rows to make the vector of colours over all column $q$-sets constant on row $p$-sets; finally homogenize the columns. Iterate for the four choices, starting sufficiently large. A finite pigeonhole on descriptors gives the same data for arbitrarily large orders. $\square$

These grids imply failure of monadic NIP. Space out the active row and column coordinates. When the two strict values of $F$ are equal, the probe at an active row recognizes exactly that row of active cells by the exceptional equality type. Otherwise use two probes immediately before and after an active row, testing for the two strict types in that order. Among the active cells this again singles out the row. Do the same for columns. Let a unary predicate name just the cells forming any prescribed finite bipartite edge set. Existence of a named vertex passing the two tests defines that edge relation on the probe tuples. Taking the incidence graphs of all subsets of finite sets and applying compactness gives the independence property in a unary expansion of a model of $\operatorname{Th}(M)$. In particular
$$
 M\text{ is monadically NIP}\quad\Longleftrightarrow\quad\neg\mathrm{(P)}. \tag{1}
$$

## 3. The lower side of the growth gap

For this step alone allow any finite relational arity. The count from a singleton coding grid with named parameters is related to [Bodor–Braunfeld–Hanson, Lemma 3.19](https://arxiv.org/pdf/2509.12656#page=8), which uses ordered selections for labelled growth of stable non-monadically stable structures. Here we retain the central logarithmic scale and the general homogeneous non-monadically NIP hypothesis. In the tuple-coding configuration of Lemma 1 replace the formula by a quantifier-free equivalent, including its fixed parameter tuple. For large $n$ set $m=\lfloor n/\log n\rfloor$. Choose $m$ rows and $m$ columns. Put all entries of their tuples and the parameters in an ordered list of length $\ell=O(m)$, repetitions allowed, having $s\le\ell$ distinct entries. The $m^2$ witnesses $c_{ij}$ are pairwise distinct by the coding formula. Discard any in this list, leaving at least $m^2-s$.

Select any $e=n-s$ of the remaining witnesses and take their induced structure together with the list. Its size is exactly $n$. Given the isomorphism type **with the list named**, the selected set of cells is recovered by the quantifier-free tests on vertices outside the list. Each unlabelled type admits at most $n^\ell$ named lists, so
$$
 f_M(n)\ \ge\ n^{-\ell}\binom{m^2-s}{n-s}
 \ \ge\ n^{-\ell}\left(\frac{m^2-s}{n-s}\right)^{n-s}
 \ \ge\ \left(\frac{c_M n}{(\log n)^2}\right)^n .
$$
Indeed the base in the middle is at least a constant times $n/(\log n)^2$, and both $\ell\log n$ and $s\log n$ are $O(n)$. This bound is for all sufficiently large $n$, not just a subsequence. It uses the singleton witnesses from [BL] and counting named tuples, not the recovery of any universally defined relation under embeddings.

## 4. The positive growth bound by a Ramsey cut

Suppose (P) fails and fix $N\ge2$ forbidding the two-list configuration. This section is a finite argument. It works on any family with this fixed exclusion, without requiring homogeneity of a limit.

Encode the off-diagonal types as distinct elements of a finite field $\mathbb F$ so that $*$ acts as conjugation: take $\mathbb F_{q^2}$ with $z\mapsto z^q$ for sufficiently large $q$, matching the fixed points and the two-element orbits separately. Use zero on the diagonal of the Hermitian matrix $H$ of types. The equality symbol remains separate in tests of variation. Write $\lambda(U)$ for the rank of $H[U,V\setminus U]$. This is a symmetric submodular function. Indeed the space of pairs $(v,Hv)$ supported on $U$ in both coordinates has dimension $|U|-\lambda(U)$; intersections correspond to intersections and sums are contained in the space for the union.

**Lemma 3 (Ramsey cut).** There is a constant $K$ such that for every uniform list $X$ of length at least $N$ in a finite structure of the family, one has a cut of rank at most $K$ with $X$ on the first side and every vertex outside $X$ seeing it uniformly on the second side.

**Proof.** Put all vertices cutting $X$ on the first side $L$ and the rest on the second side $R$. The whole list lies in $L$ by the equality symbol. Partition $R$ by the common type from $X$. In each part take the equivalence relation generated by being together in a uniform list of length $N$ inside that part. Its number of classes is bounded: choosing one representative per class gives a set containing no such list, and finite Ramsey on unary colours and increasing pair types in any ordering bounds its size.

For each $u\in L$, the type to $u$ is constant on each generating list. Otherwise $X$ and that list would witness the forbidden configuration. If $u\in X$ the same conclusion follows already from the common cross-type. Thus every resulting class consists of identical columns on $L$. Their total number is bounded by a fixed $K$, proving the rank bound. $\square$

Call $W$ well-linked if every cut has rank at least the smaller number of its members on the two sides. Such sets have uniformly bounded size. Otherwise by Ramsey some $W$ contains a uniform list of length $2t$ with $t>\max(K,N)$. Apply Lemma 3 to the first $t$ terms. All remaining terms of the uniform list see this prefix uniformly, contradicting well-linkedness.

For completeness here is the width implication. Choose $b\ge2$ such that no $b$-set is well-linked. Recursively divide any nonsingleton set $U$ of cut-rank at most $b$, starting at the universe. If $\lambda(U)<b$, peel off a single vertex. Otherwise take $b$ outside columns $W$ independent on $U$. A cut $S$ witnessing the failure of well-linkedness of $W$ must split $U$: if not, the columns of $W$ on the opposite side from $U$ already give at least the required rank. By submodularity and independence,
$$
 \lambda(U\cap S)\le b+\lambda(S)-\lambda(U\cup S)
 \le b+\lambda(S)-|W\setminus S|< b .
$$
Apply the same argument to the other side. This gives a rooted plane binary tree with leaves the elements and each subtree of cut-rank at most $b$, which is the asserted width bound.

Inside each subtree use at most $D=|\mathbb F|^b$ colours for the exact rows to its exterior. The child colours map to parent colours because the exterior only shrinks. A finite table at a binary node specifies the ordered type from the left to the right child on pairs of their colours: changing either element within its colour does not affect the type, by conjugation for the second element. Record the unary data and initial colours at leaves, maps on edges and tables at internal nodes. There are at most exponentially many such descriptions on $n$ leaves, by the plane binary tree count and the fixed finite alphabets. Each determines the structure up to isomorphism. By (1) this proves the positive growth bound, completing the growth equivalence independently of the WQO argument.

## 5. The unlabelled obstruction: permutations and roles

We now show that the grids in Lemma 2 always yield an infinite **unlabelled** antichain. We choose finite induced substructures of these grids. In particular none of the roles used in describing them is given to an embedding.

First we recall a permutation construction also used in the related hereditary-graph problem, given here in full. Regard a permutation as a set with two linear orders. Its inversion graph joins pairs on which they disagree. A simple permutation has no common interval of size strictly between one and the whole size.

For $m\ge8$ form a bipartite graph $H_m$ on $V_1,\ldots,V_{m+1}$ and $U_1,\ldots,U_m,U_-,U_+$. The neighbourhoods of the $U$-vertices are respectively
$$
 \{V_i,V_{i+1}\},\qquad \{V_1,V_2,V_3\},\qquad
 \{V_{m-1},V_m,V_{m+1}\}.
$$
Order the $U$-vertices by increasing left and then right endpoints of these intervals. Both endpoint sequences are nondecreasing. In the first order insert each $U$ just before its left endpoint in the $V$-list, and in the second just after its right endpoint, using the stated order for ties. The inversion graph is $H_m$.

This permutation is simple. A nontrivial proper common interval would be a module in $H_m$, meaning that every outside vertex sees all or none of it. A proper module meeting both sides is impossible by connectedness and bipartiteness; a nontrivial one in a single side would give identical neighbourhoods, excluded by the lists. There are exactly six degree-three vertices, $U_-,U_+,V_2,V_3,V_{m-1},V_m$, and the other vertices have degree two. In an induced embedding between such graphs the six must map onto the six. But the distance between $U_-$ and $U_+$ is at least $(m-2)/2$, since assigning the numbered vertices their indices and the extra two the numbers $1,m-1$ gives edge differences at most two. Thus choosing $m_1\ge8$ and $m_{i+1}>4m_i+6$ gives an induced antichain: the earlier connected graph could supply a path of length at most $2m_i+2$ between the two later extra vertices. Denote the permutations by $\pi_i$. Interchanging their orders or reversing either preserves or complements their inversion graphs. The complements have minimum degree greater than three, so $\pi_i$ cannot occur in $\pi_j$ up to any of these symmetries for $i<j$.

For a permutation $\pi$, let $\pi^{[1]}=\pi$ and replace each point of $\pi$ by a copy of $\pi^{[h]}$ as a block in both orders to obtain $\pi^{[h+1]}$. Two useful facts are:

* Any $h$-colouring of $\pi^{[h]}$ has a monochromatic $\pi$. If a top block misses a colour apply induction there; otherwise select the same colour once per block.
* A simple pattern of size at least three in $\pi^{[h]}$ is a pattern of $\pi$. Its intersection with each block is a common interval; descend if contained in one block, and otherwise take at most one point per block.

Whenever we build the same $s$ roles per permutation point, use
$$
 h=s^s,\qquad \sigma_i=\pi_i^{[h]}.
$$
In a putative embedding of the structure for $\sigma_i$ into that for $\sigma_j$, $i<j$, colour each source point by the $s$-tuple of target roles occupied by the images of its vertices. On a monochromatic $\pi_i$ we obtain a map of source roles into target roles, **not assumed injective**. All selected roles have $d=|\pi_i|\ge4$ vertices. All layouts below restrict on subsets to the corresponding layouts for patterns, since they depend only on comparisons. We will recover a copy of $\pi_i$ in $\sigma_j$ up to order symmetries, which is impossible by the second fact.

We use the following elementary rules. A uniform role is called ordered if its increasing type differs from its reverse, and unordered otherwise. These properties are preserved by any map into a single uniform role; in the ordered case the order is preserved up to reversal. For two roles a **matching** means the table of types has one exceptional entry per row and column, joining the two vertices of each point, and a different common value elsewhere. A **threshold** means two values in a triangular table given by comparing coordinates, with all rows distinct and nested for either value, and likewise all columns. The following apply when all target role pairs are constant, matching or threshold:

* A source matching must map to a target matching and the exceptional pairs must correspond. Rows for the exceptional type are pairwise incomparable as sets of columns. In a threshold restriction they are nested, as they would be also on disjoint subsets of the same ordered role. In a matching restriction only the true exceptional entries can occur exactly once in every row, since the background occurs at least $d-1$ times.
* A source threshold must map to a threshold or to disjoint subsets of the same ordered role. In any matching restriction there are at most two distinct nested sets for one type. The inclusion order of the source rows of a threshold reads the corresponding order of the target row vertices up to reversal: restriction to some columns preserves nesting and the $d$ distinct rows preclude any ties. The same applies to columns.

## 6. Reading two coordinates without labels

For cells $c_{ij},c_{kl}$ with $i<k$ denote the type when $j<l$ by $\alpha$ and when $j>l$ by $\beta$. If $\beta\notin\{\alpha,\alpha^*\}$, take just the cells of the permutation points of $\pi_i$. The unordered pair of conjugate types distinguishes inversions, so embeddings would induce embeddings of their inversion graphs, impossible.

In the remaining cases, on pairs differing in both coordinates the type is either a common symmetric constant or it orders the cells by one coordinate alone: this follows from $\beta=\alpha$ or $\beta=\alpha^*$. In the latter, ordered situation exchange coordinates if necessary to put the intrinsic order first. In particular a list of cells with both coordinates distinct throughout is either unordered or intrinsically ordered by the first coordinate.

An intrinsic coordinate is read directly, omitting its probes. For each other coordinate there are these options:

* If its two strict probe-to-cell values differ, use one probe just **before** each selected coordinate, spacing the active coordinates. Between probes and cells with distinct coordinates on this axis we get a threshold, since ties are avoided.
* If the strict values agree, use a probe at the selected coordinate itself, giving a matching. If the probe list is ordered, its order supplies the coordinate via that matching. Otherwise call this coordinate **free**.

The choices in each construction can be made in a sufficiently large grid, and the same case applies throughout the sequence.

### 6.1. No free coordinate

Take one cell $C$ per point of $\sigma_i$ and one probe per point for each nonintrinsic coordinate. Probe lists on different axes have constant cross-type. Each source threshold reads an order on the source cells, and each ordered matching reads one by using the order on its matched probes.

If $C$ is intrinsically ordered and the second coordinate uses an ordered matching, the two ordered roles may be interchanged, but the matching ensures they represent the same target point. The two orders are recovered. If instead the second coordinate uses a threshold, the source $C$ cannot map into the probe role. Indeed it would have to be an ordered role, whose order then reads the first source order. But the threshold, whether going across the roles or inside that probe role, would read the same order up to reversal for the second. The two orders of $\pi_i$ do not agree up to reversal since $H_{m_i}$ is neither complete nor empty. Thus $C$ maps into $C$ and the threshold must go across the two roles, again recovering the two orders.

If $C$ is unordered and some coordinate uses an ordered matching, only $C$ in the target is unordered and incident to a matching with an ordered role. So $C$ maps into $C$. If both coordinates are thresholds, the only alternative is that $C$ maps into an unordered probe role. Both thresholds would then be read across the same target pair, giving identical orders on $C$ up to reversal, impossible. Thus again $C$ maps into $C$. Matched probes must go to matching partners and thresholds to threshold partners, as $C$ itself is unordered. Their axes are distinct, since using one twice gives orders equal up to reversal. Consequently in every case the selected cells or matched pairs give distinct target points realizing the forbidden permutation pattern.

### 6.2. Exactly one free coordinate

Write the free axis as $j$, with unordered probes $B$. For each point $p$ of $\sigma_i$ give it a distinct $j_p$ and retain $B_p$ at that coordinate. Retain two cells $C^0_p,C^1_p$ with this same $j_p$. All their first coordinates are distinct, those of copy zero lying before those of copy one. Within copy zero the first coordinates follow the position order, and within copy one they follow the value order. If not intrinsic, use two separate lists $A^0,A^1$ to read the first coordinates in their respective ranges by the threshold or ordered matching rule. Put threshold probes inside their own ranges.

The roles $C^0,C^1$ have constant cross-type except possibly a matching at equal $j$. The $B$-role is matched separately to both. If used, $A^0,A^1$ have constant type to one another, to $B$ and to the opposite copy of $C$. Thus all the rules of Section 5 apply even if some of the types of unrelated role pairs happen to coincide.

Each cell role maps into a cell role:

* In the intrinsic case only the cell roles are ordered.
* For first-coordinate thresholds, each cell role is incident to both a matching and a threshold. A target $B$ has no threshold, even internally; a target $A$ has no matching.
* For ordered first-coordinate matchings, a cell role is unordered and matched to an ordered role. Only target cell roles have that property.

For each point the image of $B_p$ must have two **distinct** matched neighbours in cell roles. A target cell vertex has at most one such neighbour in cell roles, and any target $A$ vertex has at most one. Hence $B$ maps into $B$. Its matched cell neighbours are the two copies of **one target point**. This also forces the two cell roles to have different images. The first-coordinate orders are read intrinsically or through their respective $A$ partners: in the threshold case the only threshold from each unordered cell role is to its own $A$, and in the ordered matching case this is its only ordered matching partner. The two orders of the selected points are thus recovered on the same distinct target points up to interchange and reversals. This is the contradiction of Section 5.

## 7. Two free coordinates: cycles survive the background

Now the generic cell type for pairs differing in both coordinates is a symmetric constant. Both probe roles are unordered and their attachments are equality matchings on their own axes. Choose the $2m$ cells at
$$
 (i,i),\quad (i+1,i),\qquad 1\le i\le m
$$
with cyclic indices, for increasing large $m$. Each row and each column contains exactly two selected cells. If the pair type for two cells sharing a row differs from the generic type, omit row probes, using the pair as a direct link. Otherwise include the row probe for each row, producing a two-edge link. Do likewise for columns. The test for direct links is independent of orientation since the generic type is symmetric.

There is now a fixed table $F$ on the surviving roles (cells and at most two probe roles), with $F(t,s)=F(s,t)^*$. Its entries give the generic type except on the edges of a single cycle: the successive row and column links around the original cycle, some subdivided once. Indeed probe–cell entries off the indicated coordinate are constant, all probe–probe data are constant by roles, and the only cell–cell exceptions are the retained direct links. An exception differs from the background in both directions.

Here is why an embedding must preserve that cycle even without the roles. Let $S$ be the role set, and take each multiplicity at least $6|S|$. For each source role $t$, choose six representatives all going into a common target role $p(t)$. For any vertex $x$ of role $s$ going to role $s'$, one of these representatives is distinct from $x$, not a cycle neighbour of $x$, and not mapped to a cycle neighbour of its image, since at most $1+2+2$ are forbidden. Hence
$$
 F(s,t)=F(s',p(t)).
$$
In particular $F(s,t)=F(p(s),p(t))$. Representatives of distinct table rows therefore go under $p$ to representatives of distinct rows, exhausting the row classes, hence the column classes by conjugation. The displayed identities now imply that $s'$ and $p(s)$ have identical rows and columns. Thus every pair keeps its background type under the embedding. The exceptional pairs give an induced embedding of one cycle into another of different length, impossible.

This proves that failure of monadic NIP forces an unlabelled antichain.

$\square$

## References

* [M] D. Macpherson, [A survey of homogeneous structures](https://www.sciencedirect.com/science/article/pii/S0012365X11000422/pdf#page=6), Discrete Mathematics 311 (2011), 1599–1634, Question 2.2.7(3), p. 1604.
* [M87] H. D. Macpherson, [Infinite Permutation Groups of Rapid Growth](https://doi.org/10.1112/jlms/s2-35.2.276), J. London Math. Soc. (2) 35 (1987), 276–286. For the growth-gap connection see [BL, Remark 5.4].
* [BL] S. Braunfeld and M. C. Laskowski, [Characterizations of monadic NIP, corrected text](https://www.math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf), Trans. Amer. Math. Soc. Ser. B 8 (2021), 948–970; [corrigendum](https://doi.org/10.1090/btran/209). See Conjecture 1, Theorem 1.1(3), Definition 3.9, Theorem 5.3, Remark 5.4 and Appendix A in the corrected text.
* S. Braunfeld and M. C. Laskowski, [Existential characterizations of monadic NIP](https://arxiv.org/abs/2209.05120), Theorem 5.3 (general prior factorial lower bound).

## Reviewed companion from the December campaign

Adds positive labelled WQO equivalence for homogeneous oriented digraph catalogue where incumbent explicitly did not prove positive WQO; strong negative count and arc IP. See [macpherson-wqo-growth-homogeneous-oriented-digraphs](supporting/macpherson-wqo-growth-homogeneous-oriented-digraphs.md).
