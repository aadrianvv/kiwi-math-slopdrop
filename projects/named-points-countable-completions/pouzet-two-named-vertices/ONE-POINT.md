# One-point extensions detect labelled well-quasi-order in permutations

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r295.md) and [application review](../../../review/notes/r295-applications.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Application of the [directed-distance and pattern criterion](BINARY.md) to permutations. This argument does not assume that one-point extensions are wqo with a marked point.

## 1. Statement

A permutation is a finite set with two strict linear orders $X,Y$, for positions and values. An embedding preserves both orders, so it is an occurrence as a pattern. A permutation class $\mathcal C$ is closed under isomorphism and subpatterns. Write $\mathcal C^{+1}$ for the class of permutations from which deletion of at most one point leaves a member of $\mathcal C$. A quasi-order is **wqo** if every infinite sequence contains a forward comparable pair. We say **lwqo** if for every wqo $Q$, the permutations with arbitrary $Q$-labels are wqo by embeddings weakly increasing the labels.

**Theorem.** If $\mathcal C^{+1}$ is wqo, then $\mathcal C$ is lwqo, and so is $\mathcal C^{+1}$.

This is Conjecture 4.6 of Brignall and Vatter [BV]. The implication from lwqo of $\mathcal C$ to lwqo of $\mathcal C^{+1}$ is their Theorem 4.5: among permutations requiring one deletion, choose a point to delete, label each remaining point additionally by its side in each order relative to that point, and keep the deleted point's label as a separate factor. A comparison in this product of wqos extends to the original permutations.

We use the following specific criterion of [B, Sections 3–5]. For an ordered pair of distinct points let $\tau(x,y)$ be the two comparison signs, coded by distinct elements of a fixed finite field with involution, so $\tau(y,x)=\overline{\tau(x,y)}$. For instance use two distinct nontrivial orbits of conjugation in $\mathbb F_9$. The diagonal is zero. It suffices that both of the following hold.

* **(D)** For each finite palette and each fixed ordered table $F$ of field values on its pairs, there is a uniform bound on every finite directed distance for all colourings $a$ of all members of $\mathcal C$ in the digraphs
$$
 x\to y\quad\Longleftrightarrow\quad x\ne y\ \text{and}\ \tau(x,y)\ne F(a(x),a(y)).
$$
* **(E)** Some size $(m,r)$ of binary patterns is excluded. Such a pattern has $r$ consecutive layers each indexed by $[m]$, with all points distinct. Within each layer the type for increasing indices is constant. Between any two nonconsecutive layers the type from earlier to later is constant. From each layer to the next the type is a **nonconstant** function of the comparison of the indices (less, equal, greater).

In [B] these two hypotheses are first obtained from two named elements. The argument from them to lwqo does **not** use the named-elements hypothesis again. Here we prove the two hypotheses from ordinary wqo of one-point extensions. A single inserted point specifies cuts in both orders, but embeddings need not preserve that point. The first step handles this difficulty.

## 2. Two separated cuts

We can suppose $\mathcal C$ nonempty and proper. Indeed all permutations are not wqo: standardize the first $2t$ entries of $4,1,6,3,8,5,\dots$ for $t\ge3$. The inversion graph is a path, since peak $j$ in this list forms inversions precisely with valleys $j$ and $j+1$ when present. Replace each endpoint by an increasing pair of consecutive positions and values. The new inversion graph is a tree with two degree-three vertices at distance $2t-3$ and all other degrees smaller. An induced embedding must match those vertices and the unique path between them, forcing equal $t$. Pattern embeddings induce inversion-graph embeddings.

Fix an excluded permutation $\beta$ of length $b\ge1$. A cut in a linear order divides it into an initial and a final segment. The $b$-neighbourhood of the cut comprises up to $b$ points immediately on each side. A pair of cuts, one in each order, is **separated** if the two neighbourhoods are disjoint.

**Lemma 1.** If $\mathcal C^{+1}$ is wqo, the members of $\mathcal C$ equipped with two separated cuts are wqo by embeddings preserving the side of each cut.

Given such a permutation, insert at the two cuts a single block, an interval in both orders, inducing the pattern of the first $t$ entries of $\beta$. Take the least $t$ from $1$ to $b$ giving a permutation outside $\mathcal C$. This is possible since the block for $t=b$ contains $\beta$, and the result belongs to $\mathcal C^{+1}$ by deleting the last entry of the block in position order. Call the block the marker.

In any infinite sequence take an infinite forward embedding chain of the resulting **unmarked** extensions. This is possible by infinite Ramsey on comparable pairs and wqo. Choose successive embedding maps. Each composite from the first extension hits the marker of its target: otherwise the first extension belongs to $\mathcal C$ by heredity. Hence some fixed point of the first extension hits markers at two later stages. The composite between those two stages sends a marker point to a marker point.

No original point of that source can also enter the target marker. If one did, all points between it and the marker point in either source order would enter the target marker in that order. Since the marker has at most $b$ points, this would put the original point in both source cut neighbourhoods. Thus the original points map into original points, and their sides are preserved by comparison with the mapped marker point. This proves the lemma. $\square$

## 3. Long directed shortest paths

**Lemma 2.** Under the hypothesis of Lemma 1, (D) holds.

Suppose it fails for fixed palette and table. Take directed shortest paths of unbounded length. In their **time order**, the ordered type of two points is the forward table value except for consecutive times, when it differs. Record the colour and the actual type to the next point at each position, padding the last position. By centring arbitrarily long words and taking a diagonal limit we get a bi-infinite word whose every finite interval occurs. Each interval describes a member of $\mathcal C$ by heredity.

We may ensure that every occurring colour appears in every interval of some common length $R$. Indeed, among the nonempty closed shift-invariant sets of bi-infinite words with all factors realized, take a minimal one by compactness. Every orbit in it is dense. The translates of each occurring colour cylinder cover the set and hence have a finite subcover, giving bounded gaps. Fix any word in this set. In particular every ordered pair of occurring colours appears at nonconsecutive times, so the restricted table consists of genuine types.

### 3.1. Low cuts control time

We detail the additional time-order control needed beyond [G, Section 2]. Let $q$ be the number of occurring colours and $d$ the field rank of the restricted table. Put
$$
 L=2q^2(d+2),\qquad M=(L+1)(R+4).
$$
Partition the times in any finite interval into two sets $A,B$ and take the rank of the matrix of types from $A$ to $B$. The same rank is obtained in reverse by conjugate transpose.

At rank at most $d+1$ there are at most $L$ switches in the membership word. Indeed fix a direction of switch and the two colours. Take the left positions of all such switches in order as rows, and their respective successors as columns. Above the diagonal the entries are the common table entry, on the diagonal they are different from it. Subtracting the constant matrix makes the submatrix nonsingular triangular, so its order is at most $d+2$.

Call a run long if it has at least $R+4$ positions. At rank at most $d+1$, short runs cover at most $M$ positions. If there is a long $A$-run before a long $B$-run, not necessarily immediately, rank is at least $d+1$. If there is any $A$ after that $B$-run, rank is at least $d+2$. For the first assertion take base rows for all colours among the first $R$ positions of the $A$-run, and base columns for all colours inside the $B$-run excluding its first and last two positions. These give the table. Add the last row $u$ of that $A$-run and column $u+1$. Subtracting the base row of its colour gives zeros on base columns and a nonzero entry at $u+1$. For the second assertion add the row immediately after that $B$-run and the column of its last point. This column agrees with the base column of its colour on the old rows but differs on the new row, by reversal of a consecutive comparison. Reversing time conjugate-transposes the table, so at rank at most $d+1$ there can likewise be no $B$ before the long $A$-run.

Consequently at rank at most $d$ one side has at most $M$ positions. At rank at most $d+1$, if both sizes exceed $M$, there is exactly one long run on each side, one initial and the other terminal, and the intervening segment has length at most $M$. Indeed there must be a long run on each side. For the earlier and later such runs the preceding argument excludes opposite membership before the earlier and after the later. A second long run of either side is impossible by applying this to that run and a long run of the other side.

Consider any embedding $f$ of an interval of length $n$ into one of length $N$, numbering each from 1. The embedding need not preserve the colours or time. Pulling back a time prefix of the target gives rank at most $d+1$, since at most one consecutive pair crosses the prefix cut in the forward direction. Let $A_k$ consist of the source times of the first $k$ images in target time order. For
$$
 M+1\le k\le n-M-1
$$
each $A_k$ agrees with a source time prefix or suffix except for a middle uncertainty of at most $M$ positions, and the orientation is constant by nesting: every such $A_k$ contains just one of $1,n$. More explicitly, in the prefix case it contains times at most $k-M$ and excludes times greater than $k+M$, and in the suffix case the same holds in reversed numbering.

Two consequences follow, for $n$ sufficiently large.

1. Times at distance greater than $2M+3$ are mapped in a consistent time direction, possibly reversed. In the prefix case use $k$ the floor of their midpoint, and in the suffix case use that rule in reversed numbering. For times at distance greater than $E=10M+10$ their images are moreover nonconsecutive, by using an intermediate source time.
2. Call a time deep if it has more than $2M+2$ positions on each side. No deep time is among the first or the last $M+1$ images, using the cuts at $M+1$ and $n-M-1$. There is **no unused time** between the images of two deep times. Cutting immediately after such an unused time would give rank at most $d$ since there would be no consecutive cross pair among images, yet both sides would exceed $M$. Thus the images of any two deep times have time distance at most $n-1$.

### 3.2. The two orders along the path

Fix one coordinate order. The sign of the table in that order prescribes the comparison for every forward nonconsecutive pair. Any finite list of colours can be selected in time order with gaps at least two by recurrence, so the prescriptions for such lists must be transitive.

For this coordinate partition the colours into groups by tying $a,b$ when the forward signs for $(a,b)$ and $(b,a)$ agree. This means their far comparisons are governed by time, increasing or decreasing. Using the lists $a,b,a$ and $b,a,b$, that sign equals both diagonal signs. Ties are transitive by the lists $a,b,c$ and $c,b,a$. Distinct groups have fixed relative order independent of time: two untied colours have that property, and a third colour cannot separate two tied colours in a fixed order since those two can occur in either time order. The groups are therefore linearly ordered, each with a common time direction on nonconsecutive comparisons.

Even consecutive times in distinct groups obey the order of the groups. For a point in the lower group, take a far occurrence of its colour following it in this coordinate (use either end of the bi-infinite word according to the group's direction). This occurrence precedes the point of the higher group, proving the claim by transitivity.

For both coordinates there is a constant $B$ such that a source time with at least $B$ positions on each side must map into the same group under $f$. Here the groups in source and target use the common word, and no colour preservation is assumed. To prove this for one coordinate, number the groups in increasing order. Induct on $g$ that membership in a group numbered at least $g$ is preserved at depth at least $B_g$, starting with $B_1=0$. Set $B_{g+1}=B_g+E+R+2$. If a source point of group at least $g+1$ at the new depth maps to group $g$, choose points of group $g$ on both time sides, each more than $E$ away but still at depth at least $B_g$, by recurrence. Both precede the given point in the coordinate, so both images belong to group $g$ by induction. But their images are on opposite time sides of the given image and nonconsecutive to it, by Section 3.1. One must follow it in the coordinate, a contradiction. Lower target groups are excluded by induction. Apply also the argument in the reversed coordinate order for the upper bound. Take the common $B$ at least $2M+4$.

### 3.3. Cuts pinning the two ends

Put $H=4(b+2)(R+1)$ and fix $h>B+2H$. In an interval of length $n$ sufficiently large cut $X$ immediately after time $h$ in that order and $Y$ immediately after time $n-h$ in that order. Thin to an infinite sequence of lengths having the same two respective cut-point groups and with each next length $N$ satisfying $N-2h-2>n$.

In either coordinate, for the relevant time $T$, the cut neighbourhood is contained in the time window $[T-H,T+H]$. Indeed in each of $[T-H/2,T-2]$ and $[T+2,T+H/2]$ there are at least $b+1$ occurrences of the colour at $T$. They give points of the same group on both coordinate sides of the cut, with at least $b$ points shielding it on each side from other groups. Any same-group point outside the window is farther out than these shielding points on its side by the time direction. The two cuts are therefore separated.

For $X$ take a point of the cut-point colour in the earlier bracket $[h-H/2,h-2]$; for $Y$ take one of its cut-point colour in $[n-h+2,n-h+H/2]$. Both are deep and of depth at least $B$. In a cut-preserving embedding their groups are preserved. The image of the first has target time at most $h+1$, since a same-group point at time at least $h+2$ would be on the wrong side of that cut. Similarly the second has target time at least $N-h-1$. This contradicts Section 3.1, consequence 2, for every forward pair of our sequence. Lemma 1 now proves (D). $\square$

## 4. Patterns and alternating extreme layers

**Lemma 3.** Under the hypothesis of Lemma 1, (E) holds.

Suppose patterns exist with both parameters arbitrarily large. In each, take as a representative of every layer its point of index 1. Start at the layer with the $X$-least representative, and keep the longer side, including that layer and reading away from it. Reversing the sequence of layers still gives a pattern. Passing to a diagonal subsequence of the finite descriptors on each initial sequence of layers, we get a ray of layers numbered $0,1,\dots$, with layer 0 having the least representative in $X$. The representatives give two total orders on the layer numbers; this just uses the equality entry of the table for consecutive layers and the constant entry for other layers. We can also use arbitrary rational indices in each layer. Every finite selection is realized in $\mathcal C$, by replacing its indices by their order ranks in a sufficiently wide pattern with matching descriptors.

For each consecutive pair of layers, the two types at strict comparisons of indices must be distinct. Otherwise, by nonconstancy, in one coordinate the sign at equality would be opposite to the common sign at distinct indices. Two indices would give a cycle: if the off-diagonal comparisons are increasing and the diagonal decreasing, then $u_1<v_2<u_2<v_1<u_1$ in that order. The reverse is equally impossible. Thus a point in the next layer with index strictly between two indices in the current layer is **mixed** to those two points: its ordered types towards them are different.

Call an interval of layers **anchored** if its first representative is least or greatest in one coordinate among the representatives of that interval. Call it **doubly anchored** if also its last representative is least or greatest in the other coordinate. Keep a choice of the coordinate and sense of each anchor. The **skeleton** records just the ordered types between nonconsecutive layers, not the within-layer or consecutive-layer prescriptions.

### 4.1. Alignment of anchored strips

On a finite anchored interval of length at least four, choose $m=4b+8$ points in each layer as follows. In the first layer choose any $m$ distinct rational indices. In the anchoring coordinate cut the layer in half by a cut of the whole strip, calling the half on the extreme side the marked half. This is an end segment of the indices since within a layer each order is monotone. Choose the second layer's $m$ indices strictly between the two outermost indices of the marked half (its smallest and largest). At every further layer choose $m$ indices strictly between the smallest and largest of the preceding layer. Choose the initial cut in the gap between the two middle first-layer points in their coordinate, after all choices have been made.

The extreme side of that cut contains at most $2m$ points, all from the first two layers, because all later layers are homogeneous to the first in the prescribed direction. Its $b$-neighbourhood on **both** sides is confined to the first two layers: half the first layer lies on each side inside the span of that layer. In the doubly anchored case choose the other cut through the middle of the last layer in the other coordinate. The same statements hold at that end, so the cuts are separated. For a singly anchored interval we can choose the other cut anywhere with disjoint $b$-neighbourhood, provided the interval is long enough. Indeed at most $2b$ forbidden points each exclude at most $2b$ cut positions.

Consider an infinite sequence of such strips, either all with both anchors used or all with just the first used. Thin to fix the coordinate and sense of each used anchor, the cardinality of its extreme side, and which ranks on that side belong to its marked half. There are finitely many choices. Lemma 1 supplies a forward embedding preserving the cuts. Because each used extreme side has its size fixed, that side maps bijectively and in order. In particular the first marked half maps onto the corresponding marked half, and its two extreme indices map onto the two extreme indices as a set.

This forces **layer alignment**. All second-layer points are mixed to those two first-layer points. In the target no point in the unmarked part of the first layer is mixed to that pair, since it is outside their index interval. The marked part is occupied, and more distant layers are homogeneous to the pair. Thus the second layer maps onto the second layer by equal sizes. All third-layer points are mixed to a pair of the second layer. The unmarked first-layer points are uniform towards the whole second layer because their indices are outside its index range on one side. Hence the third layer maps onto the third. Thereafter at each step, the preceding layer is occupied and more distant layers are homogeneous, forcing the next layer onto the next. The first marked half and the matched layers suffice to ensure prefix agreement of the skeletons. We make no assertion about where the rest of the first layer goes.

It follows that:

1. Doubly anchored intervals have bounded lengths, say at most $L_0$. Otherwise take strictly increasing lengths. Alignment carries the last layer of the shorter strip to the corresponding layer of the longer, whereas the terminal marked half must go to the last layer of the longer, impossible.
2. There are only finitely many distinct infinite skeleton rays starting at a layer whose representative is extreme in one coordinate on its whole suffix. Otherwise take a converging sequence of distinct such rays, using the finite descriptors on each prefix, omitting the limit itself. Choose a subsequence whose first prefix lengths differing from the limit strictly increase and are large enough for the cut construction. The prefixes through those differences form a bad sequence for prefix agreement: every later one agrees with the limit up to the earlier one's first difference. This contradicts the singly anchored construction and Lemma 1.

### 4.2. A periodic tail gives a long directed distance

Starting at layer 0, we can recursively find strictly later starts which are extreme on their whole suffix, alternating the anchoring coordinate. Indeed, if $i$ is such a start, no $j>i+L_0$ can set a new minimum or maximum in the **other** coordinate relative to the interval $[i,j]$, by conclusion 1. Both extrema of the full suffix in that other coordinate are therefore attained among its first $L_0+1$ positions. At least one is strictly later than $i$, and is extreme on its own suffix.

By conclusion 2 two of these starts have identical skeleton rays. Thus on a tail the nonconsecutive types $H(i,j)$ satisfy
$$
 H(i+p,j+p)=H(i,j)\qquad(j\ge i+2)
$$
for a fixed $p>0$, which we may double to make it at least two. In each coordinate the representatives of the layers of any one phase modulo $p$ on that tail are monotone: every step of size $p$ has the same sign. So comparison with a fixed earlier representative stabilizes along that phase. Apply this to the first tail representative in each possible earlier phase and each later phase. Simultaneous translation and finiteness of the phase pairs now give a common $J\ge2$ and a table $F$ on the phases such that
$$
 H(i,j)=F(i\bmod p,j\bmod p)\qquad(j-i\ge J)
$$
throughout the tail.

Take arbitrarily long finite intervals of that tail, one point per layer. Choose the indices successively so that each consecutive type differs from the forward phase table. This is possible by nonconstancy, since after fixing one rational index all three comparisons are available. In the directed flip of (D) with these phases as colours, all successive forward arcs are present but no arc advances by $J$ or more layers. The finite directed distance from first to last therefore grows without bound, contrary to Lemma 2. This proves (E). $\square$

The criterion of [B] now proves lwqo of $\mathcal C$. The one-point extension argument of Section 1 completes the proof. $\square$

## References

* [BV] R. Brignall and V. Vatter, [Labelled well-quasi-order for permutation classes](https://escholarship.org/content/qt8579b1dq/qt8579b1dq.pdf?t=rjo23z#page=24), *Combinatorial Theory* **2**(3) (2022), #14, Theorem 4.5 and Conjecture 4.6; [preprint](https://arxiv.org/pdf/2103.08243v1#page=21).
* [B] [Two constants and labelled well-quasi-ordering for finite binary signatures](BINARY.md), companion proof, Sections 3–5.
* [G] [Two distinguished vertices suffice for labelled well-quasi-ordering of hereditary graph classes](PROOF.md), companion proof, Section 2 for the low-cut argument and Section 3 for the skeleton strategy.
