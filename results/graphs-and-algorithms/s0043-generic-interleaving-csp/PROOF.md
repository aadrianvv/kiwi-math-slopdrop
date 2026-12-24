# All first-order reducts of generic finite families of interleavings

**Theorem.** Let $m\ge1$ and $r_1,\ldots,r_m\ge1$ be fixed. On one countable set of rows take the homogeneous limit $D_{\mathbf r}$ of the following finite diagrams: on axis $t$, each row has $r_t$ increasing positions and all positions of different rows on that axis are disjoint. Their ambient total order is otherwise arbitrary, independently on every axis. The base signature names joint interleaving types of pairs of distinct rows. Every finite-signature parameter-free FO reduct $A$ of this limit has CSP in P or NP-complete. Its predicates may couple the axes and mix equality strata arbitrarily. The conclusion assumes neither names nor pp definitions of the pair types.

The named and nonavoidance inputs are [csp-interleaving-mixed.md](csp-interleaving-mixed.md), [csp-interleaving-nonavoid.md](csp-interleaving-nonavoid.md), [csp-interleaving-independent.md](csp-interleaving-independent.md), [csp-interleaving-independent-chart.md](csp-interleaving-independent-chart.md) with their stated dependencies. We give the remaining argument. Induct lexicographically on
$$\left(n,\ n-m\right),\qquad n=\sum_{t=1}^m r_t.$$
The case $n=1$ is temporal. The case with no avoidable pattern is covered by the corresponding nonavoidance and named proofs. Here a fixed old finite pattern is avoidable if on every finite sample an endomorphism of $A$ has image omitting it as an induced old diagram. Membership in NP throughout follows from the joint finite position orders and row identifications.

## 1. Canonical omission on the entire domain

Suppose a fixed pattern is avoidable. There is an endomorphism $e$ of $A$ omitting it on the whole domain, for which the old type of the image of an ordered pair is determined by its old type. Here is the finite canonization. In each axis take many ordered disjoint open intervals. For each simultaneous choice of an $r_t$-subset on every axis, place one row with positions in the chosen intervals; this is a finite diagram. Use one avoiding endomorphism on this entire set of rows. Colour the tuples of $2r_t$-subsets of intervals, one subset for each axis, by the vector of image pair types including equality for every ordered partition of each selected subset into two $r_t$-subsets, pairing those choices across all axes. The ordinary finite product Ramsey theorem yields homogeneous sublists with arbitrarily prescribed finite sizes. Equivalently, iterate ordinary Ramsey, choosing the initial sizes backwards to accommodate the finite vectors of colours on other coordinates.

In these sublists embed any required finite target, using disjoint interval choices for all positions of the target in each axis. The restriction of the endomorphism gives a map on this target (after old identification), still avoiding and canonical on pairs. Take targets containing every diagram through increasing sizes. One of finitely many pair tables recurs, so the full domain image diagram specified by that table on all pairs is legal on every finite subset, including its equality quotient. Embed it into the limit. This gives the desired $e$, preserving each predicate of $A$ because each finite labelled instance of preservation is witnessed by the finite construction and truth depends only on the old diagram.

The kernel of $e$ is old-invariant, so by the close-row argument it is universal or equality. A constant endomorphism makes the CSP trivial after empty and nullary tests. In the other case take a positive power of $e$ whose action on the finite set of pair types is idempotent (iterate beyond all tails at a common multiple of cycle lengths). It is still an injective endomorphism omitting the pattern, since its whole image lies inside the original image. Denote the resulting map again by $e$.

## 2. Reading a subset of the slots

Each individual output slot determines a strict total order on original rows via $e$. It is invariant under the old group by pair canonicity. Hence it reads a signed input slot: use the separated-box finite intersection argument and interpolation from the chart proofs with no pins. For two slots in the same output axis the comparison on two distinct rows is constant or reads their designated input slots, in the latter case necessarily belonging to a common input axis. This is exactly the internal-cut and nesting argument of the same proofs, now applied to the two order-valued maps on image positions. Within a single row the slot order is fixed.

Write $p$ for the map from output slots to the input slots just read, and $\epsilon_j$ for the signs. The same-slot comparisons for $e^2$ and $e$ agree. Since all slot signs can be varied independently on a separated pair, $p^2=p$ and $\epsilon_{p(j)}=+1$ for each slot $j$.

If fewer than $n$ slots are read, retain only those slots in the source and drop empty axes. The resulting structure on the same rows is the smaller generic family. Indeed any requested one-point extension in the retained orders can be realized by choosing its visible positions in the requested gaps, avoiding existing hidden positions, and then inserting its remaining positions in the intervening gaps on the same row. The omitted axes impose no constraints. On these rows define the same-signature template $A'$ by
$$ R^{A'}(\bar x)\iff R^A(e(\bar x)). $$
This is a parameter-free FO reduct of the smaller family: each output diagram is determined by the retained positions and equalities by the preceding comparison rules. The identity maps $A$ homomorphically to $A'$, and $e$ maps $A'$ to $A$. Thus the CSP is unchanged and the first induction parameter decreases.

## 3. Splitting into more independent axes

Suppose all slots are read. Then $p$ is the identity and all signs are positive. In each axis and for each $i<j$, either the image slots compare as originally, or **every** image $i$-position is before **every** image $j$-position. Indeed any nonconstant comparison must be the same comparison by the cut argument. In the constant case the reversed possibility is impossible by the within-row order and transitivity (take two different rows). Positions on the same row always compare in the prescribed way.

The preserved-comparison pairs form consecutive blocks. If slots $i<k$ are not separated, an image $k$-position can precede an image $i$-position, which by within-row order also prevents separation of $i,j$ and $j,k$ for every $i<j<k$. Conversely, if $i,j$ and $j,k$ both compare as originally, take three rows with the $k$ position of the first before the $j$ position of the second before the $i$ position of the third. Both comparisons are retained, ruling out uniform separation of $i,k$. This proves the block assertion. There must be a nontrivial split on some axis, since otherwise the entire old structure embeds via $e$, contradicting omission.

Give each block its own independent axis, retaining the order of slots inside the block. In the smaller-induction family (same $n$, larger $m$), define $A'$ by the old predicate tables evaluated on the diagrams obtained by concatenating each old axis's blocks in order. This is a parameter-free FO reduct by finite diagram determination. There are homomorphisms both ways:
* Map the original rows into the new generic family preserving every within-block comparison. Such an embedding of the restricted countable diagram exists by finite extension. The concatenated image types are exactly the types under $e$, so every original atom is preserved.
* Map the new rows to the old family realizing the concatenated diagram on every axis. That countable diagram is legal on every finite subset, so it embeds. The resulting map preserves every $A'$-atom by definition.

The second induction parameter decreases. This handles all avoidance cases and completes the proof. $\square$

The theorem is for the disjoint-position ages specified here, not domains of all tuples permitting unrelated rows to share positions, and not general primitive NIP structures.

See the [comparison with prior work](csp-interleaving-priority.md) for ordinary interval structures and products of orders.
