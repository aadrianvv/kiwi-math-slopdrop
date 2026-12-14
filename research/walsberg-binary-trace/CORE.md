# From binary NIP to a model-complete core over the order

Research draft. Proposed proof, pending independent review.

## 1. Statement

[Bodirsky, Bodor and Marimon (BBM), *Taking model-complete cores*, Question 6.3, p.46](https://arxiv.org/pdf/2512.21278v2#page=46) ask:

> Is every binary finitely homogeneous NIP structure interdefinable with a structure in $\mathrm{MI}((\mathbb Q;<))$?

Here $\mathrm{MI}$ means model-complete cores of structures first-order interpretable in the indicated structure. We propose an affirmative answer.

**Theorem.** Let $M$ be a countable homogeneous structure in a finite relational signature of arity at most two, with NIP theory. Expand or replace its relations by all the one- and two-orbits, obtaining $M^\circ$. Then $M^\circ$ is the model-complete core, up to isomorphism, of a structure first-order interpretable without parameters in $(\mathbb Q;<)$. No quotient is needed in the interpretation.

**Corollary.** Such an $M$ has a homogeneous Ramsey expansion in a finite binary relational signature, still NIP and with age given by forbidden induced substructures of size at most three.

The corollary uses Mottet–Pinsker. In particular it addresses the Ramsey expansion question in this class, not over all finitely bounded homogeneous structures. Nor do we assert the bound three for the original signature.

### Scope and dependencies

Interdefinability here is immediate from homogeneity. This is stronger than a trace coding, in which nothing is demanded off the chosen image. It is not an interpretation of $M$ itself: compare the generic permutation in [BBM, Corollary 4.40](https://arxiv.org/pdf/2512.21278v2#page=40). The stable case is already covered by [BBM, Theorem 5.17](https://arxiv.org/pdf/2512.21278v2#page=45); see also their examples and Theorem 6.1. We assume that **the given NIP structure** is binary finitely homogeneous, not merely a first-order reduct of a possibly IP binary finitely bounded homogeneous Ramsey structure as in the more general Question 6.2.

We rely on the proofs in **[T]**, [*Trace coding binary homogeneous NIP structures by one dense order*](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/273d22fd1c055402d05cf2b07d65610cb8034d02/research/walsberg-binary-trace/PROOF.md). This is a proposed dependency, not an assumption that the trace theorem has been independently established. We need [T] §§2–7 and the independent-pair recursion in §8, **not** just its trace conclusion. Here **S** denotes Simon, [*NIP $\omega$-categorical structures: the rank 1 case*, v5](https://arxiv.org/pdf/1807.07102v5), and **OS** denotes Onshuus–Simon, [*Dependent finitely homogeneous rosy structures*](https://arxiv.org/pdf/2107.02727). For the corollary we use **MP**, Mottet–Pinsker, [*Cores over Ramsey structures*](https://arxiv.org/pdf/2004.05936).

### The extra problem

Suppose we have assigned order codes to elements of $M$. Take all rational tuples with a unary order pattern used by the codes and put a binary label on a pair whenever its joint order pattern is used for that label. This is an interpretation in the dense order. But a finite set of such tuples can contain many **missing** pair labels. It need not be an order copy of any diagram of codes. To get the theorem we must simultaneously realize all labels present, not just recover each label when the whole diagram comes from $M$.

We use frames indexed by algebraic closures. Each frame has a tuple of **real** witnesses of its own; the auxiliary witnesses at smaller closures are not built into this tuple. All prescriptions for independent pairs can be consolidated into a common system of orders. For realization we need both the order comparisons and the possibility of avoiding unintended rank loss. This combination also proves the finiteness of the support diagrams used in the codes.

## 2. Rank and open conditions

We work in a sufficiently saturated extension of $M$ with imaginaries, using $\operatorname{acl}$ in that sense. A *support* is a finitely generated algebraically closed set, i.e. $\operatorname{acl}(c)$ for a finite tuple, possibly imaginary. Its rank is the rank of a finite generating tuple. Naming a support for rank purposes means naming such a generator. The least support is $0=\operatorname{acl}(\varnothing)$. Write $A\vee B=\operatorname{acl}(AB)$.

Here are the facts used from [T] §§2–3:

* Finite thorn rank $r$ is additive, with rank zero meaning algebraic. Independence $a\perp_c b$ means no rank loss on adding $b$ to $c$. It has extension, symmetry and transitivity, and independent sides have algebraic closures over the base intersecting just in the algebraic closure of the base.
* Any two supports are independent over their intersection, itself a support, and
  $$
  r(A)+r(B)=r(A\cap B)+r(A\vee B).
  $$
  See OS Theorem 4.1(1) and the passage to imaginaries in [T] §2.
* A **glued family** consists of parameter-indexed minimal linear or circular orders, with distinct members independent or in definable reversing bijection, as in S Theorem 6.5. Minimality is over the index and the fixed parameters of the family; for circles use S Definition 4.3. Reverse partners are identified when comparing positions (unique partner and identification, as in [T] §2). Work with definable cuts, including points. The cuts in a given order algebraic over a fixed finite tuple containing its index and parameters form a finite set. Both positions and order comparisons are transported under elementary maps. When convenient a position carries its order index.
* In finitely many such orders, over a finite tuple $P$ containing their indices and the family parameters, the joint type of any list of distinct nonalgebraic positions in each order is dense in its arrangement: the region specified by their order pattern and the cuts algebraic over $P$. See [T] §3, based on S Corollaries 3.14 and 4.14. In particular the **cut lemma** there says, for a family over the empty set, that if
  $$
  a\perp_C b,\qquad e\in\operatorname{acl}(Ca),\qquad
  z\in\operatorname{acl}(Cab)\setminus\operatorname{acl}(Ca)
  $$
  and $z$ is a cut in the order indexed by $e$, then $e\in\operatorname{acl}(C)$ and $z\in\operatorname{acl}(Cb)$. The same holds with fixed parameters included throughout. The joint-cut consequence is that for an order with index in the base, any cut over the base and a finite list of parameters, in algebraic closure, already belongs to the algebraic closure over the base of a single list entry (or to the base closure alone).

All uses of order positions have finitely many sorts at a time, as in [T] §3. The sort of a code for a cut may depend on the formula used. We identify equal cuts by the order; for each needed list of parameter sorts one can fix finitely many formulas by taking representatives of the finitely many parameter types and their finite sets of algebraic cuts. In a line, or a circle pointed by a named element, such a list sorts canonically: each algebraic cut over the parameters is then definable over them.

**Open avoidance.** Let $a$ be a finite tuple with finitely many specified positions in $\operatorname{acl}(Pa)$, in a glued family with all relevant indices named in $P$. Suppose these positions are outside $\operatorname{acl}(P)$, distinct within each order after removing repetitions. Prescribe open intervals for them compatible with their arrangement over $P$; more precisely, the intervals contain a tuple of the same order pattern in the prescribed pieces. For any additional finite $Q$ one can realize the same type of tuple and specified positions over $P$, with positions in those intervals and
$$
r(a/PQ)=r(a/P)
$$
for the new realization.

To prove this, we may name the finitely many cuts algebraic over $P$ in these orders (they can be named individually; if a circle has none it stays circular). This does not affect rank. Use induction on $r(a/P)$, the zero case being immediate. By density first realize the type with the positions inside the requested open intervals, without imposing the rank condition. Choose
$$
u\in\operatorname{acl}(Pa),\qquad r(u/P)=r(a/P)-1
$$
by [T] §2. List **all** the cuts in $\operatorname{acl}(Pu)\setminus\operatorname{acl}(P)$ in these orders. They include every specified position that is algebraic over $Pu$.

Take small open neighborhoods of the listed cuts and of the remaining specified positions, retaining all strict comparisons and keeping the specified ones in their requested intervals. Apply the induction hypothesis to $u$ and the listed cuts. We obtain a conjugate $u'$ with the cuts in their neighborhoods and full rank over $PQ$. Transport the whole type to this new lower tuple. If some specified positions remain, they are nonalgebraic over $Pu'$ and their arrangement still allows the desired neighborhoods. Density over $Pu'$ gives infinitely many choices of the decorated last tuple in those neighborhoods. Only finitely many in its sorts are algebraic over $Pu'Q$, by $\omega$-categoricity. Thus we can retain the last unit of rank over $Pu'Q$. If no specified positions remain, use rank extension for that unit. As $u'$ and the decorations are algebraic over $P$ and the new tuple, additivity finishes the induction.

## 3. A common system for comparisons

We require one empty-set family of orders, not a separate unrelated coordinate system for each algebraic intersection. First record a consequence of the construction of S Theorem 6.5.

**Simultaneous gluing.** Given finitely many definable families of minimal orders with any fixed finite parameters, include all their conjugates, treating the parameters as part of the indices. There is a single glued family $(U_f)$ over the empty set receiving these orders. The map of each order is definable over its parameters and index, takes points to points, and extends to definable cuts. A line maps increasingly with image dense in a convex part, possibly a linearly traversed arc of a circle. A circle maps cyclically into a circle. The target index is definable over the source parameters and index.

Here and henceforth the index of a particular order includes any tag needed to distinguish families. For lines apply [S, Theorem 6.5 and its proof, pp.59–70](https://arxiv.org/pdf/1807.07102v5#page=59) to the tagged union; the index sort is ranked by the ambient finite rank. We use the actual construction. Its map on points is $(a,t)\mapsto [a,t]_\sim$ (S pp.59–61, Lemma 6.6 and the observations following). The thickened order there contains the original densely, by its embedding back into the cuts of the original order extending the identity; the thickened order is convex in its target (S p.69). In particular the maps and target indices are definable over the indices. Intertwining on identical open subintervals identifies corresponding points by the definition of $\sim$.

For a minimal circular order $V$ over its index $e$, include as input to that **same** gluing all its linear open pieces on splitting at the cuts in $\operatorname{acl}(em)$, with $m$ ranging over points of $V$. There is at least the cut $m$, and these pieces are minimal over $em$ by the splitting in [T] §3. On overlaps the point maps agree by using small common open intervals. Every finite subset of $V$ lies together in one such piece, with any desired cyclic start: the cuts in $\operatorname{acl}(em)$ can all be placed in a single chosen gap of the finite set by density over $e$, since none are algebraic over $e$ by circular weak transitivity (S §4). Here we move $m$ with its cuts, without fixing the finite set. Thus we get a well-defined injection with one target index. That target cannot be linear since a pair can occur in either linear order. Cyclic order is preserved. This gives a definable map over $e$ by taking the union of the piece maps. Between two distinct image points the image is dense on the intervening arc: use a piece containing the two points in the corresponding order. This proves the assertion for circles.

For cuts, extend by the two sides of the cut inside the image interval, or work locally in the circular case. Density makes this unambiguous and definable, and distinct positions stay distinct. For a line mapping to a circular target one can read the original linear comparison using the cut where the traversal starts, definable over the same parameters. Indeed every nonempty proper open interval between image points in the linear traversal is filled densely, and the left end of the resulting directed arc is the initial cut. Even when both ends coincide as circular positions the start is determined: use any interior image point as origin and take the infimum, in the order so opened, of the images strictly before it. This description is independent of that interior point.

### The comparison lemma

Fix a finite list of possible sorts and types of base generators $c$. There exists a **single** glued family $(U_f)$ over $\varnothing$ and for each such base a type of finite **real** tuple $t=t(c)$ over $c$, with $c\in\operatorname{dcl}(t)$, with the following property. Let $I=\operatorname{acl}(c)$. For single real elements $x,y$ with
$$
x\perp_c y,\qquad t\perp_c xy,
\tag{1}
$$
the joint type of $x,y$ over $c$ is determined by:

1. the type of $t$ with each of $x,y$ separately (with the specified definition of $c$);
2. in each $U_f$ with $f\in I$, the mutual order comparisons of the cuts in $\operatorname{acl}(tx)$ and those in $\operatorname{acl}(ty)$.

Include in $\operatorname{dcl}(t)$ all the indices $f\in I$ of this family, in a fixed enumeration, and a point in each of their circular orders. Thus the cut lists on the two sides can be individually sorted, using the named points to open circles. The meaning of determination is that two configurations satisfying (1) with the same indicated data have the same joint type of $c,x,y$, matching the indicated base. Equivalently one can first align $t$ and compare instances with $t$ fixed.

**Proof.** We explain the use of the recursion of [T], since the conclusion about *one* system of positions and *real* witnesses does not follow formally from a trace theorem.

Run [T] §§4–8 on the independent-pair problem for single real entries over $c$. First gather the shared data of this finite recursion. At a node with base $C$ the two arguments are a tuple $v\in\operatorname{acl}(Cy)$ on the descending side and $x$ on the other. The choices of orbit, the rank-one last step and its decoration families are fixed on finitely many types. The order families of that step are over $C$. The visible indices are in $\operatorname{acl}(C)$; include **all** of them for these choices, and the shared points opening visible circles, in the next base. The zero-dimensional step needs no new comparisons. As in [T] §6 the next descending argument is algebraic over the new base and $v$, and its rank drops by one. The local cuts, decorations and transported class labels that depend on $v$ are **not** shared parameters. At rank zero include the finite algebraic lists used in [T] §8 among the shared data.

Thus one can select a finite tuple $F$ of shared data for the whole tree, including $c$. Indeed choose the parameters at each node over its current base, without naming either test entry; keep all finitely many branches for the unary choices. The construction is on orbit representatives, with finite depth by rank. The auxiliary parameters of the linear quasi-orders in the proof of [T] §4 need not be selected for each test: that lemma concludes with an orbit of decorations algebraic over the descending data. If $F\perp_c xy$, every extra shared tuple along a branch is independent over its preceding base from the two arguments, by transitivity and algebraicity. In particular the last-step coordinates that were nonalgebraic over the lower tuple at a node stay nonalgebraic there after naming the shared points. The independence and rank hypotheses for the descent therefore hold at every node.

Use simultaneous gluing on all the order families from these finitely many recursions and their conjugates, including the bases as parts of the indices. This fixes $(U_f)$ **after** the finite recursions have been specified, without restarting them. Take $t$ real, carrying $F$ and the extra index and pointing data in the statement by definable projections. This just uses real representatives for finitely many imaginaries. We may always select a realization of this tuple type independent over $c$ from any previously specified data, by rank extension.

Now fix $t$. Given a second pair as in the assertion, transport every unary choice on each side by an elementary map over $t$ taking the corresponding old entry to the new one. By the descent in [T] it suffices that all visible comparisons be preserved under these two maps. More explicitly, at positive order dimension [T] §6 requires the comparisons of visible positions with the cuts furnished by $x$, and the type of the lower tuple with $x$ over the enlarged base, handled by the next node. At zero order dimension [T] §7 requires just the latter. At rank zero the algebraic lists are named. Thus no arbitrary choices of decorations must be coordinated *between* the two unary maps beyond these comparisons.

Each visible comparison is in an order whose parameters and index are named in $F$. Its images have index $f\in\operatorname{dcl}(F)$, and the two image positions are in $\operatorname{acl}(ty)$ and $\operatorname{acl}(tx)$ respectively. If either is algebraic over $t$, the comparison is preserved by the unary maps: for $f\in I$ use the named points and sorting, and in *all* cases we may, when forming $t$, name the images of the points opening the visible circles as well as the starts of the traversals of lines in circular targets. These latter cuts and points are already definable over $F$. Hence the circular target of every used comparison has a distinguished cut definable over $t$, even if $f\notin I$. Every cut of such an order algebraic over $t$ is fixed by sorting.

If a position is not algebraic over $t$, apply the cut lemma over $c$ to $t$ and the corresponding entry, using (1). It forces $f\in I$. In particular whenever comparisons are not already covered by the unary maps, they are covered by item 2, and the sorted lists there are carried correctly by those maps. The initial cut, if needed for a line in a circle, is fixed as just explained. This proves the comparison lemma.


## 4. Finite support diagrams

**Independence lemma.** For finite tuples $a,b,d$ over a finite $c$, pairwise independence over $c$ implies joint independence over $c$.

First let the three tuples be real. Take a comparison tuple $t$ from §3 for the type of $c$, independent over $c$ of $abd$. This is one tuple for the comparisons of **all individual entries**. In particular the tuples are pairwise independent over $t$. In the finitely many orders for $f\in\operatorname{acl}(c)$, list all positions in $\operatorname{acl}(td)$ outside $\operatorname{acl}(t)$. None coincides with a position over $ta$ or over $tb$, by pairwise independence. Choose small open neighborhoods retaining their arrangement and their strict comparisons to those two lists and the base cuts. By open avoidance take $d'$ of the same type over $t$, with the listed positions moved along with it into these neighborhoods and with
$$
r(d'/tab)=r(d/t)=r(d/c).
$$
The positions in each list are aligned under the unary maps over $t$, using the named indices and pointing data. Thus the comparisons of §3 between individual entries in $d$ and in $a$ or $b$ are all preserved; the old pairs satisfy (1), and so do the new ones by the rank equality. We get all the same cross pair types. The whole real tuples $tabd'$ and $tabd$ have the same type by binary quantifier elimination. In particular $r(d/tab)=r(d/c)$, as required. Notice that we have used binary quantifier elimination on **real** tuples including $t$, not on an expansion by imaginary constants.

For imaginary tuples take real representatives, choosing each independently over $c$ and its represented tuple from all the original tuples and the earlier choices. Pairwise independence is retained by additivity: for each pair the conditional ranks of the two lifts are simply added to the rank of the original pair over $c$. Joint independence of the lifts implies it for their definable images. This proves the lemma.

**Finiteness.** A support $D$ of rank $h$ has at most $2^h$ subsupports, including itself. For $h>0$ take a coatom $A<D$ of rank $h-1$, using the intermediate ranks of [T] §2. If $X\le D$ is not contained in $A$, then $X\vee A=D$ and
$$
r(X)=r(X\cap A)+1.
$$
Two distinct such $X,Y$ with $X\cap A=Y\cap A=J$ would intersect each other in exactly $J$ by this rank formula. Then $X,Y,A$ are pairwise independent over $J$ by modularity, hence jointly independent by the lemma. This contradicts $X\subseteq Y\vee A$. Intersection with $A$ is therefore injective on the outside part, and induction proves the bound. Here subsupports always mean finitely generated closed subsets. Any closed subset of a finite-rank support is in fact finitely generated, by choosing a finite tuple of largest rank in it.

For the rest of the proof take **all** supports $D\le\operatorname{acl}(a)$ for any real $a\in M$. There are only finitely many orbits of these supports, by finiteness and the finitely many orbits on the home sort. For each support choose one generator $c_D$ from a fixed finite list of tuple types, by transporting generators of representatives. Apply the comparison lemma simultaneously to this list, and fix its family $(U_f)$ for the sequel. This is a fresh application of that lemma: the proof of finiteness did not require any uniform list of supports.

## 5. Frames and owners

For every support $D$ just selected choose a real tuple $t_D$ as in §3 for $c_D$, also including an enumeration of all real elements algebraic over $c_D$. These elements are in $M$, and their number is uniformly bounded. This last addition, algebraic over $c_D$, causes no independence problem. Make the choices successively, independently over $D$ from $M$ and all other choices: at each stage use extension over $D$ with $M$ and all earlier tuples as extra data. Equivalently for every finite selection the private increments $r(t_D/D)$ add freely over $M$. In particular each tuple is independent over its own support from $M$ and the other tuples. These choices can be made in an elementary extension. The entries and projections of $t_D$ have bounded finite lists of sorts and defining recipes.

Call $t_D$ a **frame**. The term does **not** include all frames at smaller supports. The *record* at $D$ will include information about the whole finite array $(t_J:J\le D)$. This distinction ensures that for incomparable $D,E$, with $I=D\cap E$,
$$
t_D\perp_I t_E,\qquad t_I\perp_I t_Dt_E.
\tag{2}
$$
Indeed $D,E$ are independent over $I$, and all private increments add independently. The supports themselves are recovered by $D=\operatorname{acl}(c_D)$ with $c_D$ definable from $t_D$. For later use, if $H$ is the join of the strict subsupports of $D$ (empty join $0$), then
$$
r(t_D/(t_J:J<D))=r(t_D/H).
\tag{3}
$$
The smaller frames contain generators of $H$, and over these generators their private increments do not reduce rank. The same argument applies to any finite subarray, whatever the relative order in which the original choices were made.

The index and cut lists in the records are as follows.

* An order $U_f$ used at $D$ has $f\in D$. The owner of its index is $K=\operatorname{acl}(f)\le D$. We take one orientation from each reversing pair, using a choice made at $K$. Both indices have the same owner. The chosen indices are named by ordered slots at $K$ and recognizable at $D$ by the projections in $t_D$. In a circle we linearize starting at the distinguished point given by $t_K$, with this point first. This is the common convention for that index, not necessarily the pointing chosen in a different frame.
* At $D$ list, for every such index, **all** positions of $U_f$ algebraic over $t_D$. We can identify these by formulas on $t_D$ alone, since the index and a pointing in that frame are definable from it. The frame's own pointing can be used for enumerating slots, even when the convention for *comparing* them is the one at $K$.
* If a listed position $z$ belongs to $D$, give it owner $J=\operatorname{acl}(f,z)\le D$. It occurs in the list at $J$. Otherwise its owner is the frame at $D$ itself; it is called private. A private position is not in the list of any other frame: if it were, it would belong to $\operatorname{acl}(t_D)\cap\operatorname{acl}(M,(t_E:E\ne D))=D$. At its owner each position has a unique slot within that order, omitting repetitions.

We use identification of reverse partners throughout, including on definable cuts. The index slots, orientations of partners and correspondence of repeated positions are determined by finite information about the arrays and their chosen enumerations.

We record two properties behind this ownership rule.

**First**, if a position has owner $D$ and the order index has owner $K<D$, the position is outside the algebraic closure of the strict lower frames. For a private position this follows by independence. For a genuine position $z\in D$, we have $D=\operatorname{acl}(f,z)$. By (3) and independence, the intersection of $D$ with the closure of the strict lower frames is $H$. If $H<D$, it contains $f$ and cannot contain $z$. Suppose $H=D$ instead. Choose a maximal proper subsupport $A$ of $D$ containing $K$ and another proper subsupport $B$ not contained in $A$. Thus $A\vee B=D$. Take a generator of $A\cap B$ as base. The cut lemma applied to generators of $A,B$ shows that either $z\in A$, or $f\in A\cap B$ and $z\in B$. Either alternative contradicts $D=\operatorname{acl}(f,z)$.

**Second**, in such an order $U_f$ with $K<D$, every position algebraic over the strict lower frames is already in one of their lists for this order. By the joint-cut consequence over $f$, it suffices to look at $\operatorname{acl}(f,t_J)$ for $J<D$. If $K\le J$ this is clear. Otherwise $K$ and $t_J$ are independent over $K\cap J$ by modularity and the private choice of $t_J$. As $f\notin K\cap J$, the cut lemma implies that any such position is already in $K$. It is then in the lower list at $K$. This argument is why one cannot simply ignore lower frames not carrying the order index.

If the index itself has owner $D$, no lower list uses this index. All positions of the list at $D$ for that index are owned at $D$.

## 6. Codes and the interpreted structure

Give distinct actual supports distinct rational identifiers. In each of the countably many order lists taken together for a single chosen index $f$, use one increasing assignment of distinct rational values to distinct positions, in the comparison convention at $K$. The countable union of the lists for that order admits such an assignment. The values in different orders have no comparison requirements.

A record at $D$ contains the following finite data:

* its identifier and the shaped array of all $J\le D$, with their identifiers, inclusion, the positions of their records in the array, and the recipes for the projections in their frames;
* the full parameter-free type of the real array $(t_J:J\le D)$, using the indicated enumerations, and the slots for indices, orientations, pointings, positions and ownership described in §5;
* all the rational position values from those lists, and the full records at all $J<D$.

The recursive convention means the record includes, verbatim and in a fixed enumeration chosen at $D$, each strict lower record. Finite redundancy is harmless. All discrete information besides the rational slots is from finite alphabets, by §§2–5 and $\omega$-categoricity. In particular there is a uniform bound on the size of the records including the recursion.

The code of $a\in M$ is the record at $\operatorname{acl}(a)$ with the slot specifying $a$ in the enumeration of its real elements. Use fixed-length rational vectors, encoding finite data by equality patterns in dedicated positions (padding as necessary). A record key means its complete discrete data and numerical slots, recursively including the lower ones; it does not include the extra marking of $a$. One can implement the finite tags by a fixed scheme shared by all codes, so equality of keys and lookup of slots are tests on order and equality patterns. If using extra rationals to represent a discrete tag, only its decoded value matters in a key. In true codes equal supports have identical keys and conversely, by the identifiers. In particular the coding is injective.

Use the finite signature of $M^\circ$ with one symbol for each unary and binary orbit, including the diagonal orbits. Form a structure $T$ on the union of the parameter-free dense-order orbits of the codes in $\mathbb Q^m$, $m$ the fixed length. For each unary and binary relation take the union of dense-order orbits of actual coded instances. There are only finitely many patterns in each arity, so $T$ is first-order interpretable in the dense order. The coding gives a homomorphism $M^\circ\to T$. At this point we do not use any assertion of coherence of arbitrary tuples of elements of $T$.

## 7. Realizing incomplete diagrams

Take a finite set of elements of $T$, read all their records, and identify occurrences of records exactly by equality of keys. A key will now be called a *node*. Every node has a prescribed set of lower nodes, ranks and slots. This lower set with the node itself is an exact copy of an actual finite support diagram, since it occurs inside one code, and it is the same at every occurrence by the recursive key. The order on nodes so defined is transitive, with strictly increasing rank at strict inclusions. Use $D,E,J,\ldots$ for nodes, referring to actual supports in source instances when discussing their prescribed types.

Call two nodes *linked* when they occur in one code, or occur in the two codes of a pair carrying a relation of $T$. This includes all comparable pairs. For every such occurrence there is an actual instance matching the entire one- or two-code order pattern. In particular, in the union of those downward diagrams the identifications by keys are exactly equality of supports in the actual instance. For linked nodes there is a common lower node for their actual intersection, and **every** pair of their lower nodes is linked. One must not assume that unrelated diagrams have principal intersections, or that the same two naked identifiers in unrelated diagrams stand for the same support. Keys include their full downward data.

Here are the finite order requirements for the construction. For each formal order index, identified by its owner node $K$ and its slot there, use all the indicated occurrences of that order. A formal position in this order is identified by owner node and owner slot. Equal formal positions carry equal rational values because this information is in the owner's key. Order these formal positions by their rational values, breaking ties between distinct formal positions arbitrarily but consistently. There is **no** such tie within any linked instance: equal rational values there in the same order exactly record equality of actual positions, which have the same owner and slot. The pointing at $K$ is first in a linearized circle (strictly before any different position, as each occurrence contains the lower record at $K$). Thus each formal order has a complete finite list, compatible with every linked prescription. We need to preserve this list, not actual rational numbers. Orders belonging to unrelated keys need not represent distinct orders in the model; we never identify their formal lists on this account.

We realize one real frame per node in increasing rank, preserving:

* the prescribed type of every individual downward array of realized frames;
* for every linked instance among realized nodes, the actual joint type of their two frames;
* the chosen finite order lists on all positions already placed.

In the second requirement we mean **every** source instance witnessing the pattern; the proof will show that possible witnesses give the same needed pair types. We do not require the type of any unlinked pair. For the third requirement, an order is placed at its index owner and positions at their owners. Projections onto orders and positions for repeated slots are read from the real frames via their defining recipes.

### Attaching one frame

Consider a new node $D$. Its strict lower frames already have the correct joint type: every pair among them occurs in the record at $D$ and has been preserved, so use binary quantifier elimination on the real array. Consequently its prescribed extension by $t_D$ is possible. Let $P$ be the tuple of strict lower frames. In any copy of this prescribed extension, the rank of $t_D$ over $P$ is $r(t_D/H)$ by (3), interpreting $H$ by the lower generators. We choose the extension keeping
$$
r(t_D/\text{all earlier frames})=r(t_D/P)
\tag{4}
$$
and inserting the new positions in the required order lists.

Indeed, in each order with index owner strictly below $D$, the positions to be inserted at $D$ are nonalgebraic over $P$ by the first property in §5, and **all** algebraic cuts over $P$ in this order are in the lower lists by the second. The index itself and, for a circle, its pointing at the owner are definable over $P$. Each new slot therefore can be placed in a small open interval as prescribed by the full finite list relative to the already placed slots. Use disjoint intervals in the proper order within each order, respecting any named pointing. This is possible even with other earlier nodes present: the order on already placed formal positions in that list is correct, and strict placements are available by density. The required arrangement over $P$ is unchanged, since comparisons to all algebraic cuts over $P$ and comparisons within the new slots are the prescribed ones. Distinct orders in this step, after reversal identifications, are independent, as witnessed by the actual downward diagram and the complete type of its lower frames. Apply open avoidance to the extension tuple $t_D$ over $P$, with all earlier frames as the extra parameters. This gives (4) simultaneously with the placements. Repeated positions from lower nodes are fixed by the downward type.

For any index first owned at $D$, just take the order and positions supplied by the chosen extension. For this formal index nothing has previously been placed; within the frame the order pattern is already correct. This also covers the initial step. We do not have to prevent accidental coincidences of indices from **unlinked** diagrams. All lists in which a new position must be inserted at this step occur together in the downward diagram of $D$, and each of these formal lists separately has the right order on all its previously placed slots.

### Checking the cross types

It remains to show that this choice works for every earlier linked node $E$ incomparable with $D$. Fix any actual source instance witnessing the linkage, with intersection node $I$. The already constructed tuple $(P,t_E)$ has its joint type in that instance by the previous steps and binary quantifier elimination, since $E$ is linked to each strict lower node of $D$. We identify $I$ in the target by $c_I$ from the common lower frame $t_I$. Similarly $H$ is generated by the strict lower support generators read from $P$, so $I\le H$.

In the source, $H$ and $(t_E,t_I)$ are independent over $I$: the genuine supports $H,E$ intersect in $I$ and the witness increments add freely. Also $t_I\perp_I t_E$. Both statements transfer by the type of $(P,t_E)$. By (3)–(4) the new $t_D$ is independent over $H$ from $(P,t_E)$. Transitivity now gives
$$
t_D\perp_I (t_E,t_I),\qquad t_I\perp_I t_Dt_E.
$$
Thus (2) holds in both configurations. We did not assume that previously placed arbitrary supports were free from one another.

For a real entry $x$ of $t_D$ and $y$ of $t_E$, we have the unary data over $t_I$ prescribed in the comparison lemma, by comparability. In any $U_f$ with $f\in I$, every cut over $t_I x$ belongs to the list of $t_I$ or the list of $t_D$. In fact by the joint-cut consequence over $f$ it is in the algebraic closure of $f,t_I$ or of $f,x$, and $f\in D$. Likewise the cuts on the other side are in the lists at $I,E$. Their individual identifications are correct by the types of $(t_I,t_D)$ and $(t_I,t_E)$: the lists over $t_I x$ and $t_I y$ are canonically sorted with the pointing in $t_I$ when needed. Their mutual comparisons now agree because we have preserved the full formal order list for this index. That list uses the pointing at its owner, possibly different from the one at $I$, but records cyclic order and the positions of both pointings. Reverse partners are read in the indicated orientation.

The comparison lemma gives the actual pair type of $x,y$, as required. Applying this to every pair of entries proves the claim for $t_D,t_E$ by binary quantifier elimination. The choice in (4) was made without privileging any such $E$ or any linkage witness, so all the requirements hold at once. This completes the construction by induction.

Assign now to each code the marked real element from its top frame. For elements of the chosen finite set of $T$ this respects every relation required by $T$, including unary labels and diagonal labels, by the preserved types for linked nodes. In particular the construction handles two codes marking different elements of one support. No condition has been imposed where $T$ supplies no label.

## 8. The core and the expansion

Every finite substructure of $T$ thus maps homomorphically into a model of $\operatorname{Th}(M^\circ)$. By compactness and $\omega$-categoricity, $T$ itself maps to $M^\circ$: impose its countable positive diagram with constants and take a countable model. In the other direction we have the coding homomorphism. Every endomorphism of $M^\circ$ is elementary since it preserves all unary and pair orbits, including disequalities by their orbits, and the original structure has binary quantifier elimination. Thus $M^\circ$ is the model-complete core of $T$ up to isomorphism. Finite structures, if included, can also be handled directly by equality-pattern tags and a homomorphism back onto the finite labelled structure.

For the corollary, on the same domain as $T$ take $B$ naming the complete unary and binary dense-order patterns of the code vectors. The structure $T$ is a first-order reduct of $B$. The latter is homogeneous, since a partial isomorphism of vectors induces a partial isomorphism on their ordered coordinates. It is NIP by interpretation. Its age is 3-bounded: for a finite diagram with all subdiagrams of size at most three valid, the indicated comparisons on all coordinates are consistent and transitive (each test uses at most three vectors), and distinct vectors are kept distinct by the pair data. Realize this finite total preorder in the rationals. The Ramsey property follows from ordinary finite Ramsey: embeddings of a given finite pattern are determined by increasing choices for its distinct coordinate values, and all such choices work. Taking a homogeneous set as large as the number of distinct values required for a second pattern gives the desired copy.

Apply [MP, Theorem 4](https://arxiv.org/pdf/2004.05936#page=2), the core transfer also used in BBM. It gives $M^\circ$ as a first-order reduct of an $\omega$-categorical homogeneous Ramsey **substructure** of $B$. In the proof [MP, Lemma 9 and §3.3](https://arxiv.org/pdf/2004.05936#page=6), the extra forbidden diagrams for that substructure have size at most the maximum arity of $B$, here two. Hence the expansion remains 3-bounded. It is NIP since its quantifier-free formulas are restrictions of those of $B$ and it has quantifier elimination. One may include the original relations of $M$ explicitly since their definitions there are quantifier-free, adding only local constraints of arity at most two. This proves the corollary. $\square$
