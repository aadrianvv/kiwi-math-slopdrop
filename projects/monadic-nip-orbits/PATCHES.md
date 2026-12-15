# Two-sided type bounds at order patches

Research draft. Proposed proof, not independently verified. This argument does not use any enumeration theorem or other draft.

## 1. Statement and inputs

Let $T$ be a complete $\omega$-categorical monadically NIP theory, in a countable language with no arity bound. Monadic NIP means that all expansions of models by unary predicates are NIP. Work with real elements in a model $M$. A **carrier** is a $\mathbb Q$-indexed indiscernible sequence $I=(a_t)$ of distinct singletons, not an indiscernible set. Indiscernibility concerns **complete** types of increasing lists; for a set one requires invariance under all reorderings as well. A singleton $y$ **breaks** a sequence if it is not indiscernible over $y$. Define the order patch and its exterior by
$$
 S=X(I)=\{y\in M:y\text{ breaks }I\},\qquad D=M\setminus S .
$$

**Theorem.** For every fixed $p$ there is $K_p=K_p(T)<\infty$ such that
$$
 |\{\operatorname{tp}(\bar a/D):\bar a\in S^p\}|\le K_p,\qquad
 |\{\operatorname{tp}(\bar b/S):\bar b\in D^p\}|\le K_p
$$
simultaneously for every $M,I$. Moreover every break on a carrier persists under all finite deletions, and persists by a cut comparison requiring a bounded number of terms, uniformly over the carrier, singleton and model.

There is no asserted bound on how $K_p$ varies with $p$. In particular the statement alone does not supply a finite-state description of arbitrary-arity relations. No definability of the patch is assumed.

We may work in a sufficiently saturated and strongly homogeneous elementary extension; we will use automorphisms on countable sequences as well as on finite tuples. Membership in a patch for a given real element of the original model does not change, and any finite collection of distinct types over the opposite side can be distinguished by a finite subset of that side. Recall also that $T$ has only finitely many complete types in any fixed finite number of variables over the empty set, and these are isolated.

The external input is [Braunfeld–Laskowski, *Indiscernibles in monadically NIP theories*, §2.1, Definitions 2.1–2.3, Theorem 2.12 and its proof](https://www.math.umd.edu/~laskow/Pubs/Distal.pdf#page=4), denoted by BL. We use:

1. **Cut.** Given a $\mathbb Q$-indexed indiscernible sequence and a singleton $y$, some $c\in\mathbb R\cup\{\pm\infty\}$ makes the sequences strictly to either side mutually indiscernible over $y$ and also the term at $c$ if present. Mutual indiscernibility means that each sequence is indiscernible over all entries of the other, with any displayed base added.
2. **Triviality.** An indiscernible sequence without endpoints which is indiscernible over each singleton of a set is indiscernible over the whole set.
3. **Exclusion.** No singleton breaks two mutually indiscernible sequences, including sequences of tuples. This is the dp-minimality criterion recalled just before BL Definition 2.1.
4. **Widening.** Given a $\mathbb Q$-indexed indiscernible sequence $(a_t)$ and a singleton $y$, one can take $s$ in the Dedekind completion, and an indiscernible paired sequence $(a_t,b_t)$ on $\mathbb Q\cup\{s\}$ with $b_s=y$, extending the old first column. See BL proof of (1) implies (2) in Theorem 2.12. If $y$ breaks the original sequence, $s$ cannot be an endpoint.


**Comparison with earlier results.**

* In [Braunfeld–Laskowski, *Characterizations of monadic NIP*, corrected text](https://www.math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf#page=19), Lemma 2.15 bounds the number of complete $k$-types of the tail over an initial segment and a model $M$ in an $M$-f.s. sequence by $\beth_2(|M|)$. Section 4.1, especially Definitions 4.2–4.3 and Lemma 4.4, obtains a bound $\beth_2(|T|)$ for types of tuples outside $A_J$ over $A_J$ for finite $J$ in a suitable partition along disjoint indiscernible tuples indexed by a well-order with maximum; there they compare [Blumensath's cardinal partition-width result](https://www.fi.muni.cz/~blumens/Publications/PartitionWidth.pdf). This is important prior work on exactly the strategy of counting types across a decomposition. The distinction here is a **finite** bound at each fixed arity, in **both** directions for the **prescribed** patch of any carrier, using $\omega$-categoricity. It is not a finite bound for types of all lengths combined. Their §5, Theorem 5.3 and Remark 5.4, concerns in particular the large age growth forced by failure of monadic NIP under quantifier elimination; we are not counting the age here.
* [Laskowski, *Forking and invariant types in monadic NIP theories*](https://arxiv.org/pdf/2609.25129), Theorem 3.12, gives an orthogonal decomposition of global invariant types into finitely satisfied, generically stable and definable parts. Theorem 4.4 and Corollary 4.5 treat nonforking over models; Theorem 5.4 and Corollary 5.6 give triviality results over arbitrary sets, and Theorem 6.2 is a density result for definable types. Here we count realized types without assuming invariance or nonforking with respect to a specified base.
* BL Proposition 2.21 treats uniqueness of the cut on endless sequences. Persistence on our carriers is already a consequence of [Simon, *Distal and non-distal NIP theories*, Lemmas 2.7 and 2.10](https://www.normalesup.org/~simon/distal.pdf#page=18): a non-totally-indiscernible singleton sequence in a dp-minimal theory is distal, so deleting a single internal term cannot hide a break. Section 3 includes a direct proof for convenience. The uniform arity tests and transport of patches are used to pass to finite bounds without a finite language or a quantifier-elimination requirement.

## 2. Order and cut tests

On every carrier there is an increasing list of some length $r$ such that swapping two adjacent positions changes its type. Otherwise all adjacent transpositions of every increasing list would extend to automorphisms, hence so would all permutations. Given this test, one can read the order of any two terms inside a range with sufficiently many fixed **pads** (other terms) at its two ends: put the two terms into the adjacent positions and take the preceding and following positions from the respective pads. This is an order test with parameters, not a claim of parameter-free binary orderability. In particular, every term of a carrier breaks it persistently: take that term as one member of the tested pair and vary the other across it, avoiding any finite deletions.

Say a break is **persistent** if the sequence remains broken after every finite deletion. For an indiscernible sequence and a singleton $y$, omit the possible term at the cut of BL 1. The type over $y$ of any increasing list of fixed length now depends only on the number of its terms strictly on the left, by mutual indiscernibility. For a persistent break these types are unequal for some two **adjacent** counts. Thus the cut has infinite sides, and there is a formula testing between lists of the form
$$
 \text{$u$ terms on the left},\quad
 \text{one moving term},\quad
 \text{$v$ terms on the right}
$$
in increasing order, according as the moving term lies strictly to the left or strictly to the right. Arbitrary choices respecting this description give the same test. We call this a cut test of length $u+1+v$. Conversely, if the break is not persistent then removing just the cut term suffices: all feasible counts can be realized avoiding any specified finite deletion set. In particular a nonpersistent break requires a term at the cut.

**Uniform order lemma.** There is a bound $r_0$ for the necessary order-test length on all carriers.

**Proof.** First consider a countably infinite indiscernible set $K$. After removing at most one term it remains an indiscernible set over any given singleton $y$. Indeed enumerate it in order type $\mathbb Q$. A persistent cut test is impossible: with fixed pads it distinguishes arbitrarily many terms on either side, and permutations fixing the pads can prescribe arbitrary truth tables on any prescribed number of the middle terms by moving $y$ (take at least that many terms on each side). This contradicts NIP. After the possible single deletion the remaining sequence is indiscernible over $y$; it must be an indiscernible **set** over $y$, since otherwise an adjacent transposition test over $y$, applied to arbitrarily many disjoint ordered pairs with fixed pads, gives arbitrary truth tables by independently swapping their entries and moving $y$. Both arguments use a fixed formula, with pads included as parameters if necessary.

A carrier and such a $K$ cannot share four terms. Order the four by the carrier. For each potential pad before all four record which one of the four, if any, has to be removed from $K$ for this pad. Take as many pads as needed with constant record; likewise after all four. Removing all the exceptional terms for these finitely many pads leaves at least two of the four, and the remaining set is indiscernible over all pads simultaneously. Indeed any enumeration of it of order type $\mathbb Q$ is indiscernible over all pads by BL 2, and enumerations can be chosen to compare lists in any orders. More explicitly, two arbitrarily ordered lists can each be compared to the same disjoint third list by choosing the two enumerations separately. The two surviving common points can therefore be swapped over the pads, contradicting the order test.

If order-test lengths were unbounded, carriers whose increasing lists through length $n$ are fully symmetric would exist for arbitrarily large $n$. Passing to a common increasing four-type, compactness gives an infinite indiscernible set containing a tuple of that four-type. Transport it onto the four actual terms of one carrier by an automorphism, a contradiction. $\square$

## 3. No exceptional-only breaks on carriers

**Lemma.** On a carrier every break is persistent.

**Proof.** Suppose $y$ breaks $I$ only at an exceptional index $t$: deleting $a_t$ gives indiscernibility over $y$. An increasing list containing $a_t$ then differs in type over $y$ from lists of the same length omitting it. Fix a distinguishing formula and keep the preceding and following entries as pads. In a small open interval about $t$ between those pads, the resulting formula $\psi(x,y)$ with the pads as suppressed parameters picks out exactly $a_t$ among the terms $x$ of that interval. Add outer pads if needed so that the order test also works throughout the interval.

Choose any $m$ distinct indices $v_j$ there. Applying order automorphisms of $I$ fixing the pads and sending $t$ to $v_j$, realized by ambient automorphisms, obtain $b_j$ in place of $y$. Thus $\psi(a_{v_i},b_j)$ holds exactly for $i=j$, and the sequence with $a_{v_j}$ removed is indiscernible over $b_j$. Let $U$ be $I$ with all $m$ chosen terms removed. It contains the pads, is dense without endpoints and is indiscernible over the whole list $(b_j)$ by BL 2.

Choose $m$ ordered disjoint pairs of increasing markers from $U$ inside the interval (the pairs occur one after another). For each $i,j$ take another list of $2m$ increasing markers from $U$ in the interval, with precisely pair $i$ straddling $v_j$. Map this source list to the chosen markers by an automorphism fixing all pads and all $b_j$; it exists by indiscernibility of $U$ including the pads. Denote the image of $a_{v_j}$ by $c_{ij}$.

On the entries $c_{ij}$, the comparison saying a given target marker pair $k$ straddles the entry, conjoined with $\psi(\text{entry},b_l)$, holds precisely for $(k,l)=(i,j)$. For the comparison use the order formula twice with the fixed pads. The images need not be terms of the original sequence: the truth table follows by transport. In particular these entries are distinct.

Selecting an arbitrary subset of the cells by a new unary predicate and existentially quantifying the tested entry in that predicate therefore realizes every binary $m$-by-$m$ table. The formulas and number of pads do not change with $m$. Choosing tables containing all profiles on arbitrarily many columns and applying compactness gives IP in a unary expansion, a contradiction. $\square$

In particular $X(I)$ equals the patch defined using persistent breaks. For a subsequence $L$ of order type $\mathbb Q$ we have $X(L)\subseteq X(I)$.

## 4. Transport of patches

We use repeatedly the following implication. Suppose $I_1,I_2$ are mutually indiscernible, $L_1,L_2$ are endless indiscernible sequences (possibly of tuples), and for each $i$ every coordinate of every term of $L_i$ breaks $I_i$, while $L_i$ and $I_{3-i}$ are mutually indiscernible. Then $L_1,L_2$ are mutually indiscernible. Indeed no coordinate of $L_i$ can break $L_{3-i}$ by BL 3, and BL 2 finishes.

**Frame lemma.** Put $h=r_0+2$. Suppose two carriers $I,J$ have in common two ordered lists of $h$ terms each, the lists appearing in the same order, the first before the second on both carriers. If $L$ is a $\mathbb Q$-indexed subsequence of $J$ between the lists, then $X(L)\subseteq X(I)$.

**Proof.** Suppose $y$ breaks $L$ but not $I$. Choose two separated open intervals $I_1<I_2$ of $I$, both of order type $\mathbb Q$. They are mutually indiscernible. Take two copies of $J,L$ by automorphisms fixing $y$ as follows, prescribing the common lists by indiscernibility of $I$ over $y$:

* For the first copy send all listed terms except the last into $I_1$, and the last into $I_2$.
* For the second send all except the first into $I_2$, and the first into $I_1$.

In each case respect the order within and between the two lists. Write $J_i,L_i$ for the images. Every member of $L_i$ breaks $I_i$: with pads from its two lists in $I_i$ the order test on $J_i$ distinguishes an inner listed term just before the middle range from one just after it, using that member as the comparison point. We reserved enough terms on each side even after setting one aside for the other interval. By BL 3 no such member breaks $I_{3-i}$, so $I_{3-i}$ is indiscernible over $L_i$ by BL 2. Conversely one term of $I_{3-i}$ lies on $J_i$ beyond the range of $L_i$, so $L_i$ is indiscernible over it. All terms of $I_{3-i}$ have the same type over $L_i$, hence $L_i$ is indiscernible over each and by BL 2 over all of $I_{3-i}$. The implication above yields mutual indiscernibility of $L_1,L_2$, yet $y$ breaks both. $\square$

**Column lemma.** Suppose $(a_t,\bar z_t)_{t\in\mathbb Q}$ is indiscernible, $I=(a_t)$ is a carrier and every coordinate of every $\bar z_t$ breaks $I$. Then $Z=(\bar z_t)$ is indiscernible over the exterior of $I$. Each single-coordinate column $Y=(z_t^j)$ is a carrier with $X(Y)=X(I)$.

**Proof.** If $y$ breaks $Z$ but not $I$, restrict the rows to a bounded open subinterval on which $y$ still breaks $Z$ (take it around finite witnesses). Apply two order automorphisms of the **whole** $I$, extended to ambient automorphisms fixing $y$, sending this subinterval onto two separated bounded open intervals $I_1<I_2$. Use rational endpoints throughout. Write $L_i$ for the image of the corresponding $Z$-subsequence. Each coordinate in $L_i$ breaks $I_i$ since the restricted joint sequence is isomorphic to the original as an indiscernible sequence. The opposite interval and $L_i$ are mutually indiscernible by the transported joint indiscernibility on separated ranges: the whole first column remains $I$. Now the same implication as in the frame lemma gives a contradiction. Use BL 2 to obtain exterior indiscernibility.

Each $Y$ has distinct terms, since a constant column would not break $I$. For the cut test on $I$ over $z_t^j$ the break occurs at index $t$: away from it, joint indiscernibility makes increasing lists depend only on the number of indices below $t$, and by §3 some adjacent counts differ. The very same test works at every index. Thus $Y$ cannot be an indiscernible set. Otherwise take arbitrarily many of its terms on both sides of a fixed moving marker of $I$ with pads of $I$ outside all these indices. The test separates the two halves of the $Y$-terms, so arbitrary permutations of these terms moving the marker and pads as parameters contradict NIP. Finally, if $Y$ were indiscernible over $I$ then $I$ would be indiscernible over $Y$: to compare two finite lists from $I$ with a fixed list from $Y$, first move the latter to the left of both over $I$, and apply joint indiscernibility there. So some term of $I$ breaks $Y$ by BL 2 and all do by joint indiscernibility. Applying the first assertion in both directions to the paired singleton columns proves equality of patches. $\square$

**Uniform cut lemma.** For a bound $q=q(T)$, every break on every carrier has a cut test of length at most $q$.

**Proof.** Otherwise choose examples $I_n,y_n$ with no cut test of length at most $n$. Use BL 4 to widen $I_n$ into a paired indiscernible with $y_n$ in the second column. The extended index order still has type $\mathbb Q$. Away from the index paired with $y_n$, the first-column types over $y_n$ depend only on the left count there, and both sides have infinitely many original terms. The counts must agree through length $n$: any difference would yield an adjacent-count test on original terms avoiding the paired index. Some longer test still exists by persistence, so by joint indiscernibility and the column lemma the second column is a carrier as well.

Pass diagonally to a limit paired sequence $(I,Y)$ by compactness and finiteness of each arity's types, so for each length its increasing joint type occurs eventually along the subsequence. Both columns remain carriers by the uniform order lemma. Each $Y$-term now leaves $I$ indiscernible after deletion of its paired index, hence leaves $I$ indiscernible by §3. By BL 2 and the shifting argument of the column lemma the two columns are mutually indiscernible. Consequently $X(I)$ and $X(Y)$ are disjoint by BL 3.

But we can match $2h$ actual paired rows from a sufficiently late widened sequence to $2h$ rows of this limit, by an automorphism. On each column apply the frame lemma with the first and last $h$ matched terms as the two lists. Each transported central patch (on the intervening open interval of indices) must be contained in the corresponding limit patch. Those central patches coincide by the column lemma on the restricted paired sequence, and are nonempty. This is a contradiction. $\square$

## 5. From the patch toward its exterior

Suppose the first bound of the theorem fails for a fixed $p\ge1$. Obtain arbitrarily many tuples of $S^p$ with distinct types over a common finite subset $D_0$ of the exterior, allowing $I,D_0$ to vary between examples. By BL 2, $I$ is indiscernible over $D_0$.

If there are $m$ such tuples, choose $m$ increasing markers $a_1,\ldots,a_m$ along $I$, reindexing this finite list for convenience. For each $i$ move the $i$th tuple by an automorphism fixing $D_0$ to a tuple $\bar x_i$ such that each of its coordinates has the following property on the markers:

* a cut test of length at most $q$ reads the first $i$ markers as left and the later ones as right, whenever we use an increasing selection of the markers with the required pads on the required sides.

Indeed take a source list of $m$ terms with the first $i$ strictly before **all** the cuts of the tuple and the rest strictly after all of them, and map the list to the fixed markers over $D_0$. There is no need for an actual cut of the image on the full original sequence, nor for the images to remain in $S$. The property just stated is inherited on any ordered sublist containing row $i$, with its new rank in place of $i$. The types of the image tuples over $D_0$ are still distinct.

Take the rows $(a_i,\bar x_i)$. For any fixed length $l$ one can find an actual $l$-row sublist extending to a $\mathbb Q$-indexed indiscernible sequence of rows over the empty set. Indeed for arbitrarily large $k$ extract $k$ rows homogeneous for complete increasing-sublist types through length $k$ by finite Ramsey, starting from sufficiently many rows. There are only finitely many colours at each length. A diagonal limit gives an infinite indiscernible by compactness; for the prescribed $l$, its type occurs on an actual sublist, so an automorphism aligns the rows. In this extraction $D_0$ is **not** named, but on the aligned finite sublist its original distinctions are retained.

Take $l\ge 2h+2q+4$. The first column $J$ of the extension is a carrier because its restriction includes an order test from $I$, by the uniform order lemma. In a middle row each data coordinate breaks $J$: take its row marker as a left moving term, the next marker as a right moving term, and sufficiently many earlier and later markers as the pads for that row's cut test. This works in the remaining order even if the selected sublist skipped arbitrarily many original markers. By joint indiscernibility every data coordinate breaks $J$ in every row. This remains true on restricting the rows to the open interval between the initial $h$ and final $h$ matched rows, by joint indiscernibility again. Write $L$ for this central first-column sequence. The frame lemma gives $X(L)\subseteq X(I)$; hence $D_0$ is exterior to $L$. By the column lemma the central data sequence is indiscernible over $D_0$, contradicting the distinctness of the types of two matched central rows.

## 6. From the exterior toward the patch

Suppose instead that arbitrarily many $p$-tuples of $D$ have distinct types over a common finite $U\subseteq S$. Again $I$ is indiscernible over all row entries by BL 2. Choose a list $F$ of $2(q+1)$ terms of $I$, the first $q+1$ strictly before all the cuts of $U$, the rest strictly after them all. Every member of $U$ breaks indiscernibility on this list by the bounded cut tests: there is room for both moving terms and all pads.

We can retain two actual rows of one such example in a $\mathbb Q$-indexed indiscernible sequence $J$ of $p$-tuples, and simultaneously retain its actual $F$ in a $\mathbb Q$-indexed sequence $I'$ of singletons, so that $I',J$ are mutually indiscernible. Here are the extraction details. For each arbitrarily large $k$ choose an example with sufficiently many rows. Colour increasing sublists of rows of each length up to $k$ by their complete joint type with the same $k$ increasing markers of $I$. The finite palette sizes depend only on $T,k,p$. Take $k$ rows homogeneous for all these colourings by finite Ramsey. Since $I$ is indiscernible over the row entries, the same colours work with **any** increasing $k$ markers. Thus the joint type of lists of up to $k$ rows with up to $k$ increasing markers depends only on their two lengths. A diagonal limit of these types gives the mutually indiscernible sequences by compactness. The type of two rows with $2(q+1)$ markers occurs in an actual example, in particular using its chosen $F$, so we can match the two rows and $F$ by an automorphism. No uniform bound on the size of $U$ was used.

Now each member of that example's $U$ breaks $I'$ because $F$ was retained. By BL 3 it cannot break $J$, so BL 2 makes $J$ indiscernible over $U$. The two actual retained rows had distinct types over $U$, the last contradiction. This proves the theorem. $\square$
