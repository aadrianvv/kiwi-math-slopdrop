# A superrecursive gap at every step of the quantifier alternation hierarchy for graph definitions

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r329.md). This is not peer review or formal verification.


For a finite simple graph $G$, let $D_a(G)$ be the minimum quantifier depth of a defining first-order sentence using adjacency and equality, in negation normal form, with at most $a$ changes between existential and universal quantifiers along any branch of the syntax tree. A defining sentence holds precisely on the graphs isomorphic to $G$. No restriction to prenex formulas is made. Write $D(G)$ for the unrestricted minimum.

**Theorem.** For every fixed integer $a\ge 0$ there is no total recursive function $f$ such that
$$
 D_a(G)\ \le\ f(D_{a+1}(G))
 \qquad\text{for all finite simple graphs }G.
 \tag{1}
$$
In fact the upper-bound sentences used below define their graphs even against infinite graphs, and all lower-bound comparisons use only finite graphs. The conclusion therefore also holds with definability restricted to finite models, and even with this restriction only on the left of (1). The length of an explicit defining sentence with $a+1$ alternations can replace its depth as the input to the proposed recursive bound.

This answers the fixed-level questions in [Pikhurko, Spencer and Verbitsky, Problem 4, p. 108](https://pikhurko.github.io/E/PikhurkoSpencerVerbitsky06apal.pdf#page=35), posed in [2004, §11, Problem 4](https://arxiv.org/pdf/math/0401307#page=39), and the alternation-gap question in [Pikhurko and Verbitsky, §8, p. 176](https://pikhurko.github.io/E/PikhurkoVerbitsky11cm.pdf#page=48). In particular $D_1$ has no recursive bound in terms of $D$, and $D_0$ has none in terms of $D_1$. More generally any fixed $a<b$ gives a gap, by replacing a proposed bounding function by its nondecreasing majorant. The previous superrecursive separation between levels zero and three, even with a strengthening on the zero side, is in the first of these papers.

The main construction has two parts. We put a unique computation behind a missing unary mark, filling in every relation positively away from the missing mark. This makes one-sided positive tests trivial. We then replace truth of a tuple by existence of an **untagged child** over that tuple. Every tuple also gets a tagged child for every index in the base. On the final side change in the comparison game, a new untagged child can be imitated by a tagged child whose index is kept out of the partial map. Iterating this operation adds a side change at each step. The upper bound must keep pace at exactly one alternation per step; this requires controlling the signs of the computation axioms and the translation to simple graphs.

## 1. A computation with universal-existential axioms

Use deterministic machines on a one-way infinite tape with a left end, initially blank, starting at its first position. A step moves by at most one; a left move at the left end stays there. Use one halting state, with no transition, and transitions everywhere else. Halting on the blank tape is undecidable in this standard model. In particular there is no computable bound, from the machine description, on the running times of the machines that do halt.

Given a machine $M$, effectively form a finite list of axioms on a nonempty universe $U$, using only unary and binary relation symbols. They have the form
$$
 \forall\bar x\,\exists\bar y\ \theta(\bar x,\bar y)
 \tag{2}
$$
with quantifier-free $\theta$ and possibly empty blocks. If $M$ halts at step $t$ they have exactly one model up to isomorphism, of size $N=t+1$, even allowing infinite models. We detail the construction because both the prefix and uniqueness matter.

* On $U$ put a strict linear order, unary first and last predicates, and a binary successor predicate. Require a first and a last, and require any point so marked to be respectively least or greatest. A successor edge goes strictly forward with no intervening point. Every nonlast point has a successor.
* Use $U$ both for times and for tape positions. For each tape symbol use a binary relation on time and position; require exactly one symbol per pair. For each state use a binary relation on time and position indicating the head in that state. At every time require existence of a head in some state and uniqueness of its position and state. A head is in the halting state if and only if its time is marked last.
* At the first time require blanks everywhere and the initial state at the first position. At every successor pair of times impose the transition table. More explicitly, for each state-symbol case, if at time $s$ the head is at $i$ in that state reading that symbol and $s'$ succeeds $s$, require at $(s',i)$ the written symbol, and require every position other than $i$ to retain its symbol. Require the new head in the prescribed state at $i$ for a stay, at a successor of $i$ for a right move, and at a predecessor of $i$ for a left move off the interior, staying at $i$ in the left-end case. Whether the head is at the left end is tested by the first predicate. The moved-to position can be quantified existentially in the consequent.

These are universal clauses or clauses of (2): uniqueness, no intervening point and the unchanged-symbol clauses are universal; each existence obligation has a quantifier-free antecedent and can put its witnesses after the universal variables. The finite computation through time $t$ fits on $t+1$ positions. Conversely the successive points starting at the first must follow the actual computation up to halting: a nonhalting head forces another time, and all positions needed by step $j$ are within the first $j+1$ points. At step $t$ the point reached must be last. The finite succession from first to last with no intervening points exhausts the order. The order and all its predicates and tape data are therefore determined. In particular no nonstandard part of an infinite order can be appended.

## 2. A hidden computation and its controls

For the positive levels $a\ge1$ replace the computation signature as follows. There is just one initial sort $U$. All its relations in the new signature are designated **hidden**; this is bookkeeping for the construction, not a new logic. Introduce a unary $P$ with exactly one missing point $q$:
$$
 \exists q\,\neg P(q),\qquad
 \forall x\,\forall y\,(P(x)\lor P(y)\lor x=y).
 \tag{3}
$$
For each computation predicate $A$ introduce relations $A^+(q,\bar x)$ and $A^-(q,\bar x)$, with the additional first coordinate. Where $P(q)$ is true require both to hold on every tuple. Where $P(q)$ is false require exactly one to hold. These requirements are universal. In each (2) put $\theta$ into negation normal form, replacing $A$ and $\neg A$ by $A^+$ and $A^-$ with the common first coordinate $q$. Write the result as $\theta^+$, keeping both signs of equality. Impose
$$
 \forall q\,\forall\bar x\,\exists\bar y\
 \bigl(P(q)\lor\theta^+(q,\bar x,\bar y)\bigr).
 \tag{4}
$$
Every hidden occurrence in (4) is positive. We can suppose $U$ is nonempty throughout.

For a halting machine this determines a structure up to the choice of which computation point is $q$. To fix that choice add the universal clause
$$
 \forall q\,\bigl(P(q)\lor {\rm First}^+(q,q)\bigr).
 \tag{5}
$$
Thus the resulting structure $A_0$ is unique up to isomorphism, of size $N$. Compare it with $B_0$ on $N$ points in which **all** hidden relations are full. They are nonisomorphic. On each side there is a subset of size at least $N-1$ on which all the hidden relations hold, on all tuples including repetitions. This permits an injective map in either direction preserving every positive atom in a game without side changes. There are no visible relations yet apart from equality and the sort.

## 3. Adding a layer and decoding it

The structures during the construction have disjoint sorts, including the original $U$, and visible and hidden relations on specified sorts. All relations have arity between one and three. For every current hidden $R$ of arity $r$, replace it by:

* a new sort $Z_R$ of children with $r$ visible binary slot relations $S_{R,h}(z,x)$, $1\le h\le r$, and
* a new hidden binary tag relation $H_R(z,i)$ with $i\in U$.

Over each allowed ordered tuple $\bar x$, put one child for each $i\in U$ having that tag, and in addition one untagged child precisely when $R(\bar x)$ holds. Slots give the coordinates of the tuple, including any repetitions. All old sorts and visible relations remain; the old hidden symbols are removed. Write $F$ for this operation. The two structures at step $j$ are $A_j=F^j(A_0)$ and $B_j=F^j(B_0)$.

Here are the exact axioms for a layer. In displaying them, $S(z,\bar x)$ abbreviates the conjunction of all slots and $H$ abbreviates the relevant tag symbol. Each slot is total and single-valued on the child sort. Each child has at most one tag. Every tuple and index have exactly one child with those slots and that tag:
$$
 \forall\bar x\,\forall i\,\exists z\;(S(z,\bar x)\land H(z,i)),
$$
with uniqueness expressed universally using **negative** tag literals. At most one child per tuple is untagged:
$$
 \forall\bar x\,\forall z\,\forall z'\,
 \bigl(\neg S(z,\bar x)\lor\neg S(z',\bar x)\lor z=z'
 \lor\exists i\,H(z,i)\lor\exists i\,H(z',i)\bigr).
 \tag{6}
$$
Sort restrictions on the arguments are understood. Decode the old relation by
$$
 R(\bar x)\quad\longleftrightarrow\quad
 \exists z\,\bigl(S(z,\bar x)\land\neg\exists i\,H(z,i)\bigr).
 \tag{7}
$$
The right side is a substitution, not an additional constraint using an old symbol. These axioms ensure that a model is isomorphic to the expansion of its decoding: every child is accounted for and its slots and optional tag determine it. They also show that isomorphism at a later stage implies isomorphism at all earlier stages.

**Upper-bound bookkeeping.** At the final level use the actual tag atoms. Expand each earlier hidden relation recursively by (7). With $s\ge1$ layers still to be decoded, each positive hidden literal has at most $s$ alternations, beginning with an existential quantifier; a negative one has the dual bound beginning with a universal. Indeed for one layer the prefix on the longest branch is $\exists\forall$. At the next substitution the universal over $i$ merges with the first universal of the negated positive definition. This proves the claim inductively.

The existence assertion in (3) thus has at most $a+1$ alternations, as do the universal clauses of Section 2. In (4) there is no negative hidden literal after the existential block, so (4) also uses at most $a+1$ alternations, not $a+2$. In the layer axioms, slot totality and functionality involve only visible symbols. Uniqueness of tags and of children with prescribed tags uses negative tags under universal quantifiers. Child existence and (6) use only positive tags under $\forall^*\exists^*$. A tag in any of these axioms has at most $a-1$ further layers. All these branches obey the budget. The conjunction of the expanded axioms therefore defines $A_a$ with at most $a+1$ alternations; the sentence is computable from $M$ and $a$ without knowing $N$. The same statement holds if sorts are made unary predicates on a single universe with partition and typing axioms: sort guards add no quantifiers.

## 4. The comparison game

In a $k$-round game Spoiler chooses an element in either structure and Duplicator answers in the other, in each round. The side chosen by Spoiler may change at most the specified number of times. In the ordinary game, Duplicator must maintain a partial isomorphism on the chosen elements, respecting equality, sorts and all relations. Winning for $k$ rounds with at most $j$ changes implies agreement on sentences of depth at most $k$ and at most $j$ alternations. Indeed, from a distinguishing sentence in negation normal form, take a distinguishing branch at each Boolean operation, play witnesses on the true side for existential quantifiers and counterexamples on the false side for universal quantifiers, and continue until a literal fails to be preserved. Only a change of quantifier changes the side.

We also use a weaker game. Visible relations, equality and sorts must still be preserved in both directions. For hidden relations require only that positive atoms true on the side just played by Spoiler hold in the other structure on the corresponding chosen elements. This applies to **all** currently chosen tuples after each round, in the current direction.

**Lemma.** There are computable constants $C_j$ such that when $N\ge C_j k$, $k\ge1$, Duplicator wins the weaker game on $A_j,B_j$ for $k$ rounds with at most $j$ changes. For $j\ge1$ the same strategy wins the ordinary game.

**Visible extension property.** First ignore all hidden tags. The remaining relations at level $j$ consist only of the sorts and the slots. Call a set closed if it contains all slot entries of all its children, recursively. The closure of one element has size at most $c_j$, where $c_0=1$, $c_{j+1}=1+3c_j$. A partial isomorphism of these visible structures on closed sets can be extended to another element on either side while the sets are small. First match its base points injectively, avoiding any prescribed set of unused base points in the answer structure. Then proceed in increasing order of layers, assigning each new child to an unused child over the matched tuple. Each fiber has at least $N$ children, so this works provided the total number used on a side, plus the number forbidden, stays below $N$. Because all slots are matched and single-valued, this preserves nonincidences as well as incidences. No information about hidden tags is used.

**Proof of the lemma.** Strengthen the induction assertion to require a consistent visible partial isomorphism on the closures of all elements played, extending their actual matches throughout the game. This concerns only slot ancestors; hidden atoms need be checked only on played elements. Take $C_0=4$ and, for example,
$$
 C_{j+1}=4C_j+4c_j+20.
$$
At level zero use the subsets of Section 2 as answer pools, starting on either side, with no switch. The closure condition is automatic.

Assume the lemma at level $j$. Consider play on the next structures $F(A_j), F(B_j)$. Until the $(j+1)$-st change, simulate a weaker game on $A_j,B_j$ with at most $j$ changes. A real move on an old element requests that element in the simulation. A move on a new child requests its old slot entries and, if tagged, its base index, in that order. Treat these requests as successive virtual moves all on the same side, even when elements have been seen before. There are at most four requests per round, so $N\ge4C_j k$ suffices for the simulation.

Match an old element by its virtual answer. Match a tagged child by the child with the matched slots and matched tag. Match an untagged child by the untagged child over the matched slots. In the last case the old hidden relation is true on the current source tuple, so the weaker game's positive condition after the slot requests guarantees existence in the answer structure. All choices are consistent and injective: the tuple and tag, or tuple and untagged status, specify exactly one child; repeated elements in the simulation have consistent answers. The entire explicit old support, including the requested indices, has a partial isomorphism of its visible relations. Consequently all atoms of the new structure, **including** the new tag atoms in both directions on the matched elements, are preserved. In particular switching sides during this part of play poses no problem. We do not require reflection of the old hidden relations.

By the strengthened induction assertion the simulation gives a consistent visible map on the closure of the at most $4k$ old requests. Including the matched new children extends this map on visible slots to cover the closure of the real moves. No extra virtual requests for slot ancestors are needed: the positive condition for the old hidden relations was used only on the explicit requests. If the final allowed change occurs, stop the simulation just before answering the move on the new side. There can be no further change. Retain the already matched new children and the closed old support of at most $4c_j k$ elements per side, including the requested indices. Discard any earlier internal reservations not needed by that support.

For all remaining moves extend the old support by the visible extension property whenever an old element, slot entry or required index is new. Previously matched children keep their matches. A new tagged child is answered by the child with the corresponding tuple and index. For a new **untagged** child, instead answer by a **tagged** child over the corresponding tuple, choosing a fresh base index in the answer structure outside the closed old support and all earlier reservations. Reserve that index permanently against all later additions to the old support. This choice is free: every already matched tagged answer child has its index either in the support or reserved. All known slot relations are correct. A reserved index can never occur as the answer to any chosen base point, so the positive and negative tag tests on every chosen pair are correct. Spoiler cannot select the reserved index from the answer structure because no changes remain. The closure invariant for the visible relations is retained.

For size accounting, the closure of at most four old requests per real round, over **both** parts of the strategy together, uses at most $4c_j k$ elements on each side; at most $k$ indices are reserved. These bounds are below $N$ with the displayed choice of $C_{j+1}$. This proves the strengthened induction assertion and the ordinary-game claim. $\square$

It follows already for the sorted structures that no sentence with $a$ alternations of depth at most $\lfloor N/C_a\rfloor$ distinguishes $A_a$ and $B_a$ when $a\ge1$. Their nonisomorphism follows from (7) and the missing point in (3).

## 5. From sorted structures to simple graphs with no extra alternation

We give details of the encoding to avoid charging an unaccounted block for naming colors or for reading relations. At every level $a\ge1$ the final signature has only unary sorts and binary relations. At level zero for the upper-bound construction we will instead use the original computation signature of Section 1, which is also unary and binary. Treat a unary predicate other than a sort as a binary relation restricted to the diagonal.

Represent each element by a central vertex of the appropriate sort color. For each binary relation $T$ place a plus copy and a minus copy of every central vertex, in two colors specific to $T$. Join a central vertex to all its own copies and no other copies. Between copies put exactly the edges
$$
 x_{T,+}\ y_{T,-} \quad\text{for }T(x,y).
$$
Allow no other edges among these data vertices. In particular even a loop in a relation is encoded by an edge between two distinct copies.

Here is a rigid color frame. Choose $m\ge7$ at least the number of colors and put a clique of $m$ anchors. On the anchor **index set** take the asymmetric tree with one center and three arms of lengths $1,2,m-4$. For each tree edge put a satellite adjacent to just its two endpoints in the clique. Satellites have no other neighbors. Each data vertex is joined to just one anchor according to its color, distinct colors using distinct anchors. The frame is specified by its ordered induced diagram on anchors and satellites. In an encoded graph its realization is unique. The anchors are the only $m$-clique: outside them the data have three independent parts (central, plus, minus), and any outside vertex sees at most two anchors. Once the clique is fixed, only the satellites see two anchors; the tree has no nonidentity automorphism. This also fixes the satellites individually.

The image of the encoding is axiomatized with at most one alternation:

* Require a frame and universally require uniqueness of its ordered realization.
* Universally for every frame realization, impose the incidence rules above for vertices outside it, using adjacency to the named anchors as the colors. Forbid all impermissible edges, including any between satellites and data. For every central vertex and each copy color require exactly one neighbor of that color, and for each copy require exactly one central neighbor. The existence clauses have prefix $\forall^*\exists^*$, and uniqueness is universal.
* Enforce any argument-sort restrictions on copy edges, and diagonal restrictions for unary predicates, by universal clauses using the projected centers as additional universal variables. Require a nonempty central domain.

These requirements force exactly the described graph of its decoded structure, with no free edges or vertices. Checks with a frame as variables are guarded by its quantifier-free diagram. The nonemptiness assertion can also be expressed by guessing a frame and one central vertex. Hence isomorphism of encoded graphs implies isomorphism of the inputs.

For translating formulas, restrict quantifiers to central vertices of the required sort. Both a domain or sort test and its negation have existential definitions on legal encodings, by guessing the unique frame. For a relation literal of either sign on central arguments guess the frame and the unique corresponding plus and minus copies, checking the edge or nonedge. Thus these literals also have existential definitions of both signs. Negating the opposite sign gives **universal** definitions as well. Choose, at every literal occurrence in negation normal form, the version matching the last quantifier on its branch; do this also for the guards on relativized quantifiers. Equality is unchanged. For example a guard for a universal quantifier can use a universal definition of the negative domain test. An occurrence with no preceding quantifier needs only one block. The legality axioms are separate conjuncts, not an external frame prefix over the translated formula. This preserves the bound of $a+1$ alternations, including for $a=0$. All formulas are effective from the signature and the input formula.

An ordinary $k$-round strategy on the structures gives one with the same switch allowance on their graphs. Match frame vertices identically. For a central or copy move, play the underlying element in the structure game and answer with the corresponding central vertex or copy. Omitting frame moves cannot increase the switch count. Equalities of underlying elements, their sorts and binary relations control all edges and nonedges. Thus, writing $G$ for the encoding of $A_a$ and $G'$ for the encoding of $B_a$ when $a\ge1$, we have
$$
 D_a(G)>\lfloor N/C_a\rfloor ,
 \tag{8}
$$
using just the finite competitor $G'$. Meanwhile $D_{a+1}(G)$ is at most the depth of the explicit translated sentence of Section 3.

## 6. The bottom level and the recursive contradiction

For $a=0$ take $G$ to be the direct encoding of the computation structure in Section 1. Its defining sentence has at most one alternation by Section 5, and $|G|\ge N$.

We recall why a graph uniquely defined with zero alternations and depth $d$ has size at most a computable function $b(d)$. There are effectively only finitely many formula forms needed at bounded depth, even keeping the restriction on quantifier branches. Rename bound variables by depth. At a node with a fixed list of variables in scope and a fixed allowed quantifier kind, a formula is a positive Boolean combination of literals and allowed one-quantifier extensions of forms from the next depth. At the top both kinds are allowed; after the first quantifier only that same kind is allowed. With zero remaining depth there are just Boolean combinations of the finitely many literals. Reduce each Boolean combination to a disjunction of conjunctions of subsets of the available constituents, discarding repetitions. This recursive procedure yields a computable finite list and preserves zero alternations.

Each resulting sentence is a positive Boolean combination of purely existential and purely universal sentences, with negations only on atoms. In any nonempty finite model, keep one vertex and enough witnesses for each true existential constituent, at most its number of quantifier occurrences: take both witness sets at conjunctions and one true side at disjunctions. All true universal constituents persist in the induced subgraph. Hence the sentence persists. For a defining sentence that subgraph must be the whole graph. Taking one plus the maximum number of quantifier occurrences in the finite list yields the required $b(d)$. We may take $b$ nondecreasing. This argument also applies if uniqueness is required only among finite graphs.

Now fix $a$. From the machine description compute the defining sentence constructed above, and let $d_M$ be its depth. This uses no halting test. If (1) held with a recursive $f$, put $h(d)=\max_{s\le d} f(s)$, taking the maximum over nonnegative integers. Whenever $M$ halts, we would have
$$
 N\le
 \begin{cases}
 b(h(d_M)),&a=0,\\
 C_a\bigl(h(d_M)+1\bigr),&a\ge1 ,
 \end{cases}
$$
by the preceding argument and (8). This bounds the halting time $N-1$ computably from $M$, a contradiction. Exactly the same argument works if the bound is given in terms of the length of an explicit upper-bound sentence, using its computable length in place of $d_M$. $\square$

The result concerns each fixed alternation allowance. It does not assert such a gap for every growing allowance: if a function of graph order eventually exceeds each fixed depth with a computable threshold, then beyond the threshold for $D(G)$ that allowance already permits an optimal unrestricted sentence.

## References

* O. Pikhurko, J. Spencer and O. Verbitsky, [*Succinct definitions in the first order theory of graphs*](https://doi.org/10.1016/j.apal.2005.04.003), Annals of Pure and Applied Logic **139** (2006), 74–109. See [§4 on machine simulations](https://pikhurko.github.io/E/PikhurkoSpencerVerbitsky06apal.pdf#page=12), [§5 on the earlier separation](https://pikhurko.github.io/E/PikhurkoSpencerVerbitsky06apal.pdf#page=18), and [Problem 4](https://pikhurko.github.io/E/PikhurkoSpencerVerbitsky06apal.pdf#page=35). The question appears in the [2004 preprint](https://arxiv.org/pdf/math/0401307#page=39).
* O. Pikhurko and O. Verbitsky, [*Logical complexity of graphs: a survey*](https://arxiv.org/abs/1003.4865), Contemporary Mathematics **558** (2011), 129–180. See [§8, p. 176](https://pikhurko.github.io/E/PikhurkoVerbitsky11cm.pdf#page=48) for the question about separating positive alternation levels.
