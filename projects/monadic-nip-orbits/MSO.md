# An MSO dichotomy for countably categorical structures

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r475.md). This is not peer review or formal verification.

The positive structure theorem uses the audited [EXPONENTIAL](EXPONENTIAL.md) and [HOMOGENIZATION](HOMOGENIZATION.md), in particular on [UNBOUNDED](UNBOUNDED.md) and [PATCHES](PATCHES.md). The coding obstruction and the finite-list isomorphism certificate (§§2 and 5) do not use those drafts. No external verification is claimed.

The negative direction uses the known pairing-to-binary-relation coding method of [Baldwin–Shelah, Definition 2.2.3 and Lemma 2.2.4](https://shelah.logic.at/files/95815/156.pdf) and the related [Braunfeld–Laskowski finite age coding, Theorem 4.6 and Proposition 5.2](https://www.math.umd.edu/~laskow/Pubs/ExistNIP.pdf#page=19). It is not claimed separately as new. The contribution is the positive unmarked tree characterization together with the scoped recognition result.

## 1. Statements and scope

Let $M$ be a countably infinite $\omega$-categorical structure of **finite relational signature**. Use positive arities and no constants. MSO quantifies subsets of elements, not higher-arity relations; on an infinite domain all subsets are allowed. EMSO is a block of existential monadic quantifiers followed by a first-order formula. Satisfiability over a class means truth in **some** member. The age $\mathcal A$ is the class of finite induced substructures of $M$ up to isomorphism. Put
$$
 \widehat{\mathcal A}=\{N: |N|\le\aleph_0,\ \operatorname{Age}(N)\subseteq \mathcal A\}.
$$
For a class $\mathcal C$, write $\operatorname{tr}(\mathcal C)=\bigcup_{N\in\mathcal C}\operatorname{Age}(N)$. The empty induced substructure may be included throughout; the decision conclusions are unchanged by its inclusion or omission.

**Theorem.** The following are equivalent:

1. $M$ is monadically NIP, i.e. all expansions of models of its theory by unary predicates are NIP.
2. $M$ is isomorphic to a structure defined by parameter-free first-order formulas in
   $$
     \Delta_2=(\{0,1\}^{<\omega},\ \text{prefix},\ \text{ends in }0,\ \text{ends in }1).
   $$
   The domain is a definable **subset**, not a quotient or a set of tuples. There are no additional colours.
3. The MSO theory of $M$ is decidable.
4. MSO satisfiability over $\mathcal A$ is decidable.
5. MSO satisfiability over $\widehat{\mathcal A}$ is decidable.

The equivalences remain true with EMSO in any of 3–5, and likewise with the existential sets there required to be finite. No algorithm is assumed for presenting $M$ as input.

More broadly:

* If 1 fails and $\mathcal A\subseteq\operatorname{tr}(\mathcal C)$, then even satisfiability over $\mathcal C$ for EMSO with finitely supported set witnesses is undecidable, as is ordinary EMSO satisfiability.
* If 1 holds, all members of $\widehat{\mathcal A}$ are obtained by a **single** interpretation in $\Delta_2$ with one arbitrary unary predicate selecting an induced substructure. MSO satisfiability is decidable also over any fixed hereditary subclass of $\mathcal A$.

Thus if a set of finite or countable structures has finite induced trace **equal to the age of one $\omega$-categorical structure**, decidability even for EMSO satisfiability implies tree-definability. Here “finite induced trace” refers to tracing onto finite subsets, not to having only finitely many patterns. The same conclusion holds for a finite union of such ages, applying the two broad statements componentwise: any countable member's age lies in one component by exhaustion by nested finite sets and infinite pigeonhole. One may use a finite choice of interpretations or code that choice by extra unary marks.

**Context.** This is a case of the Seese question for relational structures in [Courcelle, *The monadic second-order logic of graphs XV*, §2.3, Conjecture 2](https://www.labri.fr/perso/courcell/Textes1/MSOL15%282006%29.pdf#page=10), not a solution for arbitrary classes. In particular, we are **not** claiming the stronger relativization to every subfamily of an arbitrary such age: subfamilies may lose the trace hypothesis. [Courcelle–Oum, Theorem 5.6](https://www.labri.fr/perso/courcell/Textes1/BC-Oum%282007%29.pdf#page=18) treat sets of graphs with the stronger decidability hypothesis allowing parity. Compare also [Blumensath, *Simple monadic theories and partition width*, §§6–7](https://www.fi.muni.cz/~blumens/Publications/PartitionWidth.pdf#page=15): the general coding/width dichotomy there uses a large **cardinal** bound, not the conclusion 2 here. We use his pairing-function perspective, but countable categoricity is crucial both for the structural inputs and for passing to an unmarked regular tree. The order in $\Delta_2$ is the full ancestor relation, not just the successor edges.

## 2. The coding obstruction, with finite traces

Suppose 1 fails. By [Braunfeld–Laskowski, corrected *Characterizations of monadic NIP*, Theorem 1.1(2) and Definition 3.9](https://www.math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf#page=2), in a unary expansion of a model there are a first-order formula $\phi(x,y,z)$ with finitely many parameters and infinite lists of **singletons** with
$$
 \phi(a_i,b_j,c_{kl})\quad\Longleftrightarrow\quad (i,j)=(k,l).
$$
Retain the finitely many unary predicates used, take a countable elementary substructure containing a countable grid and the parameters, and use $\omega$-categoricity to work in a unary expansion of $M$ itself. The displayed test gives distinct rows, distinct columns and distinct cells within the respective lists; disjointness between lists is not needed.

Fix a size $n\ge1$. The entire restriction of this test to the first $n$ rows and columns and their cells can be realized by a **fixed** first-order formula with additional unary marks on every host containing an appropriate finite induced substructure of $M$. Here are details even when $\phi$ has quantifiers. Write it with Boolean operations and existential quantifiers; let $q$ be its quantifier depth. Take a finite set $S_0$ containing the indicated elements and parameters. At step $k<q$, for each existential subformula appearing under exactly $k$ enclosing quantifiers and each assignment of its free variables in $S_k$, include in $S_{k+1}\supseteq S_k$ one witness in the actual expansion if it is true. These sets are finite. In the copy of the induced structure on $S_q$, mark by unary predicates the sets $S_i$ and the restrictions of the original predicates, all zero outside that copy. Relativize each existential at depth $k$ to $S_{k+1}$. Induction on subformulas, for assignments in $S_k$ at depth $k$, proves exact agreement with the original truth values, including under negation. Call the resulting formula $\phi^*$. The parameters can simply be existentially chosen first-order variables.

With unary marks $A,B,D$ for the finite row set, the column set and the diagonal cells, respectively, an arbitrary binary relation on $A$ is encoded by the unary set $E$ of its cells:
$$
 R_E(x,x')\quad\Longleftrightarrow\quad
 \exists y\in B\ \exists d\in D\ \exists e\in E\
     \big(\phi^*(x',y,d)\wedge\phi^*(x,y,e)\big).
$$
Use a separate $E$ per relation and direct marks for unary relations. Thus a first-order sentence in any finite unary/binary signature has a computable EMSO translation: guess the marks and parameters, require $A\ne\varnothing$, interpret on $A$ and test the sentence. For any $\mathcal C$ as above:

* A finite nonempty model yields a successful translation in some member of $\mathcal C$, even with all marks finite.
* A successful translation, even with arbitrary marks, gives an actual model of the sentence by reading the interpreted relations. No correctness assumptions on the guessed marks are needed here.

These two alternatives suffice by the classical finite-model inseparability argument. To recall it, take deterministic machines on an initially blank one-sided tape, with distinct accept and reject halts. There is an effective first-order assertion of an accepting history, using just unary and binary relations. Use two nonempty linearly ordered sorts (unary tags), time and tape positions, with endpoints and immediate successors and predecessors wherever applicable. Put the state at each time, the head at one position per time, and one letter at each time-position pair, using unary and binary predicates. At first time require the blank initial configuration. Require a nonhalting state and the specified transition to the next time at every nonlast time, with unchanged letters away from the head, the chosen left-end convention and any required right move having a successor. At last time require acceptance. An accepting run has a finite model by taking enough positions. A rejecting run precludes even an infinite model: ordinary finite induction forces the actual configurations through rejection, including blank unvisited positions, and no earlier time could have been last. Thus a decision procedure would separate machines accepting from machines rejecting, impossible by diagonalization (apply the separator to a machine simulating a program on its own code and reverse the predicted answer). The encoding, including $\phi^*$, may be hardwired for the fixed class; it need not be found uniformly. This proves the negative assertions.

## 3. Finite tree tables and first-order compactness

Now suppose 1 holds. By [HOMOGENIZATION, §§2–3](HOMOGENIZATION.md), on this same set there is an interdefinable **homogeneous, finitely bounded**, finite relational structure $M_0$ with the same automorphism group $G$. Thus every finite induced isomorphism of $M_0$ extends to an automorphism, and its age is determined by a finite list of forbidden finite induced structures. We first build a tree presentation with arbitrary marks, then remove the marks using both properties. Interdefinability here and below is parameter-free and first-order.

Fix $d\ge2$ bounding the arities of $M_0$. We recall precisely the interface from [EXPONENTIAL, §§3 and 8](EXPONENTIAL.md). For $F$ finite, let $G_F$ be its pointwise stabilizer and $G_F^\circ$ the intersection of its open normal subgroups of finite index, which is oligomorphic. There are constants $b,s$ such that every nonempty finite $V\subset M$ has a rooted finite unary/binary decomposition tree:

* A node holds data $W\subseteq V$ with a guard $F$ of at most $s$ points from $M$. The root has data $V$ and empty guard. A leaf has $|W|<b$.
* At a split, the retained children have nonempty data $W\cap S$ for sides $S$ of a partition of $M$, with guards $E_S$. For tuples from a child's data, a match by $G_{E_S}^\circ$ can be realized by an element of $G_F^\circ$ fixing all points outside $S$.

One may use unnormalized splits: the representative changes used for counting there may equivalently be pulled back by conjugation. The sides are disjoint; the child matches can be performed independently.

For each guard label the $G_F^\circ$-orbits on tuples of each length $1,\ldots,d$ by colours from fixed finite palettes, without identifying different orbits at the same guard. This is possible uniformly by oligomorphicity and conjugacy of the bounded guards up to finitely many choices. Fix the root labels once. Number the elements at each leaf by occupied slots from $\{1,\ldots,b\}$; record all colours of tuples from its slots, including repetitions. At internal nodes record tables which, for each allocation of the ordered tuple positions to the children, take the corresponding ordered child-subtuple colours to the parent colour. An empty subtuple has a single trivial colour. The tables are well-defined on occurring inputs by the independent matching property. Complete them arbitrarily on unused inputs. The tables, occupancy and each child's port in its parent are finite unary labels. At the root a tuple's colour determines every applicable atomic relation of $M_0$.

For a tuple entirely in one child the table is a map on colours. Collect the maps for lengths $1,\ldots,d$ on that edge as one element of a finite transformation monoid, multiplying by composition so that the product along a **downward** segment from $x$ to $y$ acts on the colour at $y$ to give that at $x$. Give the child the incoming-edge element. All path products in these finite trees are first-order readable from the ancestor order and finitely many further unary labels. This is [Colcombet, *A combinatorial theorem for trees*, Theorem 1, Lemma 3 and Corollary 2](https://www.irif.fr/~colcombe/Publications/ICALP07-colcombet.pdf#page=8): the deterministic forward Ramseyan split along prefixes supplies consistent levels on all branches. Concretely, on an interval with all internal levels at least $k$, recurse at level $k+1$ if none equals $k$, or on the two subintervals if just one equals $k$. Otherwise let $u,v,w$ be the first, second and last internal positions of level $k$. The product from $u$ to $w$ equals the one from $u$ to $v$ by the forward absorption law (trivially if $v=w$); use the higher-level recursion up to $u$, from $u$ to $v$, and after $w$. The levels are bounded; at the terminal stage we read an edge, with the identity for a zero-length interval. All these tests are first-order.

Consequently **fixed first-order formulas** read the structure on occupied slots, for all the finite input trees. For a tuple of slots at one leaf, evaluate there. Otherwise take the meet of its leaves, which separates them between two immediate children, determine the subtuple colours recursively at their own meets, transport them to the children by path products, and use the node table. Finally transport to the root. This unrolls to first-order formulas by induction on the number of distinct leaves ($\le d$); meet and child are definable from the ancestor order.

Use ordinary first-order compactness now, **not** compactness for MSO. In a finite tree language with these unary labels impose a least root, linearly ordered predecessor sets, binary meets, at most two immediate children, and for every $x<y$ an immediate child of $x$ below or equal to $y$. Include an auxiliary point sort in bijection with occupied leaf slots (one graph of association per slot number, with the obvious uniqueness and coverage axioms). Give it distinct constants for the points of $M_0$ and impose the full atomic and negated atomic diagram of $M_0$ on them via the fixed formulas. Every finite part is satisfiable by the finite construction. Take a countable model and mark, by one further unary predicate per slot number on the tree, just the slots associated to the designated constants. Drop the auxiliary sort. On these selected slots we read $M_0$ exactly.

The countable tree $T$ so obtained need **not** have finite or well-ordered predecessor sets. We do not apply a finite-path product identity on its infinite intervals. What survived compactness is the truth of the first-order decoding formulas, evaluated in the full labelled $T$.

## 4. Encoding countable spines in a word tree

We explain this step since an embedding as a literal prefix subtree can fail. Enumerate $T$ as $t_0,t_1,\ldots$ and partition it into nonempty spines
$$
 C_j=\{x:x\le t_j,\ x\not\le t_i\text{ for all }i<j\}
$$
(discard empty parts). The first is the chain through $t_0$ from the root. For $j>0$ with $C_j\ne\varnothing$, put $p_j=\max_{i<j}(t_i\wedge t_j)$, the maximum existing in a chain. Then $C_j=(p_j,t_j]$, with $p_j$ in an earlier spine. For every $x\in C_j$ its predecessors outside the spine are **exactly** those $\le p_j$. In particular the parent spine containing $p_j$ determines the entire earlier part of this predecessor chain. Iterating the parent step takes only finitely many steps. At a fixed attachment $p$ at most two spines are attached, since the directions of the immediate children of $p$ toward their tops must be distinct. Otherwise the later top has meet above $p$ with an earlier top.

Order the finite binary words by inorder: the $0$-subtree precedes its prefix, which precedes the $1$-subtree, with the usual split between incomparable words. This is the order of the dyadic midpoints in $(0,1)$, so each countable chain $C_j$ order-embeds there, say by $v_j$. Consider words over $0,1,L,R$ and define addresses
$$
 a(x)=u_jv_j(x)\quad(x\in C_j),\qquad
 u_0=\varnothing,\qquad u_j=a(p_j)e_j,
$$
where $e_j\in\{L,R\}$ distinguishes attachments at the same $p_j$. The spine prefix $u_j$ ends at the last port letter, or is empty, and the remainder is a binary word. Induction on $j$ gives distinct spine prefixes and injective point addresses, since coincidence of two nonempty prefixes requires the same attachment and port.

Mark the addresses and their unary labels, using arbitrary unary predicates. The original order is readable:

* With the same spine prefix compare the remaining binary words by inorder.
* Otherwise $x\le y$ holds precisely when the spine prefix of $x$ is a proper prefix of that of $y$ and $x$ is at or before the attachment of the next spine along that address, in $x$'s own spine order. That attachment has address the prefix just before the **first** port following $u_j$, where $x\in C_j$. This criterion follows by iterating the predecessor description above; prefixes through successive ports are exactly the successive spines.

These tests are MSO in the full word tree with the marks: one quantifies prefixes on the two paths, recognizes last letters and last or next occurrences of ports, and uses the first divergence or prefix comparison for inorder. For this use of inorder compare [Courcelle, §6, Proposition 6.1](https://www.labri.fr/perso/courcell/Textes1/MSOL15%282006%29.pdf#page=27). To represent the selected slots by individual words, append a distinct extra letter per slot number to each selected point address. Its parent recovers the tree point; slots are not identified. A fixed finite alphabet is simulated in $\Delta_2$ by assigning distinct equal-length binary blocks to the letters. The concatenations of valid blocks and their last blocks are MSO-definable: along a finite prefix path mark the states of the corresponding finite automaton and check initial state and transitions. Ancestor on the encoded words is ordinary prefix.

We have exhibited an interpretation with unary domain and no quotient in $\Delta_2$ with finitely many **arbitrary** unary predicates. Formulas on $T$ are evaluated after restriction to the marked addresses, not in the ambient tree without that restriction. In particular extra slots or gaps in the compactness model are harmless.

## 5. A one-sentence certificate for a finite forbidden list

Let $\mathcal K$ consist of the finite structures in a finite relational signature avoiding a given finite list of induced structures; take $d\ge2$ bounding the relation arities. The list and the signature are the only inputs here. We construct a single sentence $\Theta_{\mathcal K}$ of MSO with an additional predicate $\operatorname{Fin}(Y)$ for finiteness of a set. It says exactly:

* All finite induced substructures belong to $\mathcal K$.
* Over every finite subset $Y$, **every** abstract one-new-point extension in $\mathcal K$ is realized by some point outside $Y$.

The first requirement is first-order. For $|Y|<d$ the second is a finite list of first-order extension axioms using all finite diagrams. For the induction step require the following single scheme with **fixed** $d$, universally quantifying a finite set $Y$, distinct $y_1,\ldots,y_d\in Y$, and arbitrary points $z_1,\ldots,z_d$ with $z_i\notin Y_i=Y\setminus\{y_i\}$. The $z_i$ need not be distinct and may equal their respective deleted points.

On each $Y_i$ read the type of an abstract fresh point $*$ using $z_i$ in all argument positions occupied by $*$. Require, as antecedent, that these readings agree for all atoms over overlaps $Y_i\cap Y_j$, including all repetitions. They then prescribe a unique full diagram on $Y\cup\{*\}$: old atoms come from $Y$, each other atom involves at most $d-1$ old points and hence is read on some $Y_i$; equalities with $*$ are by freshness. The second antecedent is that this assembled structure lies in $\mathcal K$. The consequent requires a single $z\notin Y$ agreeing with every reading over $Y_i$.

All tests after choosing $Y$ are first-order with its unary mark. In particular for each forbidden structure, check for induced embeddings using only old points or with one specified position played by $*$, reading atoms involving $*$ by the finite disjunction over eligible indices $i$. Forbiddens may have size larger than $d$. This is an effective construction.

The two bullet requirements clearly imply the scheme. Conversely induct on $|Y|$: for any extension in $\mathcal K$, realize each deletion separately by induction. These witnesses satisfy the two antecedents, so there is a realization of the given extension. The induction does not require the chosen witnesses to avoid the unused deleted point or each other. This proves the assertion about $\Theta_{\mathcal K}$.

In particular when $\mathcal K$ is the age of a countably infinite homogeneous structure $P$, that structure satisfies the sentence, by embedding the extension and using homogeneity over the base. Every countable model is isomorphic to $P$ by back-and-forth using one-point extension in both directions. More generally, existence of a countably infinite model already implies that $\mathcal K$ is its age (build embeddings from the empty base), and that the model is homogeneous. There is no presupposition here that the input list gives amalgamation.

## 6. Eliminating the marks and deciding the theories

Apply §5 with $\mathcal K=\operatorname{Age}(M_0)$. Interpret the certificate via §4 on the selected word domain. Quantifiers on sets range over all subsets of this domain, since its elements are single words. On $\Delta_2$ finiteness of a word set is MSO-definable: the set is infinite iff its prefix closure contains an infinite branch by König's lemma, witnessed by a nonempty chain without a last point. Thus we have an ordinary MSO constraint on a finite tuple of unary markings of the full binary tree. It has a solution by §§3–4.

Use the regular-tree basis theorem from Rabin's tree automata theorem: a satisfiable MSO constraint on a finite colouring has a regular solution. See [W. Thomas, *Languages, Automata, and Logic*, Rabin Basis Theorem](https://www.cs.cornell.edu/courses/cs6860/2019sp/Handouts/thomas.pdf#page=59). Each predicate of a regular marking is parameter-free MSO-definable by checking a finite-state computation along the path to the word. Using such a marking yields a structure isomorphic to $M_0$ by the certificate, now defined without parameters in $\Delta_2$. This is prefix-recognisability in the sense of [Colcombet, §§3.2–3.4, Theorem 4](https://www.irif.fr/~colcombe/Publications/ICALP07-colcombet.pdf#page=10), which gives, up to isomorphism, a first-order definition there, again on a subset of words. First-order interdefinability transfers this to $M$. This proves 2.

By [Rabin's decidability theorem for the full binary tree](https://users.math.cas.cz/~jerabek/teaching/decidable/rabin-decidable.pdf), 2 gives 3 by interpreting set quantifiers on the domain. Also every countable $N$ with $\operatorname{Age}(N)\subseteq\mathcal A$ embeds as an induced substructure of $M$: its diagram together with $\operatorname{Th}(M)$ is finitely satisfiable, and a countable model of that theory is isomorphic to $M$. Hence quantify an arbitrary unary restriction of the interpreted domain for 5, and a finite one for 4. Finiteness tests on existential sets are handled in the same way. Each class in 3–5 has trace $\mathcal A$, so §2 proves the converses.

Finally by [UNBOUNDED](UNBOUNDED.md), $\mathcal A$ is wqo under induced embeddings (a match by an automorphism in particular gives an induced embedding). The complement in $\mathcal A$ of any hereditary subclass is upward closed and thus generated by finitely many forbidden diagrams. Add their exclusion to the finite-domain test. This conclusion, like the main equivalence, is nonuniform.

For a countable language the same structural argument gives the finite presentation and a **single** copy on which all original symbols are individually first-order definable in $\Delta_2$, using graphs for functions. This does not give an effective translation of an arbitrary infinite signature. $\square$
