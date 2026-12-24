# Thomas's conjecture for free-amalgamation classes

Research draft. Proposed proof, pending independent review.

## 1. Statement and conventions

**Theorem.** Let $M$ be a countable homogeneous structure in a finite relational language $L$, and suppose its age has free amalgamation. Then $M$ has only finitely many first-order reducts up to interdefinability. In fact their number is bounded in terms of $L$ alone.

Here homogeneity means that each isomorphism of finite induced substructures extends to an automorphism. Write $\mathcal A$ for the age: all finite structures isomorphic to induced substructures, allowing arbitrary labellings of their domains. Free amalgamation means that for structures on $S,T$ in the age agreeing on $S\cap T$, the structure on $S\cup T$ whose relations are exactly the unions of the old relations belongs to the age. We include amalgamation over the empty structure. All relations may have arbitrary arities and may be directed or allow repetitions. Nullary symbols can be discarded. There is no finite boundedness assumption on the age. If $M$ is finite, amalgamating disjoint copies forces it to be empty, so we consider the infinite case.

This establishes Thomas's conjecture [T91, p. 177] under the free-amalgamation hypothesis, **not** in full generality. [Cherlin, *Combinatorial problems connected with finite homogeneity*, Problem 25 and the paragraph immediately following it](https://sites.math.rutgers.edu/~cherlin/Paper/1992CombProblems.pdf#page=19), explicitly singles out the free-amalgamation case. Known individual cases include the random graph, universal homogeneous clique-free graphs and random uniform hypergraphs [T91, T96]. Finiteness theorems for entire classes include the small-growth and monadically stable results [BB, B]. Finite length of permutation modules for free amalgamation [FL] is related but is not assumed and is not itself the assertion here. We use the Nešetřil–Rödl Ramsey theorem [NR] and the idea of canonizing functions over finitely many constants; see also [HK, §6.4.1]. No classification of a special case is needed.

In particular we cover independent generic palettes of unordered relations of any finite list of arities. To obtain free amalgamation when a palette records exactly one colour, omit one default colour predicate and interpret it by the absence of all others on that support. This changes neither homogeneity nor the automorphism group. The theorem allows constraints far beyond independent palettes, provided the stated free amalgam is valid.

By first-order definition we mean without parameters. It suffices to bound the number of closed permutation groups $K$ containing $\operatorname{Aut}(M)$, for the topology of pointwise convergence. Indeed $\operatorname{Aut}(M)$ is oligomorphic by homogeneity and finiteness of the language; the usual $\omega$-categorical definability theorem identifies the stated equivalence classes with these closed overgroups. For instance all tuple orbits of such a group are definable in $M$ as finite unions of diagram types, and together recover the group by closedness.

Fix $K$. For diagrams $A,B\in\mathcal A$ on the same labelled finite set $F$ write $A\sim B$ if injective tuples realizing them belong to the same $K$-orbit. This definition is independent of the realizing tuples. It is invariant under simultaneous relabelling and preserved by restriction, and
$$
 A\sim B,\quad A'\in\mathcal A,\quad A'|_F=A
 \quad\Longrightarrow\quad
 \exists B'\in\mathcal A:\quad A'\sim B',\quad B'|_F=B.               \tag{1}
$$
Realize the extension over the original tuple by homogeneity and apply a member of $K$ taking the first tuple to the second. These finite equivalences determine $K$. We will encode them by a subset of a **fixed finite list of tables**.

Put $r=\max(\{1\}\cup\{\operatorname{arity}(R):R\in L\})$. The support of a tuple is the set of its distinct entries. A fact means a true relation instance, and its support is the support of its tuple. For a nonempty set $e$ of size at most $r$, its label comprises the truth values of all relation instances of support **exactly** $e$. A diagram is determined by these labels.

## 2. Ordered local maps and minimal images

Use an auxiliary total order on each finite set, not part of $L$ or of equivalence. Let $\mathcal A(I)$ be the diagrams of the age on a finite ordered index set $I$. A **global local map** $f$ consists of maps $\mathcal A(I)\to\mathcal A(I)$ commuting with ordered relabelling and restriction to all subsets. In particular the output label on $e$ is a function only of the ordered input diagram on $e$. We say $f$ is admissible if $D\sim f(D)$ always. These maps form a finite monoid: the tables on ordered sets of size at most $r$ suffice. The identity belongs to the monoid.

Choose an admissible map minimizing
$$
 \sum_{n=1}^r \big|f(\mathcal A([n]))\big|.
$$
Some positive power is idempotent in the finite monoid, and passing to it cannot increase any summand. Denote the resulting minimal idempotent by $\rho$. Put
$$
 \mathcal D(I)=\rho(\mathcal A(I))=\{D\in\mathcal A(I):\rho(D)=D\}.
$$
This is hereditary for the induced order. We call its members reduced. No amalgamation assumption on $\mathcal D$ will be used, nor do we assume that it is closed under changing the order on a diagram.

Every admissible global local endomap $h$ of $\mathcal D$ is bijective on each $\mathcal D(I)$. In fact $h\rho$ is defined on the whole of $\mathcal A$, is local, and is admissible by transitivity. Minimality implies that $h$ maps each reduced set of diagrams on at most $r$ indices onto itself. There it is also injective, hence on larger sets it is injective by restriction. The larger sets of diagrams are finite too.

A **supported rule with $l$ marks**, $0\le l\le r$, acts on $\mathcal D(I)$ for each ordered $I$ with a marked $l$-subset $L_0$. Mark positions are distinguished by their relative order. It has the following requirements.

1. It is an endomap on **all** of $\mathcal D(I)$ and sends every diagram to an equivalent one.
2. It is natural for ordered relabelling of marked sets and for restriction to subsets containing $L_0$.
3. It leaves the label on $e$ unchanged whenever $L_0\not\subseteq e$.

Thus the rule is given by finite tables: on affected supports $e$ one needs only the diagram on $e$ and the positions of the marks inside it. All interleavings of the marks and unmarked vertices are included.

**Lemma 1 (serial composition).** Every supported rule is a bijection on each finite set of reduced diagrams with the given marks. Its inverse is itself a supported rule.

**Proof.** On each finite ordered $I$ apply the rule in succession at **every** $l$-subset in lexicographic order, once per subset. For $l=0$ there is one step. Restricting this pass to $T\subseteq I$ drops steps whose marks are not contained in $T$, by property 3, and the other steps commute with restriction by property 2. The surviving order is exactly the lexicographic order on $T$. Hence the pass is an admissible global local endomap of $\mathcal D$. Admissibility follows by transitivity; composing the pass with $\rho$ on the input gives precisely a global admissible map on the original age as above.

On a fixed $I$, every constituent is a total endomap of the **same finite set** $\mathcal D(I)$. The cardinality of the image of the composite is at most that of each constituent. Thus even if the steps interact or fail to commute, bijectivity of the pass forces each step to be bijective. Property 2 passes to the inverse by commuting the restriction equation with the two bijections inverted; property 3 passes to the inverse as well, and equivalence is symmetric. $\square$

## 3. Canonization over constants, before interleaving

Fix reduced $A\sim B$ on a finite ordered set $F$. By a raw input we mean an arbitrary $D\in\mathcal A$ on $F\sqcup O$ extending $A$, where the outside set $O$ is finite and ordered. Crucially, $D$ is **not** required to be reduced. Initially there is no ordering between $F$ and $O$.

**Lemma 2.** There is a simultaneous choice of diagrams $Y^0(D)\sim D$ extending $B$ on $F$, such that for each $U\subseteq O$, the restriction of $Y^0(D)$ to $F\sqcup U$ depends only on the input on $F\sqcup U$ with the order on $U$. The dependence is natural for ordered relabellings of the outside vertices.

**Proof.** Encode structures extending $A$ by a finite relational language on $O$: in each relation of $L$ substitute named members of $F$ in any of its positions, keeping at least one outside argument, and record the resulting predicate on outside arguments. This records all facts other than the fixed ones on $F$. The resulting class is hereditary and has free amalgamation. In fact its free amalgam corresponds to the free amalgam of the original extensions over $F$ together with the common outside indices. It has the joint embedding property by the same argument.

All orderings of this outside class form a Ramsey class by [NR], specifically the formulation [EHN, Theorem 1.2]. For $m\ge r$, take a finite ordered member containing a copy of every member of size at most $m$, possible by joint embedding and free ordering. Apply the Ramsey property successively for all ordered patterns of sizes $1,\ldots,r$, with finitely many colours coding all possible output diagrams on a copy together with $F$. This gives a larger member in which arbitrary such colourings have a copy of the chosen member homogeneous for each pattern. One can build the Ramsey witnesses backwards and take homogeneous copies forwards.

Use (1) on the larger input and colour by restrictions of that output. On the homogeneous copy the output gives a table on every ordered pattern of size at most $r$, specifying in particular all output facts whose outside support is exactly that pattern's domain. This defines an equivalent output, extending $B$, for every size at most $m$ by restriction to the corresponding copies. With $F$ fixed there are finitely many tables independently of $m$. One works for arbitrarily large $m$, proving the assertion. $\square$

Now allow **every** total order on $F\sqcup O$ extending the two separate orders. Call such an order an interleaving. Use the very same raw choice $Y^0(D)$ for all interleavings and then set $Y=\rho(Y^0(D))$ in the chosen total order. The following properties hold and will be maintained during corrections.

* $Y$ is reduced and $Y\sim D$.
* **Locality with hidden data.** For each support $e=H\sqcup V$ with $H\subseteq F$, $V\subseteq O$, the output label on $e$ uses only the raw diagram on $F\sqcup V$ and the order restricted to $e$, with $F$ and its own order fixed as parameters. In particular it does not use where $V$ lies relative to vertices of $F\setminus H$. These rules are natural under ordered renaming of outside indices.

Indeed the first projection uses no interleaving and $\rho$ looks only at $e$ for the label there. The second property applies also to every label of the restriction to $e$. In particular the output on $F$ is fixed, initially $B$.

## 4. Normalization by hidden supports

We prove that by postcomposing with supported rules on the entire ordered $F\sqcup O$ we can obtain
$$
 Y(e)=D(e)\quad\text{whenever }D|_e\text{ is reduced}.                \tag{2}
$$
This must hold on every raw input and every interleaving. Here $Y(e),D(e)$ denote labels on exact support $e$. The choice of which rules to apply may depend on the raw input; the rules themselves are genuine supported rules of §2, admissible on all reduced diagrams in all interleavings. On $F$ the resulting change of $B$ will thus be a product of supported rules. Since $D|_F=A$ is reduced, (2) will finish the proof.

Process subsets $J\subseteq F$ of size at most $r$ in order of increasing size, including $\varnothing$. At the step for $J$ we arrange (2) on all supports of the form $J\sqcup V$. All corrections in this step will be supported on marks including $J$, so they cannot disturb an earlier step. In particular at entry, (2) holds for all supports whose constant part is a proper subset of $J$.

For $V\subseteq O$, define the **active set**
$$
 S_J(V)=\bigcup\{\operatorname{supp}(a)\cap O:
   a\text{ a fact of }D|_{F\sqcup V},\
   \operatorname{supp}(a)\cap(F\setminus J)\ne\varnothing\}.
$$
It is a subset of $V$. Facts entirely on $F$ contribute nothing. For $X\subseteq V$ one has $S_J(X)\subseteq S_J(V)$, and if $S_J(V)=X$ then $S_J(X)=X$. Indeed every contributing fact for $V$ already has all its outside indices in $X$.

At $J$ process $t=0,1,\ldots,r-|J|$ in increasing order, aiming for (2) on $e=J\sqcup V$ with $|S_J(V)|=t$. Assume it for all smaller active sizes.

### 4.1. A supported rule for one pattern

Consider $t$ formal outside marks $X$, an interleaving on $J\sqcup X$ extending the order on $J$, and a raw pattern $W\in\mathcal A$ on $F\sqcup X$ extending $A$, with $S_J(X)=X$ computed in $W$. The order on $X$ is that of its marks. There is no need to specify the positions of $X$ relative to $F\setminus J$. The marked core is $L_0=J\sqcup X$, identified with the $|J|+t$ ordered marks of a supported rule. In particular if $J=X=\varnothing$ there are no marks and $W=A$.

Define an operation on an **arbitrary reduced** input $C$ on an ordered set with just these marks, written $J\sqcup X\sqcup Z$. Use the identity unless
$$
 C|_{J\sqcup X}=W|_{J\sqcup X}.                                      \tag{3}
$$
When (3) holds, form a raw input $\widehat D$ on $F\sqcup X\sqcup Z$ by freely amalgamating $W$ and $C$ over $J\sqcup X$. Take a new copy of the missing constants $F\setminus J$. No fact meets both these missing constants and $Z$. This amalgam belongs to the age. Choose any order extending both that of $F$ and the given one on $J\sqcup X\sqcup Z$; one exists since they agree on $J$. Apply the current output rule of §3, including corrections already made, and return
$$
 R(C)=Y(\widehat D)|_{J\sqcup X\sqcup Z}.
$$

This defines a supported rule, for the following reasons.

* The output is in $\mathcal D$ by heredity. It is equivalent to $C$ by restriction of $\widehat D\sim Y(\widehat D)$. The fallback identity has the same two properties. This verifies a total endomap on **every** reduced diagram; we do not assume that reduced diagrams themselves admit free amalgamation.
* For a label on $e=H\sqcup V$ in this visible set, $H\subseteq J$, $V\subseteq X\sqcup Z$, the raw data on $F\sqcup V$ are determined by $W$ and the visible input, and the order on $e$ is already given. Locality with hidden data therefore makes the answer independent of the positions of the fresh copy of $F\setminus J$. Restricting to any subset containing the marks preserves the test (3) and the relevant free amalgam, and commutes with the rule. All interleavings of unmarked vertices with the marks are allowed.
* When $H$ is a proper subset of $J$, (2) holds on $e$ by the earlier outer steps since $\widehat D|_e=C|_e$ is reduced. When $H=J$ but $X\not\subseteq V$, we have $S_J(V)\subseteq V\cap X$ in the free amalgam. Hence its size is less than $t$, so (2) holds by the earlier inner steps. These are exactly the supports not containing the marks.

By Lemma 1, $R^{-1}$ is also an admissible supported rule. This conclusion applies even if there are unequal numbers of available upper labels in different lower contexts. It does not assume that the original map in Lemma 2 is invertible.

### 4.2. Correcting all occurrences

On the actual ordered set $F\sqcup O$, run through the $t$-subsets $X\subseteq O$ in lexicographic order. If $S_J(X)=X$, apply to the current reduced output the inverse just obtained, selecting the rule using $W=D|_{F\sqcup X}$ and the given relative order on $J\sqcup X$. Its marks are $J\sqcup X$; **every other index of $F\sqcup O$, including the remaining actual constants, is unmarked**. Compute the entire list of inverse rules from the output rule at the beginning of this $t$-step, not from partly modified rules.

Every correction preserves reduction and equivalence. The locality with hidden data of §3 persists. Indeed the label on $e=H\sqcup V$ can be affected only if $J\subseteq H$ and $X\subseteq V$. The selection then uses just the raw data on $F\sqcup V$ and order on $e$. By Lemma 1 the inverse action on $e$ reads only the current diagram on $e$ and the indicated positions of the marks; its domain does not depend on the positions of any unmarked points outside $e$. To obtain the entire restriction to $e$ one drops all steps not contained there, and takes the remaining $X$ in the lexicographic order inherited from $V$. Thus even after serial composition no excluded gap information has entered the rule.

Consider a target $e=J\sqcup V$ with $D|_e$ reduced. Every potentially acting $X$ satisfies
$$
 X=S_J(X)\subseteq S_J(V).
$$
If $|S_J(V)|<t$, none acts. If $|S_J(V)|=t$, there is exactly one eligible $X$, namely $S_J(V)$. For this choice the actual raw diagram on $F\sqcup V$ is **exactly** the free amalgam of $W=D|_{F\sqcup X}$ and $D|_e$ over $J\sqcup X$: by definition of the active set there is no fact meeting both $F\setminus J$ and $V\setminus X$. Therefore (3) holds for $C=D|_e$ and the previous output restricted to $e$ is precisely $R(C)$. Its inverse restores $C$. This proves the inner induction and then the outer induction, establishing (2).

## 5. Finite determination of the overgroup

Take $O=\varnothing$. We have sent $B$ to $A$ by a product of supported rules with at most $r$ marks, acting on reduced diagrams on $F$. Conversely every such product sends a diagram to an equivalent one by admissibility. For arbitrary diagrams on a common finite index set, order the indices in any one way, apply $\rho$ to both diagrams and test whether their reduced images lie in the same orbit under those rules. This is equivalent to $\sim$ by transitivity and the argument just given.

The table of $\rho$ and the set of all admissible supported rule tables on its image thus determine $K$. There are only finitely many possibilities, independently of the age within this language: each global output label is determined on an ordered diagram of size at most $r$, and the same is true of a supported output label with a subset of its at most $r$ positions distinguished. Unused table entries can carry a special undefined symbol. Taking the number of global tables times the number of subsets of supported tables gives a bound depending only on $L$. For each fixed age one uses only the entries on diagrams that occur. No effective test of admissibility from a presentation of an arbitrary age is asserted. $\square$

## 6. A two-arity test

Take a random graph with an independent unary predicate $P$. Retain $P$ and the parity of the three edges on each triple inside $P$. On finite diagrams this gives equality of $P$ and vertex switching on the graph induced on $P$, with other edges immaterial. Indeed zero triple parity for a difference array on $P$ gives $d_{uv}=b_u+b_v$ by anchoring at one point (the sizes below three also work). Partial maps obeying this test extend in either direction by choosing the new vertex coefficient and using the free graph extension property, so the test describes tuple orbits.

An admissible minimal retraction keeps the edges on $P$ and erases the others. On $P$-pairs a global local rule must keep both bits, by testing all-zero and all-one triangles; unaries must be preserved. Thus this is minimal. The reduced palette has two choices on $P$-pairs and only one elsewhere.

For a concrete local output with a hidden tag, fix $p\in P$ among the constants and switch inside $P$ at each outside vertex $x\in P$ for which the raw edge $px$ is present. Erase non-$P$ edges. The choice at $x$ uses information which can be invisible on a pair $xy$. At $J=\varnothing$ the default free extension produces no such switches. The one-active-vertex rule switches at its mark if the marked pattern calls for it. It acts on every $P$-pair through that mark, including pairs with actual constants when the inverse is used, for **all** interleavings of $p$ with the outside vertices. It never tries to invert erasure on a non-$P$ pair: inversion is on the reduced set. In this simple example the switches commute; the proof of Lemma 1 and the unique eligible set in §4.2 require no such commutation.

## References

* [T91] S. Thomas, [Reducts of the random graph](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/reducts-of-the-random-graph/CACCC61310D1164F82FC166F55D3EE42), *Journal of Symbolic Logic* 56 (1991), 176–181.
* [T96] S. Thomas, [Reducts of random hypergraphs](https://doi.org/10.1016/0168-0072(95)00061-5), *Annals of Pure and Applied Logic* 80 (1996), 165–193.
* [BB] M. Bodirsky and B. Bodor, [Structures with not too fast unlabelled growth](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/structures-with-not-too-fast-unlabelled-growth/F96E4D6688BE25AA1DFF82321B12AA49).
* [B] B. Bodor, [Classification of $\omega$-categorical monadically stable structures](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/classification-of-omega-categorical-monadically-stable-structures/5511A2BD8D0094442186848A1BF84978).
* [FL] [Finite-length permutation modules for free-amalgamation structures of arbitrary arity](https://hexagonmath.org/pdf/2611.00356v1#page=4), especially p. 4 on the relation to Thomas's conjecture.
* [NR] J. Nešetřil and V. Rödl, *Partitions of finite relational and set systems*, Journal of Combinatorial Theory, Series A 22 (1977), 289–312.
* [EHN] D. M. Evans, J. Hubička and J. Nešetřil, [Ramsey properties and extending partial automorphisms for classes of finite structures](https://arxiv.org/pdf/1705.02379#page=3), Theorem 1.2.
* [HK] J. Hubička and M. Konečný, [Twenty years of Nešetřil’s classification programme of Ramsey classes](https://arxiv.org/pdf/2501.17293#page=42), §6.4.1.
