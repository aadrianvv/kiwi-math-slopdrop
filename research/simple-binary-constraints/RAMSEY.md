# Finitely bounded Ramsey expansions in the binary simple case

Research draft. Proposed proof, pending independent review.

## 1. Theorem

**Theorem.** Let $M$ be countably infinite and homogeneous in a finite relational language of arity at most two, with simple first-order theory. Then $M$ has an expansion by finitely many relations, including a linear order, which is homogeneous, finitely bounded and Ramsey.

This gives the binary simple case of the Ramsey expansion conjecture [B, Conjecture 1.1; BPT, Problem 27 in the linked version]. The expansion need not be binary or simple. In particular one can apply [BPT, Theorem 1] to fixed finite-signature first-order reducts. The result concerns the ordinary structural Ramsey property, not big Ramsey degrees. It does not assume monadic NIP or a free amalgamation age.

For relational structures we use induced embeddings. Homogeneity means that every isomorphism of finite substructures extends to an automorphism. Finitely bounded means that the age, the class of finite substructures up to isomorphism, is given by excluding a finite list of finite induced substructures. A class is Ramsey if, for any $A,B$ in it and any positive integer $c$, some $C$ in the class has the following property. For each $c$-colouring of embeddings $A\to C$ there is an embedding $B\to C$ for which all compositions $A\to B\to C$ are the same colour. A structure is Ramsey if its age is.

The proof uses a class of ordered finite **atlases**, whose vertices are coordinate nodes with real tuples witnessing them. We will use a set-valued unary function listing all strict predecessors of a node. Its embeddings preserve the whole set of values, so substructures of atlases are on downsets. The eventual expansion on the original domain is purely relational, with all induced substructures allowed. We use [EHN, Theorem 1.3] for an ambient ordered class with a function, not for the atlas class directly.

## 2. Inputs and a strong-type fact

Work in a sufficiently saturated homogeneous monster of the theory of $M$, with imaginaries. Write $\bar A=\operatorname{acl}^{\rm eq}(A)$ and use $\perp$ for nonforking. A strong type over $A$ means a type over $\bar A$. Parameter sets will be finite unless closures are indicated. Here are the inputs from [K, §§2–3], with [D] for the underlying coordinatization.

* The theory is $\omega$-categorical, with quantifier elimination on real tuples, supersimple of finite SU-rank. For finite tuples of fixed sorts only finitely many types occur over $\bar A$, uniformly if $A$ has bounded size and the sorts involved range over fixed finite lists. Only finitely many elements of a given sort belong to $\bar A$. See [K, Facts 2.1 and 2.4].
* We use symmetry, extension, transitivity, base monotonicity, invariance under algebraic closure and the independence theorem [K, §2.3]. For $U\perp_A V$, nonforking types over $\overline{AU},\overline{AV}$ agreeing on $\bar A$ admit a common realization independent of $UV$ over $A$. One uses the usual theorem over an algebraically closed base: the enlarged sides are still independent. Equivalently, finitely many parameters in the two closures isolate the relevant strong types, so the finite-side version with those parameters included suffices. Iteration applies to finitely many independent sides.
* Use [K, Assumption 3.3] with the real domain as $U$. Its coordinate set $C_r$ uses finitely many imaginary sorts. Ignore globally algebraic coordinates, and identify interalgebraic coordinates into **nodes**. A node in formulas involving algebraic closure or independence is represented by any one member. Put $u\le v$ if $u$ lies in the algebraic closure of $v$. For a tuple $a$ of real elements or coordinates, let $D(a)$ be the set of nodes among $\bar a\cap C_r$. We have [K, Fact 3.5 and Lemma 3.7]
$$
D(ab)=D(a)\cup D(b),\qquad
\bar a=\overline{D(a)},\qquad
a\perp_c b\ \Longleftrightarrow\ D(a)\cap D(b)\subseteq D(c). \tag{1}
$$
The set $D(u)$ for one node is its principal downset; put $P(u)=D(u)\setminus\{u\}$. Each finite downset $S$ satisfies $D(S)=S$. In particular $u\notin\overline{P(u)}$.

**Lemma 1.** Let $A\subseteq B$ be finite real sets. For real tuples $x,y$, if
$$
x\equiv_B y,\qquad x\equiv_{\bar A} y,\qquad x\perp_A B,
$$
then $x\equiv_{\bar B} y$.

**Proof.** First assume $x\perp_A y$. Build arbitrarily long finite independent lists $x_1,\ldots,x_m$ over $A$ with $(x_i,x_j)\equiv_{\bar A}(x,y)$ for $i<j$. Start with $x_1=x$. Transport the type of $y$ over $\bar A x$ to each earlier term by automorphisms over $\bar A$, and use the iterated independence theorem to append a term. Next, for $b$ enumerating $B$, transport the type of $b$ over $\bar A x$ to each $x_i$. Again these types agree on $\bar A$ and do not fork over $A$. Amalgamate them and move the resulting copy of $b$ back to $b$ over $\bar A$. All list members now have the type of $x$ over $B$.

For large $m$ two of these members have the same strong type over $B$. Their forward pair has the type of $(x,y)$ over $B$: by binarity and quantifier elimination the two individual types over $B$ and the pair type over the empty set suffice. An automorphism over $B$ preserves equality of strong types over $B$. This gives the claim in the independent case. For the general case take $z\equiv_{\bar B}x$ independent of $xy$ over $\bar B$. Then $z\perp_A Bxy$ by transitivity; apply the independent case to $x,z$ and to $z,y$. $\square$

## 3. Systems of witnesses and the facet lemma

For each coordinate sort fix a definable quotient presentation on a finite real power or definable subset thereof. A witness for $u$ is a real tuple $x_u$ with a tag specifying one of these quotient maps, whose image represents $u$. Tags are remembered separately in all lists. Fix an integer $b\ge1$ bounding $|D(a)|$ for any single real element, any node or any one witness tuple. This is possible by finite sorts, bounded lengths and $\omega$-categoricity.

A **system** consists of a finite downset $S$ of nodes, a linear order on $S$ (independent of the partial order), and witnesses such that
$$
D(x_u)=D(u)\ \dot\cup\ Q_u,\qquad Q_u\cap S=\varnothing,
\qquad Q_u\cap Q_v=\varnothing\quad (u\ne v).
\tag{2}
$$
For an ideal (downset) $A\subseteq S$ write $B_A$ for the concatenation of all $x_u$, $u\in A$, in the linear order, and $H_A=\overline{B_A}$. We allow $A=\varnothing$. For ideals $A,C$,
$$
D(B_A)\cap D(B_C)=D(B_{A\cap C}),\qquad
B_A\perp_{B_{A\cap C}} B_C,\qquad H_A\cap H_C=H_{A\cap C}. \tag{3}
$$
The first assertion follows from (1)–(2), the second from (1), and the third from independence of algebraic closures (a shared element would be independent from itself over $B_{A\cap C}$). A witness $x_u$ for a maximal $u$ is independent of all other witnesses over $P(u)$, again by (1)–(2).

Compare two systems on the same abstract ordered partial order, using primes on the second one. Maps carrying real witness lists always respect the indices and tuple positions. Call maps $H_A\to H'_A$ **coherent** if they are elementary bijections carrying $B_A$ to $B'_A$ and agree by restriction whenever their ideals are nested.

**Lemma 2 (facets).** Assume $S$ has at least two maximal elements, the two full real witness lists have the same type, and coherent maps $\theta_A:H_A\to H'_A$ are given for all proper ideals. Their union is elementary, so it extends to an elementary bijection $H_S\to H'_S$ carrying the real lists to one another.

**Proof.** The union is a map by (3); it includes the real lists. A facet is an ideal $A=S\setminus\{a\}$ for a maximal $a$. Every proper ideal lies in a facet. It suffices to transport arbitrary finitely many elements of each $H_A$ for the facets, in addition to the real lists.

For each facet $A$, in succession, choose a real tuple $y_A$ coding its specified finite list of imaginaries by fixed definable maps. By extension take $y_A$ independent over $B_A$ of the full real list and all earlier $y_C$: the codes are algebraic over $B_A$, so one can choose over $H_A$. The auxiliary tuples are thus independent over $B_S$. We construct $y'_A$ successively so that

1. its strong type over $B'_A$ is the transport by $\theta_A$ of the strong type of $y_A$ over $B_A$;
2. the entire real diagram with the full witness list and the auxiliary tuples constructed so far matches;
3. the primed auxiliary tuples constructed so far are independent over $B'_S$.

To add $y'_A$, consider any other facet $C=S\setminus\{c\}$. The type of $x_a$ over $H_A$ is transported to that of $x'_a$ by $\theta_A$. If $C$ was processed earlier the same holds for the pair $(x_a,y_C)$ and its image. Here is the verification for both assertions. Write $w=x_a$ or $w=(x_a,y_C)$, respectively. Then
$$
w\perp_{B_{A\cap C}} B_A
$$
by (3), the inclusion of $x_a$ in $B_C$, and the independence used to choose $y_C$. The strong type of $w$ over $B_{A\cap C}$ is transported correctly by the restriction of $\theta_C$, by construction. This equals the restriction of $\theta_A$. The ordinary type over $B_A$ is correct by the full real diagram. Extending $\theta_A$ to an automorphism and using Lemma 1 on its image of $w$ proves the assertions.

Thus for each earlier $C$ we can transport $y_A$ by an automorphism extending $\theta_A$ and matching $x_a,y_C$. We obtain prescriptions over $B'_S y'_C$ independent over $B'_A$. They all have the same ordinary type on the full real list $B'_S$ and the same strong type over $B'_A$. By Lemma 1 they have the same strong type over $B'_S$. Since earlier $y'_C$ are independent over $B'_S$, amalgamate the prescriptions by the independence theorem, keeping independence over $B'_S$. If there are no earlier facets, just transport using the assertion about $x_a$ alone; another facet exists. This achieves 1–3: in 2, matching all individual earlier auxiliary sides suffices by binarity. The resulting map on the real tuples is elementary by quantifier elimination. By 1 the desired codes are transported exactly, so the finite tests for elementarity of the union all succeed. $\square$

## 4. A finite record of algebraic parameters

Set $h=2b$. For each ideal $A$ of size $s\le h$ we will keep an enumerated finite list
$$
L_A=H_A\cap\{\text{elements of selected sorts }\mathcal S_s\}.
$$
List each sort in its own block in an arbitrary order without repetitions. The finite choices of sorts below include the real sort. Fix the same concrete enumeration $L_\varnothing$ throughout. A **record** for nonempty $A$ of size at most $h$ specifies the complete parameter-free type, with positions identified, of
$$
\left(B_A,\ (L_D)_{D\subseteq A,\ D\ {\rm ideal}}\right).
\tag{4}
$$
Index the subideals using the linear order on $A$. There are only finitely many possible records. The record includes the facts relating the named lists to one another, not just their individual types.

Choose the sort lists so that:

* For $|A|\le b$, every strong type of one real witness over $B_A$ is isolated over $L_A$ together with $B_A$, among types over $H_A$.
* For $1\le |A|\le h$, the type of $(B_A,L_A)$ over
$$
H^-_A=\bigcup_{D\subsetneq A,\ D\ {\rm ideal}} H_D
$$
is isolated using only the lists $L_D$ and witnesses $B_D$ of proper subideals, among types over $H^-_A$.

For the first requirement a finite set of parameters suffices because there are only finitely many strong types for each of the bounded witness lengths. Include all sorts of such parameters. For the second, proceed downwards in size from $h$. Once $\mathcal S_s$ has been fixed, there are only finitely many types of the indicated finite tuple over $H_A$, thus also over the subset $H^-_A$. Choose finite isolating parameters from that subset and include their sorts in the lists for the corresponding **smaller** sizes. All choices can be made uniformly: there are only finitely many abstract indices and parameter-free types of the bounded real witness lists and the selected enumerations at each size. Transport the choices from representatives. The sets $H_D$ and their unions are transported along with the respective real subtuples. Taking all elements in the selected sorts avoids any requirement of definably choosing isolators.

An **atlas** retains the ordered set of nodes, the predecessor function $u\mapsto P(u)$, the witness tags and full atomic real diagrams of individual witnesses and pairs of witnesses, and the records (4) for all nonempty ideals of size at most $h$. It is required to arise from a system and lists as above. These data form a finite language: use colours on vertices and pairs, and for each $s\le h$ colour the increasing $s$-tuples enumerating ideals by their record, leaving all other $s$-tuples uncoloured. Embeddings preserve the function exactly and are induced on relations. The list at the empty ideal is fixed, not a choice of a nullary colour. Concretely, two isomorphic atlases have matching ordinary full witness type by binarity. We identify corresponding nodes whenever comparing them.

**Lemma 3 (lifting records).** An isomorphism of atlases lifts to coherent maps on $H_A$ for all ideals $A$, matching the listed elements position by position whenever $|A|\le h$.

**Proof.** Start with the identity on $H_\varnothing$ and proceed by increasing size. At nonempty $A$ with several maximal nodes the previously chosen maps have elementary union by Lemma 2 on $A$. With just one maximal node $v$, the union is simply the map on $H_{P(v)}$; in this case $A=D(v)$ has size at most $b$. In either case with $|A|\le h$, extend this elementary union to send $(B_A,L_A)$ to the prescribed image: the second isolation requirement and record (4) give exactly the required type over the union. An automorphism extending this map carries $H_A$ onto $H'_A$. For $|A|>h$ there are several maximal nodes and no new list; Lemma 2 suffices. All maps so chosen are coherent, since intersections are covered by (3). $\square$

## 5. Completion from compatible pieces

**Lemma 4.** Suppose a finite linearly ordered set is covered by subsets, each carrying an atlas with that linear order restricted. Suppose the predecessor function agrees on overlaps, with all predecessors inside each piece containing a node, and the induced atlases agree on overlaps. Then there is an atlas on the whole set inducing every given one.

**Proof.** The predecessor sets give a partial order, since all predecessors and their own predecessors are already in a single piece containing the upper node. Thus the pieces and their intersections are ideals. We use induction on the number of nodes, with the empty case understood. Choose a maximal node $v$, put $P=P(v)$, and complete after deleting $v$ from all pieces. Fix a concrete realization of this earlier atlas with all its lists.

For each piece containing $v$, let $R$ be that piece without $v$, so $P\subseteq R$. By Lemma 3 its atlas on $R$ can be transported onto our realization of $R$, matching all recorded lists. Extend the resulting elementary map on $H_R$ to an automorphism. The image of that piece's witness for $v$ gives a prescription over $H_R$ for a real tuple $x$ with the specified tag. It is independent of $B_R$ over the nodes $P$, by (1) and (2). All the prescriptions give the same strong type over the real list $B_P$: the record on $D(v)$ is common, the lists $L_P$ have been aligned, and the first isolation requirement of §4 applies. The prescriptions also agree in ordinary real diagram on every pairwise overlap, by the overlap of the pieces. In particular their marked nodes have precisely the common predecessors $P$.

Here is the simultaneous gluing, including when there are many pieces. Suppose the prescriptions for some of the pieces have been realized with a tuple independent over $P$ of $B_U$, where $U$ is the union of their earlier ideals. Before adding the prescription on $R$, the two tuples agree in ordinary type over $B_{U\cap R}$: each previously prescribed witness in this intersection belongs to a piece overlapping the new one, and all relations are binary. The tuples agree in strong type over $B_P$, and both are independent of $B_{U\cap R}$ over $B_P$ because $P\subseteq H_P$ and $B_P$ belongs to the common real context. By Lemma 1 they agree in strong type over $B_{U\cap R}$. By (3) the sides are independent over that context. The independence theorem combines the prescriptions, preserving independence of the new tuple over the common context, hence over $P$ by transitivity. Iteration and nonforking extension give a witness $x_v$ independent of **all** earlier witnesses over $P$. Its node is fresh, and all extra coordinates outside $P$ are fresh by (1). Thus (2) holds for the enlarged system and the ordinary diagrams on all prescribed pieces are right.

It remains to choose lists on the ideals containing $v$. Handle nonempty ideals $A$ of size at most $h$ containing $v$ in increasing order of size. If $A$ is in no prescribed piece, choose its list arbitrarily: no larger prescribed ideal contains it. Otherwise take an original piece containing $A$ and compare its system on $A$ with the one constructed. On all proper subideals the records agree by induction. We can therefore produce coherent maps on their full algebraic closures, by the induction of Lemma 3 stopping just before $A$. If $A$ has at least two maximal nodes, Lemma 2 gives a simultaneous transport of all these maps together with $B_A$. If $v$ is the unique maximal node, $A=D(v)$ and the chosen map on $H_P$ matches the strong types of the two $v$-witnesses: it matches $L_P$ and $B_P$, and we arranged this strong type at the prescription step. Thus it too extends to transport $B_A$. In either case take the image of the piece's list $L_A$ by a transport extending to an automorphism. This realizes the full record on $A$. Every piece containing $A$ prescribed the same record on it. This finishes the induction. $\square$

In particular atlases have joint embedding and strong amalgamation: place the pieces on the disjoint union over the common ideal, extend their linear orders to a common one, and use the lemma. They are hereditary under closed substructures. Arbitrarily large systems exist by starting with a minimal node, which is nonalgebraic, and successively choosing witnesses for copies independent of everything earlier over the empty set. A minimal node exists since the real domain is infinite, (1) holds, and principal downsets are finite.

**Lemma 5.** The class of atlases is Ramsey.

**Proof.** Apply [EHN, Theorem 1.3] to the class of all finite structures in the same language without the order, with a freely added linear order. The unordered ambient class has free amalgamation: for the single unary set-valued function the values are simply kept on each side, and there are no cross relations. This supplies an ambient Ramsey witness for the two given ordered atlases. In this witness take the union of the images of the larger atlas under all embeddings. Two images intersect in a closed set and agree there, by the embedding convention. Retain only the prescribed pieces and the common order. Complete by Lemma 4, so every one of those images is preserved.

Any colouring on the completion gives a colouring of embeddings of the smaller atlas in the ambient witness that factor through such an image; give all other embeddings a dummy colour chosen from the same palette. The ambient Ramsey conclusion on one of the larger images transfers to the completion. $\square$


## 6. Decoding the real structure

Let $W$ be the countably infinite homogeneous limit of the atlases, with embeddings as above. To recall the construction, there are only countably many isomorphism types of finite atlases and embeddings between them. Build a growing chain of finite atlases, using amalgamation to meet all requests that a given embedding of an atlas into a stage extend along a given finite atlas embedding. Dovetail the requests from all stages. This gives the extension property over every finite closed set of the union. Finite sets generate finite closed sets (a union of principal ideals, of size at most $b$ per generator); the extension property gives homogeneity on finite closed sets by back-and-forth.

For an atlas $S$ with a concrete realization, the output $\mathcal X(S)$ should consist of all real elements in $\bar S$, **not** all real elements in $H_S$. Code such an element $y$ by
$$
(A,i),\qquad A=D(y),\quad i=\text{index of }y\text{ in the real block of }L_A.
\tag{5}
$$
Indeed $A\subseteq S$ is an ideal of size at most $b$ and $y\in\bar A\subseteq H_A$. Conversely keep exactly the slots $(A,i)$ with $D(y)=A$ at that index, so that a real element has exactly one code.

These decisions use only the atlas. For nonempty $A$ the record (4) indicates which nodes are marked by the witnesses and which real element occurs at the indicated position, up to elementary transport. Thus it determines the test $D(y)=A$, including the requirement of no additional coordinates. For $A=\varnothing$ we use the fixed list. Likewise the original relations on two outputs are read on the union of their supports, an ideal of size at most $h$, by (4), with the same empty-set convention. In particular atlas embeddings induce embeddings on outputs by transporting the support and retaining the index. The codes and their relations agree under restriction to every ideal. This defines $\mathcal X(W)$ by taking the union over all finite ideals of $W$.

**Lemma 6.** The original-language structure $\mathcal X(W)$ is isomorphic to $M$.

**Proof.** Each finite diagram of outputs occurs in $M$, by the finite-ideal description and elementarity. We show the one-point extension property for all finite diagrams from $M$ over tuples of old outputs. Let $I$ be the union of the supports of the old tuple. Realize this finite atlas concretely in the monster. The prescribed new element $z$ exists over the old real tuple there, by quantifier elimination and the assumption on the prescribed diagram.

If $D(z)\subseteq I$, it is already an output on $I$. Otherwise let $u$ be a minimal element of $D(z)\setminus I$, so $P(u)\subseteq I$. Choose a representative $e$ of $u$. By nonforking extension move $(e,z)$ over $\bar I$ so that $e\perp_I B_I$, keeping the notation for the moved elements and node. This fixes all old outputs, all nodes of $I$ and the predecessor set $P(u)$. The intersection $D(e)\cap I=P(u)$ gives $e\perp_{P(u)} I$ by (1), so $e\perp_{P(u)} B_I$. Choose a real witness $x$ of $e$ independent of $B_I$ over $e$ (one can include $\bar e$ in the base). Then $x\perp_{P(u)} B_I$ by transitivity. Hence
$$
D(x)\cap D(B_I)=P(u).
$$
In particular the node $u$ is not among the private coordinates of any earlier witness. Adjoin it with witness $x$, extend the linear order and choose the lists for all new small ideals. This gives an atlas extending the one on $I$ by (2). There is no requirement involving the new witness and the as yet unrealized output $z$ beyond its marked node.

Replace $I$ by this larger ideal. The number of missing nodes of $D(z)$ has decreased by one, since the move over $\bar I$ before adjoining $u$ preserved the old incidence. Iteration gives a finite atlas extension with the prescribed one-point diagram in its output. Embed this extension into $W$ over the initial $I$. Thus every such diagram is realized in $\mathcal X(W)$. This countable structure is isomorphic to $M$ by back-and-forth, using homogeneity of $M$ in the other direction. $\square$

## 7. The expansion, its Ramsey property and finite bounds

Expand $\mathcal X(W)$ by the following finite relational data.

* Give each output a unary label specifying its support size and slot index. Refer to the elements of its support by their positions in increasing order in the atlas linear order.
* For each atomic atlas predicate and each choice of positions in the corresponding arguments, add the predicate on outputs testing that predicate on the indicated nodes. Include equality of nodes, the linear order and the binary graph of the predecessor function in these tests. A test involving any absent position is false. The number of positions per output is bounded by $b$, and the atlas predicates have arity at most $h$.
* Include explicitly the linear order of the outputs obtained by lexicographically ordering the increasing support lists (proper prefixes first), breaking ties by slot index.

Call the result $M^*$. For a finite substructure $A$ of $M^*$ write $I_A$ for the union of its supports. It is an ideal. Every embedding of such finite substructures induces an atlas embedding of their support unions: equalities make the map well-defined and injective; all atlas relations are tested; every predecessor of a node occurs already in the support list containing that node, so the map is closed. Conversely each atlas embedding on $I_A$ induces an embedding on the outputs of $A$, by (5) and order preservation. In particular the map induced from an output embedding acts on those outputs exactly as the original embedding did. Homogeneity of $W$ now gives homogeneity of $M^*$.

To prove the Ramsey property for $A,B$ in this age, take the atlas Ramsey witness $C$ for $I_A,I_B$ and the specified number of colours, and embed $C$ into $W$. Use all of $\mathcal X(C)$ with its expanded structure as the output witness. A colouring of embeddings of $A$ into it pulls back to one of atlas embeddings of $I_A$ into $C$. A monochromatic copy of $I_B$ induces a copy of $B$ on which all embeddings of $A$ have the same colour, since each embedding of $A$ into $B$ induces the requisite map $I_A\to I_B$. The argument includes empty support unions: output codes then use only the fixed global slots.

Finally let $T$ be a finite candidate structure in this expanded relational language, and suppose every substructure on at most $2h+3$ outputs embeds in $M^*$. We prove that $T$ embeds too. Use the unary labels to form the occurrences $(t,j)$ of the $j$-th support position of $t\in T$. The equality tests give an equivalence relation on occurrences: reflexivity, symmetry and transitivity are checked on at most three outputs. The quotient nodes carry unambiguous atlas relations as given by the positional tests. Independence of representatives uses at most $2h$ outputs for any test, and the linear order axioms use at most three. Tests involving absent positions are false by local embeddability. Every support list is increasing without repetitions.

Each support list is closed under the predecessor graph on this quotient. Indeed the list and any purported additional predecessor are visible on at most two outputs, which embed locally, and a true support list already includes every predecessor. The same argument ensures that the predecessor sets read on any list are the full sets. Hence the unions of the support lists of at most $h$ outputs carry genuine atlases: identify each such union with the corresponding closed ideal via a local embedding. These pieces agree on intersections, including the complete predecessor function. They cover the nodes. Apply Lemma 4. Every tuple of at most $h$ nodes lies in one of these pieces, so the resulting atlas agrees with **all** the specified atlas relations. There is nothing to complete on an empty node set.

Embed this finite atlas into $W$, and use the indicated slot for each of the original outputs of $T$. Each slot is valid by its one-output test; distinct outputs remain distinct and their original relations and order match by the two-output tests. All positional relations agree by the atlas construction. Thus $T$ embeds into $M^*$. Finiteness of the signature gives only finitely many excluded diagrams of size at most $2h+3$ up to isomorphism. This proves finite boundedness and the theorem. $\square$

## References

* [B] M. Bodirsky, [Ramsey classes: examples and constructions](https://assets.cambridge.org/97811074/62502/excerpt/9781107462502_excerpt.pdf#page=3), *Surveys in Combinatorics 2015*, Conjecture 1.1.
* [BPT] M. Bodirsky, M. Pinsker, T. Tsankov, [Decidability of definability](https://dmg.tuwien.ac.at/pinsker/papers/decidability/decidability.pdf#page=15), Theorem 1 and Problem 27 in the linked version.
* [D] M. Djordjević, [Finite satisfiability and $\aleph_0$-categorical structures with trivial dependence](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/finite-satisfiability-and-0categorical-structures-with-trivial-dependence/0D3D7AA5EB5DF7C6331589C2135FFD82), *J. Symbolic Logic* 71 (2006), 810–829.
* [EHN] D. M. Evans, J. Hubička, J. Nešetřil, [Ramsey properties and extending partial automorphisms for classes of finite structures](https://arxiv.org/pdf/1705.02379#page=4), Theorem 1.3 and §1.4.
* [K] V. Koponen, [Binary simple homogeneous structures](https://arxiv.org/pdf/1609.02433), §§2–3, in particular Facts 2.1, 2.4, 3.5, §2.3, Assumption 3.3 and Lemma 3.7.
