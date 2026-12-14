# First-order reduct finiteness for NIP reducts of binary homogeneous structures

> **Verification campaign (2026-12):** VERIFIED-AFTER-REPAIR (internal review) — [report](../../../review/reports/r455.md). This is not peer review or formal verification.

The exact intermediate arguments used below have had independent internal proof reads. They are not established external literature or specialist refereeing.

## 1. Statement and inputs

**Theorem.** Let $M$ be a countable NIP structure which is a parameter-free first-order reduct of a homogeneous structure in a finite binary relational language. Then $M$ has only finitely many parameter-free first-order reducts up to first-order interdefinability.

In particular this gives Thomas's conjecture for **all rosy finitely homogeneous NIP structures**, in arbitrary finite relational arity. More generally it applies to every member of the equivalent classes in the theorem of [Grid] below. No classification of the individual reducts, no assertion about existential interdefinability, and no solution of Thomas's conjecture in general is intended.

Here binary means arity at most two. We may use countable languages, including the language naming every orbit on finite tuples. We work with the usual topology of pointwise convergence and use the standard correspondence for $\omega$-categorical structures between reducts up to interdefinability and closed overgroups of the automorphism group on the same set. A subgroup's closure as a permutation group is determined by its finite tuple orbits.

### Dependencies

We use the following **internally reviewed proof dependencies**, not as established literature:

* **[Grid]**: [The dense-order core class and finite-rank NIP](GRID.md), especially §§2–5, §7 and its appendix. We need the closure-prime calculus, the common orders, the local finite palettes answering tests of arbitrary arity, and the array in the proof of the core theorem. We do not use an extension dropping finite order dimension.
* **[T]**: [Trace coding binary homogeneous NIP structures by one dense order](TRACE-LEMMAS.md), as used by [Grid]. We also adapt its §6 transport argument, giving the details for the circular case here.

The reduction is to a *fixed* binary homogeneous NIP Ramsey structure $B$ on the same domain. Indeed, assume $M$ infinite, the finite case being immediate. The proof in [Grid] §7 gives an interpretation in $(\mathbb Q;<)$ with model-complete core the orbit expansion of $M$. Pull the relations back to the raw domain of words, without quotienting. This changes neither homomorphic equivalence nor the model-complete core, by projection and an arbitrary choice of representatives. The raw domain can be taken in one fixed finite power of the rationals using equality-pattern tags and padding. Name the unary and binary order and equality patterns of the words. The resulting structure is homogeneous by extension of partial isomorphisms of the rational coordinates, NIP by interpretation and Ramsey by ordinary finite Ramsey on the distinct coordinates; it has a definable linear order, for instance lexicographic order. The pulled-back relations are first-order definable there. By [Mottet–Pinsker, Theorem 4](https://arxiv.org/pdf/2004.05936#page=2), the core is a first-order reduct of a homogeneous Ramsey substructure $B$ in this same binary language. It is NIP as well: its quantifier-free formulas are restrictions, and it has quantifier elimination. Thus it suffices to bound the closed overgroups of
$$
G=\operatorname{Aut}(B).
$$
Every such overgroup $H$ is the automorphism group of its real orbit structure $A$, itself NIP and a first-order reduct of $B$. We use **the geometry of $A$**, not just that of $B$. For the particular case in the statement about rosy structures use [Grid] §2 and its theorem.

### Precedents and proof plan

See [Bodor, §1.3 and Theorem 5.8 in the preprint](https://arxiv.org/pdf/2011.08793) for Thomas's conjecture and the monadically stable case, and [*Structures with not too fast unlabelled growth*, §1.3](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/structures-with-not-too-fast-unlabelled-growth/F96E4D6688BE25AA1DFF82321B12AA49) for the larger slow-growth class there. [Simon, §§5 and 6](https://arxiv.org/pdf/1807.07102v5), notably the monodromy of finite local equivalences and the primitive rank-one analysis and reducts in §6.7, is a central precedent. We do not assume that an order has globally trivial local labels. For finite covers compare [Evans on cohomology](https://www.sciencedirect.com/science/article/pii/S0021869396969872), [Bodirsky–Bodor on small orbit growth](https://arxiv.org/abs/1810.05657), and the highly set-transitive case in [Pongrácz, Proposition B.2](https://hexagonmath.org/pdf/2611.00444v1#page=28). Our finite-lift argument is **relative to the fixed acting group**; we do not assert every finite cover splits.

Here is the plan.

1. A compact-fibre lemma bounds the possible groups on bounded finite fibres once the group induced on the base is fixed. It uses a Ramsey finite-quotient argument and a finite submodule lattice argument on the rational order.
2. Real elements are a finite cover of their algebraic supports. These supports are downsets of primes. To compare groups on the primes, induct on the rank of the prime, not on the number of elements compared.
3. At a new rank, a palette of local types can have monodromy around several circles. Take bounded cyclic lifts. All sheet labels, including ones above **joint** lower tuples, then lie in finite fibres over the old stage. They are controlled by step 1.
4. To extend a matching, move one new prime at a time. Inside any small box we can insist on the right lifts even after fixing the lower labels: temporarily pin auxiliary positions and project their stabilizer to a finite-index subgroup in the original group. These positions must be chosen without cutting the box. They can vary from step to step along a path.

## 2. A compact-fibre lemma: setting and finite quotients

We give the lemma and proof separately. In §§2–4 let $B$ be a countable homogeneous structure in a finite relational language, $G=\operatorname{Aut}(B)$, and suppose:

* $G$ is extremely amenable.
* For each real tuple $f$, there is a subset $C\subseteq B$ carrying an action of $D=\operatorname{Aut}(\mathbb Q;<)$, with finitely many orbits on $C$ and open point stabilizers in $D$. Every finite tuple of $B$ has a $G_f$-translate into $C$, and every finite restriction of the $D$-action on $C$ extends to an element of $G_f$. Here $G_f$ fixes $f$ pointwise.

For the $B$ of §1, the first assumption holds by the Kechris–Pestov–Todorcevic correspondence, since finite substructures are rigid and the age is Ramsey. The second holds by applying the **array construction** of [Grid] to $B$ with $f$ named. It is still binary homogeneous in a finite relational presentation, by including singleton predicates and incidences with $f$. Use the entire real output set for $C$. It has an interpretation by bounded words in the rational order, with all $G_f$-orbit predicates pulled back to unions of order patterns. The orbit expansion embeds in that output set by [Grid] §7, and preservation of the predicates gives the desired extensions.

A *bounded $G$-set* here means a countable set with continuous $G$-action and finitely many orbits, not necessarily a finite set. It is a quotient of a finite union of orbits of real tuples: choose a representative of each orbit and a finite tuple whose pointwise stabilizer fixes it. Thus finite products are again bounded $G$-sets. Any open subgroup of $G$ contains some $G_f$ and still has finitely many orbits on each such product. It is also extremely amenable: for an open subgroup $V$ acting on compact $K$, use the compact $G$-space of functions $s:G\to K$ satisfying $s(gv)=v^{-1}s(g)$, a product over $G/V$ with continuous left-translation action, and evaluate a fixed point at the identity. We use compact Hausdorff spaces, nonempty when taking fixed points.

**Compact-fibre lemma.** Let $X$ be a bounded $G$-set and let $P\le\operatorname{Sym}(X)$ be closed and contain the given action of $G$. Let $I$ be another bounded $G$-set obtained by restricting a finite union of finite powers of $X$ to invariant domains and taking quotients, with this presentation respected by $P$. Give each $i\in I$ a finite nonempty fibre $Y_i$ of size constant on $P$-orbits. Suppose $G$ acts continuously on the disjoint union $Y$ compatibly. There are only finitely many closed groups on $X\sqcup Y$ containing this $G$-action which act on $X$ as $P$ and send $Y_i$ onto $Y_{p i}$ for their induced permutation $p\in P$. It is equivalent to prescribe the **closure** of the induced group on $X$.

**Finite-quotient observation.** Let $U$ be open in $G$ and let $R$ be any permutation group on a bounded $G$-set $X$ containing the action of $U$. The indices of open normal subgroups of finite index in $R$ are bounded for fixed $X,U$. In particular there are only finitely many continuous homomorphisms from $R$ to any fixed finite group.

To prove this, take $f$ with $G_f\subseteq U$. Each such normal subgroup $N$ contains the image of $G_f$ by extreme amenability. Present $X$ by finitely many tagged tuple domains of bounded lengths in $B$ with quotient map $\pi$. For $p\in R$ choose real representatives for $p\pi(t)$ on all input tuples $t$ in these domains, giving a map $v$ to tagged tuples. Write $d$ for the larger of two and the maximum arity in $B$. Color lists of up to $d$ inputs by the $G_f$-orbit of their output list (including the tags). There are finitely many colors and finitely many input orbits on such lists. The closure in the compact coloring space of the $G_f$-translates of this coloring has a fixed point. The resulting orbit-constant coloring is called a table for $p$. There is a fixed finite list of possible tables.

If $p,q$ have a common table, let $N\lhd R$ be open of finite index and choose a finite $Z\subseteq X$ with $R_{(Z)}\le N$. For each $z\in Z$ choose a tagged real-tuple representative $t_z$. Since the common table lies in both orbit closures, choose $g_p,g_q\in G_f$ for which the representative outputs at $g_pt_z$ for $p$ and at $g_qt_z$ for $q$ agree in color on every sublist of length at most $d$. The two complete finite output lists are in the same $G_f$-orbit: tags fix their tuple formats, equality can be tested on at most two output tuples, and each atomic fact with $f$ involves at most $d$ output tuples. By homogeneity some $h\in G_f$ takes the first output list to the second. Writing the induced actions on $X$ by the same symbols gives $hpg_pz=qg_qz$ for every $z\in Z$. Hence
$$
q^{-1}hpg_pg_q^{-1}\in R_{(g_qZ)}=g_qR_{(Z)}g_q^{-1}\le N,
$$
by normality. Since the induced actions of $h,g_p,g_q$ belong to $N$, it follows that $pN=qN$.

Thus distinct cosets use disjoint tables. The same bound applies to all finite intersections of the subgroups. A finite intersection of maximal index is therefore contained in every one of them. This also proves the assertion on homomorphisms.

## 3. Finite invariant kernels

For any open $U\le G$ and bounded $G$-set $I$, the permutation module $\mathbb F_p^{(I)}$ has only finitely many $U$-invariant submodules, for any prime $p$.

The finite-length input for permutation modules on the rational order, including the alternating-box argument below, is due to [Bojańczyk–Klin–Moerman, Lemma 4.5 and Theorem 4.8](https://arxiv.org/pdf/2104.02438v4#page=11). We include the argument to identify the simple factors and explain the finite-field finiteness needed for the kernel assertion.

First consider $D$ instead of $G$ and a finite collection of $D$-orbits with open stabilizers. Each orbit is a quotient of the increasing $s$-tuples of rationals for some $s$. Write $V_s$ for the free $\mathbb F_p$-module on those tuples. The common kernel $K_s$ of the $s$ single-entry deletion maps to $V_{s-1}$ is spanned by alternating boxes: choose ordered pairs
$$
a_1<b_1<a_2<b_2<\cdots<a_s<b_s
$$
and alternate over the $2^s$ choices of entries. Set $K_0=V_0$. For the spanning assertion, slice a vector in the kernel by its first entry $t$. Each remaining slice is in the analogous kernel on $(t,\infty)$, hence a sum of boxes there by induction. Subtract full boxes to move each slice from $t$ to a common first entry below the entire finite support. The residual slice is zero by the first deletion identity.

Every nonzero $D$-submodule of $V_s$ contains $K_s$: choose a tuple with nonzero coefficient, and in each coordinate choose an automorphism moving just that entry among the finitely many support values to a fresh nearby value on the right, with disjoint interval supports. The product of the resulting differences from identity extracts a nonzero multiple of a box. Its translates span $K_s$, which is therefore simple. The deletion maps show inductively that $V_s$ has finite length with factors among the $K_j$, $j\le s$. Between two such factors there are only finitely many module maps: the image of a generating box is fixed by its support stabilizer and hence supported on tuples from that finite support. This holds also for the empty tuple. Consequently finite sums of the $V_s$ and their subquotients have only finitely many submodules. Indeed Hom sets are finite by induction on lengths and left exactness. For a simple submodule $S$ of a finite-length module, submodules containing $S$ are controlled in the quotient, and those avoiding $S$ are images of sections over their images in the quotient, with any two such sections differing by a map to $S$.

For the passage to $U$, it suffices to handle $G_f\le U$. Use $C$ from §2 and take $I_C$ to consist of the classes with tuple representatives in $C$, in a fixed $G$-presentation. The $D$-action on $C$ induces one on $I_C$: well-definedness follows by extending on finitely many representatives at a time. Its stabilizers are open, and it has finitely many orbits since $C$ is a quotient of finitely many rational tuple orbits. Intersection with $\mathbb F_p^{(I_C)}$ sends $G_f$-submodules to $D$-submodules. This is injective, since the representatives for any finite support can be moved together into $C$ by $G_f$.

**Kernel assertion.** Take finite groups $F_i$, constant on the $U$-orbits of $I$, and let $U$ act by permuting factors, with no internal twists. Then
$$
\prod_{i\in I}F_i
$$
has only finitely many closed $U$-invariant subgroups.

Induct lexicographically on the maximum factor size and the sum of the factor sizes over the finitely many $U$-orbits. Empty and trivial products are immediate. First replace factors by the projections of the subgroup $K$ being counted. There are finitely many choices and any proper replacement decreases the induction parameter. Thus take all projections surjective.

If all nontrivial factors are simple, the abelian factors of a fixed prime order are handled by annihilators in the preceding permutation module. An annihilator determines the closed subgroup, by separation on finite projections. On nonabelian simple factors a subdirect product is a product of twisted diagonals on equivalence classes of isomorphic factors, determined by its two-coordinate projections. Indeed for a finite list this follows by adjoining one factor at a time: the new kernel on that factor is full or trivial by normality, and a surjection from the preceding product to a nonabelian simple group factors through one diagonal block, by commuting normal images. The same argument adjoins the nonabelian factors after the abelian part, which contributes no such quotient. The abelian part splits over distinct primes on finite lists. Pass to arbitrary lists by closedness and compactness. There are finitely many choices, by the finitely many $U$-orbits on pairs and the abelian assertion.

Otherwise choose $N_i\lhd F_i$ constant on orbits, nontrivial proper on nonsimple nontrivial factors, and equal to $F_i$ on all others. Put $D_i=F_i/N_i$. By induction there are finitely many choices for the image $J$ in $\prod D_i$ and for $L=K\cap\prod N_i$. For $J$ even the maximum factor size decreases, a point needed below. There is a bound $b$ such that membership in $L$ is determined by restrictions to at most $b$ coordinates. Indeed, imposing all such restrictions for bounds $1,2,\ldots$ gives a descending sequence of closed invariant subgroups of $\prod N_i$, eventually constant by induction, with intersection $L$.

For an ordered list $T$ of at most $b$ distinct indices write $F_T=\prod_{i\in T}F_i$ and $L_T$ for the projection of $L$. On $J_0=\{j\in J:j|_T=1\}$, lifting to $K$ and restricting to $T$ modulo $L_T$ gives a continuous homomorphism
$$
J_0\longrightarrow N_{F_T}(L_T)/L_T .
$$
Normality in $K$ gives the normalizer condition; compactness gives continuity, or use that the surjection from the compact group of lifts is a quotient map. Its kernel is a closed $U_T$-invariant subgroup of $\prod D_i$, for $U_T$ fixing the list pointwise. Induction applies even to this smaller open subgroup, as the maximum size decreased. This gives finitely many possible kernels and then maps. The rest of $J$ has only finitely many $J_0$-cosets; record one lift modulo $L_T$ on each. This finite information on finitely many $U$-orbit representatives of lists $T$ determines $K$: a proposed element projecting into $J$ differs from some actual lift by an element of $\prod N_i$, and the list tests say precisely that this difference is in $L$. This proves the kernel assertion.

## 4. Proof of the compact-fibre lemma

A point stabilizer in $G$ on $I$ acts trivially on its finite fibre by extreme amenability. Label the fibres $G$-equivariantly by standard sets of the corresponding sizes. We are now in
$$
F\rtimes P,\qquad F=\prod_{i\in I}\operatorname{Sym}(Y_i)
$$
with $P$ permuting factors in these labels, and with $G$ acting without twists. This product description has the given topology by continuity of the action of $P$ on $I$. Projection to $P$ is closed by compactness of $F$; in particular a closed group with dense projection projects onto $P$.

For any group under consideration its kernel $K\le F$ has finitely many possibilities by §3. Fix $K$. As above there is a bound $b$ such that membership in $K$ is determined by its projections $K_T$ to lists of length at most $b$. For $p\in P$ and a list $T$ record the set of fibre bijections from $T$ to $pT$ induced by lifts of $p$ in the group. This is a coset under right composition by $K_T$. For $p\in P_T$, the pointwise stabilizer, the data form a continuous homomorphism
$$
P_T\longrightarrow N_{F_T}(K_T)/K_T .
$$
Continuity follows since projection of the group of lifts to $P_T$ is a closed surjection. There are finitely many possibilities by §2: $P_T$ contains the action of the open subgroup $G_T$.

Choose representatives for the finitely many $G$-orbits of lists. For each pair of representatives in the same $P$-orbit, fix one element of $P$ sending the first to the second and record its coset of fibre bijections. Together with the stabilizer homomorphisms for representatives this suffices. Indeed use $G$ on either side to reduce to representatives, then factor the movement as the fixed one preceded by a stabilizer element. Once all the list cosets are known, a proposed lift belongs to the group exactly when it passes all the tests, by comparing with one actual lift and using the membership bound for $K$. This proves the lemma. $\square$

## 5. Prime carriers and uniform formats

Return to $G\le H=\operatorname{Aut}(A)$ from §1. All closure, rank and order computations in §§5–9 are in $A$ with imaginaries, not in $B$ or in any expanded group constructed below. Uniform bounds can depend on $B$, never on $H$.

Here are some conventions on finite choices. As $H$ varies we will identify auxiliary $G$-sets with fixed presentations, up to $G$-isomorphism. Quotients of invariant subsets of fixed bounded $G$-sets have only finitely many presentations to consider: subsets and equivalences are unions of finitely many $G$-orbits. A $G$-equivariant map with fibres of uniformly bounded finite size over one of these sets also gives only finitely many possibilities. Indeed an open stabilizer acts trivially on a finite fibre; use equivariant labels as in §4. Call sets obtained by these operations, finite products and finite disjoint unions **uniform carriers**, with bounds also on numbers of terms and operations. Every $G$-invariant relation of bounded arity on fixed such carriers has only finitely many possibilities. This does not assert that all their higher-arity relations are thereby determined. That is the purpose of the matching argument.

By [Grid] §2 there are finite bounds $r_*,n_*$ on rank and order dimension of a single real, valid in every $A$. Indeed rank does not increase on passing from $B$ to $A$, and order dimension does not increase either, by lifting threshold tests. By [Grid] §4, below the closure of any finite tuple we have a finite distributive lattice of closed sets, with prime (nonbottom join-irreducible) members. Use the following consequences:

* A prime below the closure of a union of finitely many closed sets lies below one of them.
* The lattice is ranked by thorn rank. In a prime $P$, the join $P^-$ of the strictly smaller primes has rank one less. The number of primes below any closure equals its rank, by the finite distributive lattice representation by downsets, or by adding primes in a linear extension.
* Every closed set in such an interval is finitely generated in imaginaries. The closure of a tuple is generated by its primes.

Let $X$ consist of the primes below singleton real closures. We include each prime only once and give it a canonical generator. Put
$$
R_P=\{a\text{ real}:P\subseteq\operatorname{acl}(a)\}.
$$
This is definable over generators of $P$ by oligomorphicity, and
$$
P=\bigcap_{a\in R_P}\operatorname{acl}(a)
  =\operatorname{acl}(a_0)\cap\operatorname{acl}(a_1)
\tag{5.1}
$$
for suitable $a_0,a_1\in R_P$: choose $a_0$ there and an independent copy over generators of $P$, using [Grid] §3. The canonical parameter $p=p_P$ of $R_P$ is in $P$. Conversely any automorphism fixing that parameter preserves $P$ setwise, hence has, together with all such automorphisms, only finitely many images of a fixed generating tuple in $P$, by oligomorphicity on those sorts. So $\operatorname{acl}(p)=P$. We can equally take $p$ to be the class of the pair $(a_0,a_1)$ in the quotient by equality of their intersections, on pairs where that intersection is in $X$: the stabilizers agree. This makes $X$ a uniform carrier. We identify primes with these generators, writing $Q<P$ for strict inclusion of their closures.

The support $S(a)$ of a real $a$ is the set of all primes below its closure. It has size at most $r_*$. The map $a\mapsto S(a)$ has uniformly bounded finite fibres: $a$ is algebraic over any enumeration $s$ of this set, so fixed by $G_s$ by extreme amenability. There are uniformly finitely many such fixed reals by the bounded number of $G$-orbits of $(s,a)$. This applies also to the empty support. The support map has finitely many possibilities as a $G$-invariant relation. If the groups
$$
P_k=\overline{H\!\restriction X_{\le k}},\qquad X_{\le k}=\{P\in X:r(P)\le k\},
\tag{5.2}
$$
have only finitely many possibilities, the compact-fibre lemma with $P_{r_*}$ and base indices the supports gives the theorem. More explicitly, take the action of $H$ on $X$ and the reals together, which is closed since the action on the imaginary $X$ is continuous for the given closed real group. The induced action respects the support presentation, as does its closure. The lemma applies and restriction recovers $H$.

We prove the assertion about (5.2) by induction. $X_{\le0}$ is empty. At rank $k$ the task will be to recognize all finite tuple orbits of $H$ on $X_{\le k}$.

## 6. Decorated primes and uniform local palettes

For $P\in X$, let $u$ be an enumeration of all primes $Q<P$ by their canonical generators. Allow all enumerations. Then $r(p_P/u)=1$. Apply [Grid] §§3–5 to these formats $(u,p_P)$ simultaneously. We recall exactly what is used.

There is one family of minimal lines and circles $W_i$, with orders independent after identifying reverse partners. Allow definable cuts as positions, including actual points. When a reverse partner is present we count the two copies as one order, retaining the indices and the identification when using either orientation. For a tuple $b$ let $F(b)$ consist of the positions $(i,d)$ with $i,d\in\operatorname{acl}(b)$ and $d\notin\operatorname{acl}(i)$, counted once under that identification. Cuts algebraic over the index alone will be called anchors. The following hold:
$$
\begin{gathered}
d\in W_i\text{ as a cut},\quad d\in\operatorname{acl}(ib)\setminus\operatorname{acl}(i)
   \quad\Longrightarrow\quad i\in\operatorname{acl}(b),\\
F(ab)=F(a)\cup F(b),\\
D_P:=F(p_P)\setminus F(u)
\ \text{has size }n=\operatorname{opD}(p_P/u),\qquad
(i,d)\in D_P\ \Longrightarrow\ i\in\operatorname{acl}(u).
\end{gathered}
\tag{6.1}
$$
These are (5.1)–(5.2) of [Grid]. In particular $n\le n_*$ by algebraicity over a real. For a downset of primes the proper positions in its closure are exactly the union of the respective $D_Q$. A position in $D_P$ itself generates $P$ when taken with its index, since every proper closed subset of $P$ is contained in $P^-$. Thus these new positions for different primes are disjoint.

**Uniformity details.** The sets of occurrences of positions in $D_P$ are finite fibres over $X$, even retaining both orientations. Indices, underlying unoriented indices, and positions can be taken as quotients of these occurrences. Ignore any orders not used. These are uniform carriers. In each order the occurring positions form an invariant set over its index, and it is nonempty.

There are finitely many anchors for each index, by [Grid] §3; we need a uniform bound. On a minimal line there are none: a genuine internal cut algebraic over the index is definable by ordering its finite orbit and would violate weak transitivity. On a minimal circle with anchors the complementary open arcs form a *transitive* family over the oriented index. Otherwise a nonempty proper union of arcs in one orbit would be definable over the index by oligomorphicity and not dense, violating weak transitivity. Hence every arc contains occurring positions, and they are dense there by [Grid] §3 applied to a position nonalgebraic over the index. The same density holds throughout an uncut order. The stabilizer in $G$ of the oriented index fixes every anchor by extreme amenability, so each complementary arc accounts for at least one orbit of this stabilizer on the uniform carrier of occurring positions. This bounds the number of anchors uniformly, making them uniform data as well.

Include in a decoration of $p_P$ the list of its $D_P$ with indices, allowing all enumerations and choices of orientation and recording any reverse partners. For each such format and enumeration $u$, take as base $a$ the tuple $u$ together with the relevant indices, partners and all algebraic cuts over $u$ in the orders used, enumerated. These cuts are just anchors or are from $F(u)$, by (6.1). All the extra entries of $a$ are algebraic over $u$. Over each $u$ there are **uniformly boundedly many** possible $a$: they are in uniform carriers and are fixed pointwise by $G_u$, so use its bounded number of orbits there. All these assertions concern the represented data, not the lengths of arbitrary defining formulas of $A$.

Fix one $H$-orbit $\tau$ of $(a,c)$ where $c$ is the decorated generator. There are uniformly boundedly many such orbits, as $G\le H$ and these are uniform carriers. We allow a finite tag for the orbit. The type at a fixed $a$ is the corresponding orbit of $H_a$. If $n=0$, [Grid] §§3 and 5 give a finite palette over $a$ partitioning the possible $c$ into strongly minimal classes. The number of classes is uniformly bounded: $G_a$ fixes each class, and has a bounded number of orbits on the domain. Two realizations in one class outside the closure of a finite tuple containing $a$ have the same type over that tuple.

Suppose $n>0$. In the real completions of the relevant orders the $n$ positions of $c$ have a prescribed arrangement $\Omega$: the indicated strict order patterns relative to each other and to the base cuts, using cyclic order on an uncut circle. The positions of realizations project densely throughout this chamber. A box in it has one bounded open interval or small arc per coordinate, with strictly separated closures in the given arrangement away from all base cuts. Use endpoints chosen from the dense occurring positions. We use the [Grid] §5 palette on each box $J$:
$$
c\ E_J\ c'\quad\Longleftrightarrow\quad
\text{$c,c'$ agree on all tests over $ab$ for every finite $b$
with no cut in the box algebraic over $ab$.}
\tag{6.2}
$$
“No cut in the box” means in **any** coordinate interval in its corresponding order. All tests may use imaginary parameters. There are finitely many classes, each projecting densely in the box. Indeed [Grid]'s proof works unchanged with definable cuts for endpoints: the allowed-parameter relation is invariant over the base and endpoints, and the density argument uses the base and samples, not the endpoints. Extra finite entries of $c$ cause no change: the rank is at most one over $a$, and the order dimension is at most $n$ since they are algebraic over $u p_P$. Density uses [Grid] §3 on the positions, carrying all other data by automorphism. The number of classes is **uniformly** bounded by some $l\ge1$: the stabilizer in $G$ of $a$ and the endpoints fixes every class, and its orbit count on the decorated generators is uniformly bounded. We can use the same $l$ also for the zero-dimensional palettes.

## 7. Transport with bounded cyclic lifts

For fixed $a,\tau$ the local finite sets of classes in (6.2) form a local system on $\Omega$. Here are details. For $J'\subset J$, the palette on $J'$ refines that on $J$ restricted to $J'$, and every class on $J$ meets $J'$. The maximum number of classes is achieved on some box. Its endpoints are nonalgebraic over $a$ in their respective orders. By [Grid] §3 the tuple of endpoints can be moved over $a$ to any prescribed small neighborhoods respecting their arrangement. In particular a translate of a maximizing box contains any given box: place the endpoints just beyond the given intervals, keeping strict separations. So the restriction identifications are bijections.

Use these bijections on smaller boxes in overlaps. At any common point of several boxes one may restrict to a box about that point contained in all of them. This gives locally constant identifications satisfying the cocycle rule. The point in the completion need not itself be realized; every nonempty open intersection used here meets the projections. Transport along paths by subdivision into boxes is invariant under subdivision and homotopy, by passing to small common boxes and subdividing a homotopy square into cells in boxes. In particular we can use any box basis, not a metric choice required to be invariant under the group.

Each ordered list in an open linear interval contributes a contractible open simplex factor of the chamber (use interval coordinates). On an uncut circle, a nonempty list in specified cyclic order gives a circle times the open simplex of successive positive spacings of sum one, using one specified point as origin. Thus the fundamental group is generated by rotations through one turn of each uncut circle's list. Put
$$
m=l!.
$$
Replace every used circle by its $m$-fold cyclic covering circle, with reverse partners using the same cover, and take **one chosen lift of each position**, allowing every choice. In the resulting space above the chamber, a loop in one connected component winds a multiple of $m$ times in each uncut circle, since an individual lifted point has returned. Its action on the at most $l$ local classes is trivial. The lifted chamber has boundedly many components (at most $m^n$), each path connected. For a lifted realization we may therefore record a single **sheet**: its component and its local class identified by transport within that component. This is a finite label above $a,\tau$, without any choice of a preferred starting box. Concretely it is an equivalence class of pairs of local classes and box lifts, under transport. A local class is determined by the sheet at any specified lifted box in its component.

We must keep the labels equivariant. Let $\widehat H$ consist of $h\in H$ together with choices of lifts of its maps on the used circles to their covers, one per unoriented circle, respecting the maps on the base and the orientation or reversal prescribed by $h$. These choices compose. Every circle homeomorphism has exactly $m$ such lifts between these covers (use the increasing or decreasing lift on the real line of period increment $1$ or $-1$). They are independent across distinct circles. The kernel is the product of the cyclic deck groups. Use the topology of pointwise convergence on the original domain and the lifts of the countable set of occurring positions, endowed with discrete topology as a permutation domain. All index and position actions below the covers are continuous, being on imaginary sorts. In particular the projection
$$
\widehat H\to H
\tag{7.1}
$$
is open: to fix a finite list of lifts it suffices below to fix the underlying positions with their indices and orientations; over each such circle a lift fixing one specified lifted point then fixes all lifts of the specified points, by cyclic order and degree one on the base. Include any other demanded real stabilizations.

As $G$ acts on the index sets, we can choose orientations $G$-equivariantly for the reverse pairs, since the open stabilizer of the pair is extremely amenable. We can likewise choose a point in the **real completion** of each used circle equivariantly. Indeed the open stabilizer acts continuously on that compact circle: the action on the dense occurring positions is continuous in the permutation topology and finitely many bracketing positions give neighborhood control for the extended action. Take a fixed point and transport on each orbit. Choose one lift of each chosen point. Each element of $G$ has unique lifts sending these chosen lifts to their counterparts. They give a continuous action lifting $G$ into $\widehat H$: in an oriented circle cut at the fixed point the sheets are copies of the cut interval, and stabilizing an occurring position and its oriented index also stabilizes its chosen lifts. These external reference points are used **only** to lift $G$, never as parameters in a type calculation.

The $\widehat H$-action transports sheets canonically. Their stabilizers are open: a sheet is represented by a decorated realization with its lifts, and fixing that finite data fixes the sheet. Every sheet label has finite orbit over the corresponding $u$, as does the tuple $a$ itself. The $G$-action on all these auxiliary carriers is thus of the uniform kind in §5.

We will use two families of finite fibres:

* Above a prime $P$, a **frame** is its decorated generator with one lift of each new circular position. It includes the ordered list of new positions and indices with the orientation data, but does not require lifts of old positions.
* Above an ordered tuple $u$ of all proper predecessors of some rank-$k$ prime, put the records $(a,\tau,\lambda)$ with $\lambda$ a possible sheet, or a zero-dimensional palette class. Use all the possibilities. We call these **lower records for stage $k$**. They are in finite fibres of uniformly bounded size above tuples of $X_{<k}$, including the empty tuple if needed. They are not assumed to live on the separate members of $u$.

When using a frame with a particular enumeration $u$, choose a compatible $a$ and record. The incidence specifying which records go with a frame and $u$ is $G$-invariant on bounded tuples. The entire structure of records on the lower tuples can have joint finite-cover constraints; we will use the compact-fibre lemma, not independent choices, to control it.

## 8. Extending over fixed lower records

The following argument concerns one new prime $P$ at rank $k$. Let $b$ include a downward closed finite set of previous primes (identified with their generators), among them the list $u$ of all strict predecessors of $P$, and possibly other primes of rank $k$ but not $P$. Take as additional entries of $b$ any needed elements of $A^{\rm eq}$ algebraic over these previous primes. In particular include:

* the base $a$ from §6,
* the underlying data of one chosen frame at each previous prime, so that all previous proper positions appear, with orientations.

Let $Z$ be any finite list of data in the lifted action with finite orbit over $b$ and open stabilizer. It can include the lifts in all those previous frames, as well as lower records even for primes **still to be added**, since each such record is over a tuple of previous primes.

Consider two frames of new primes of rank $k$ over the same $u$, with the same base and record $(a,\tau,\lambda)$, neither prime among the previous ones. The positions satisfy the following comparison requirement:

* In each order they have the same arrangement with the previous proper positions in that order. On circles with any previous proper position we also require agreement of the lifted arrangements relative to the chosen lifts of those previous positions. More explicitly, cut the base circle at one previous position $d$ and use one chosen lift of $d$ to number the $m$ lifts of the cut interval in cyclic succession with a specified orientation. Each new position must be on the same numbered interval in both frames. Use each available choice of previous position, its marked lift and orientation when comparing.

This is a bounded-arity requirement on the frame system: the comparisons use order and equality on the base, cyclic order on the lifted circle as appropriate, and the deck-successor relation or its bounded powers over an oriented index. In particular one can test the numbered-interval condition using just one new and one previous frame with a common order and the relevant entries of their lists. The data transform equivariantly when orientations are transported. There is no equality of a new position with an old one: by (6.1) and the prime property it would put the new prime below the previous closure. For the same reason both generators remain nonalgebraic over $b$.

**Extension claim.** Some element of $\widehat H$ fixes $b,Z$ pointwise and maps the first new frame to the second.

We use one basic stabilizer fact. For any finite list $q$ of ordinary imaginary parameters and any finitely many extra lifted data having finite orbit over $q$ and open stabilizer, the pointwise stabilizer upstairs projects to an open finite-index subgroup $V$ of $H_q$, by (7.1). There is an $A$-imaginary $e\in\operatorname{acl}(q)$ such that $H_{qe}\subseteq V$. Indeed $V$ contains the pointwise stabilizer in $H$ of a finite tuple including $q$. Quotient that tuple's orbit by the coset relation for $V$; this is definable by oligomorphicity and the resulting class has finite orbit over $q$. This construction does not require that every lifted datum itself be a definable imaginary of $A$.

For $n=0$ apply the stabilizer fact with $q=b$ and extra data $Z$. The two generators are nonalgebraic over $be$, in the same strongly minimal class. Match them over $be$ and lift the resulting automorphism as required. There are no new position lifts in the frame.

Suppose $n>0$. Equality of records puts the two lifted coordinate vectors in one component above $\Omega$, with their local classes related by transport. There is a path in that component between them which avoids **all** cuts algebraic over $b$ in the relevant orders. Indeed the cuts other than the base cuts are among the previous proper positions by (6.1). In a linear piece the required order region after avoiding them is an open simplex or product of such simplexes. For an uncut circle with no previous position use its lifted component. For a circle meeting a previous position, open at that position; the interval numbers and the comparisons give precisely the needed common component after deleting the previous cuts. If the circle was already split by base cuts, the lifted component over the base chamber already fixes the lifts of the corresponding pieces, and we just avoid the further cuts inside them. The product description proves the path assertion, allowing several positions in one order.

Here we need more than mere path transport of the labels. The group that must carry a small move has to preserve $Z$, and some circle may have **no previously fixed lift**. We establish the following local assertion around every point of the path.

Choose a tuple $t$ of auxiliary occurring positions, one in each circle used by the new positions, and mark one lift of each. We can choose it so **none of the coordinates of the path point is a cut algebraic over $bt$** in its order. To see this, start with any such tuple on the specified circles and make successive copies over $b$ independent of the earlier copies over $b$. These are tuples of ordinary imaginaries, and the oriented indices are fixed in $a$. Their closures together with $b$ intersect pairwise in $\operatorname{acl}(b)$ by rank independence. Thus a given coordinate outside those base cuts can be hit by the new algebraic cuts of at most one copy. This reasoning applies to points of the real completions too: a point hit at all is a definable cut and has its canonical imaginary code. One of more than $n$ copies works. Only after the choice mark lifts.

Choose a sufficiently small box $J$ about the point, with its lifted branch along the path there, such that no cut algebraic over $bt$ is in any relevant interval. This is possible by finiteness of the cuts. In particular each circular interval misses its auxiliary position. Apply the stabilizer fact to $q=bt$ with $Z$ and the marked lifts of $t$, obtaining $e\in\operatorname{acl}(bt)$. Two realizations on this branch in the same local class can be mapped one to the other over $bte$ by (6.2), since these parameters introduce no further cuts. Take a lift fixing $Z$ and the marked auxiliary lifts. This sends the **chosen lifts of the new positions** correctly: in each circle it preserves orientation, fixes the lifted auxiliary position and hence maps every numbered copy of the circle opened there to itself. Within the selected branch the numbers for the new positions are fixed. This proves the local assertion.

Subdivide the path using these neighborhoods. At each subdivision point between two neighborhoods take a still smaller common lifted box and a realization with the transported class there. Such realizations exist by density, and all choices of coordinate lifts in the branch are allowed in a frame. The local assertion applies to successive realizations, starting and ending at the specified frames. Compose the resulting maps; the temporary auxiliary positions need not be fixed at later steps. The composite fixes $b,Z$ as required, proving the extension claim.

## 9. Counting by rank

Assume that the possible $P_{k-1}$ in (5.2) form a finite list, using the uniform carrier identifications. Over the bare lower primes $X_{<k}$ consider the action of $\widehat H$ on

1. those lower primes themselves,
2. **all** their frames,
3. **all** lower records for stage $k$.

Call its closure $L_{<k}$. Items 2 and 3 are bounded finite fibres over invariant subsets of finite powers of $X_{<k}$, tagged as needed. The presentation of the base, including the domains of the lower tuples, is respected by $P_{k-1}$: this holds for $H$ and passes to the closure on finite tuples. Fibre sizes are constant on its orbits for the same reason. This includes the case of a base consisting of the empty tuple alone. The projection has closure $P_{k-1}$. By §§2–4 there are only finitely many choices of $L_{<k}$, since it contains the lifted $G$-action and all carriers have the uniform presentations in §§5–7. Here we count relative to those presentations, not just up to abstract group isomorphism.

In addition to $L_{<k}$ we need only bounded-arity $G$-invariant data on the uniform carriers:

* ranks, predecessor incidences, and the projections of frames and records;
* compatibility of a frame with a tuple $u$ enumerating its predecessors and one lower record, including the ordinary decorated orbit tag and the sheet or zero-dimensional class;
* equality of order indices with the orientation and reverse identifications, arrangements of positions, and the lifted comparisons in §8. Base cuts and their enumerations are part of the record data.

For instance all lists within any one displayed frame or record have bounded length; the position comparisons are unary, binary or ternary after taking the finitely many slots and orientation choices, with bounded-power deck comparisons if needed. All relations used here are invariant because even $\widehat H$ respects them when acting on all the data. The **sets of records are finite above a fixed lower tuple**, not global constants. Only finitely many choices of this additional data are possible.

We show that this information determines the entire finite tuple orbit equivalence on $X_{\le k}$. Given two tuples, close each downwards under predecessors. Test whether there exists a bijection of the resulting finite sets matching the marked tuples and preserving rank and predecessor incidences, with the following choices:

* Choose one frame per prime on each side.
* For each rank-$k$ prime choose an enumeration of its predecessors and a compatible lower record, with matching enumeration on the other side.
* The tuple of lower primes, their frames and **all the chosen lower records together** must match under $L_{<k}$.
* Require agreement of the position comparisons in §8 when adding the rank-$k$ primes one after another in any one chosen order and its image order. The comparison is between lists of entries in corresponding slots, including the orientation and index identifications.

Necessity follows by lifting the given $H$-map and transporting all the choices. For sufficiency, the required lower matching on its finite list is realized by an actual element of $\widehat H$, by the definition of closure. Apply it. The lower primes, their chosen frames, and every selected lower record are now fixed at their targets. Proceed to the next prime in the chosen order. The previous set is downward closed, and a new prime cannot coincide with a matched one by injectivity and preservation of ranks. Take $b$ to include all previous prime generators and the ordinary data of the previous frames and all selected lower records (the underlying bases $a$, not the lifted sheet labels). The latter are algebraic over the lower primes. Take $Z$ to keep all previous lifts and every chosen record fixed. The hypotheses of §8 hold: in particular the new frame and its target have the same record over the **same** predecessors, and the lifted comparisons with the matched frames agree. The extension claim supplies the next adjustment fixing what was matched. At the end project to $H$.

This proves that there are finitely many possible orbit equivalences and hence finitely many groups $P_k$. Induct to $r_*$. The support application of the compact-fibre lemma in §5 now proves the theorem. $\square$

The distinction between the two finite-fibre steps is important. The first, internal to each rank step, controls the algebraic and lifted records over **joint lower tuples**. The last recovers arbitrary finite fibres of real elements over prime supports. Neither uses a splitting of the unknown group over its induced action, nor assumes that separately realizable choices of lower records can be simultaneously realized.
