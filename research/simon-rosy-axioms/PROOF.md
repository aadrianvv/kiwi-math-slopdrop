# Stable coordinates, finite bounds and axioms in homogeneous NIP structures

Research draft. Proposed proof, pending independent review.

## 1. Statement

Let $M$ be countably infinite, homogeneous in a finite relational language $L$, NIP and rosy. There is **no bound of two on the arities**. Write $T=\operatorname{Th}(M)$.

**Theorem.**

1. The age of $M$ is finitely bounded: there is $n_0$ such that any finite $L$-structure all of whose substructures on at most $n_0$ points embed into $M$ itself embeds into $M$.
2. $T$ is axiomatized by finitely many sentences and finitely many schemes asserting infinitude of fibres of definable families in imaginaries. The fibres needed are indiscernible sets. Equivalently for the presentation here, after a finite bi-interpretable change of sorts one can use finitely many sentences and the scheme saying every class of a specified equivalence relation on a specified sort is infinite (or no scheme).
3. $T$ is finitely axiomatizable **if and only if** it is distal.

Thus we obtain the axiomatization clauses (3) and (4) of [Simon, Conjecture 8.1](https://arxiv.org/pdf/1807.07102v5#page=88) **under rosiness**, in particular for all binary finitely homogeneous NIP structures. For quasi-finite axiomatization we use the many-geometry convention; compare [Hrushovski, *Geometric Model Theory*, §5.1 p.297](https://ems.press/content/book-chapter-files/27108#page=17), specifically the explanation after Theorem 5.1. Infinitude of the universe alone would be the wrong benchmark here: one must for example be able to require that all the classes in an equivalence relation are infinite.

**Background.** Simon records the earlier stable case (Cherlin–Harrington–Lachlan, Hrushovski) and proves finite axiomatizability in the distal case in Theorem 8.3. Compare also [Kruckman's 2015 slides, pp.26 and 32](https://akruckman.faculty.wesleyan.edu/files/2019/07/asltalk15.pdf#page=32) for the primitive combinatorial setting (including trivial algebraic closure and primitivity of the one-types over finite sets). Onshuus and Simon prove the existence of a distal finitely homogeneous expansion in our hypotheses, thus giving clause (2) of that conjecture in the rosy case. Neither this expansion nor a finite axiom set for it is by itself a finite axiom set for the reduct.

We use the idea of ordering indiscernible fibres from Onshuus–Simon, normalizing all the relevant fibres at once. The main descent step is to remove the orders from **distal type compression** at the cost of a freshness test. We keep track of the permutations of the finitely many algebraic coordinates of a small parameter set. No quantifier elimination assumption on the ordered expansion, or on the original structure with arbitrary imaginary parameters named, is needed.

## 2. Inputs

* **S**: Simon, [*NIP $\omega$-categorical structures: the rank 1 case*](https://arxiv.org/pdf/1807.07102v5), in particular Theorem 1.3, §2.6.1 on distality, Lemma 7.1 on binary finite rank and Theorem 8.3.
* **OS**: Onshuus–Simon, [*Dependent finitely homogeneous rosy structures*](https://arxiv.org/pdf/2107.02727), in particular §§2.1, 2.3 and 2.4, Proposition 3.2, Theorem 4.1 and Proposition 5.1. Our normalization and support calculations are related to their Facts 2.28–2.30, Lemma 2.32 and Claims 5.4–5.5; their distal expansion theorem is Theorem 5.9.

Write $\operatorname{acl}$ for algebraic closure in imaginaries. We say **old** when referring to $M$ before any auxiliary orders are added. Unless specified otherwise closures and ranks are old. By oligomorphicity, for fixed finite lists of real or imaginary sorts there are only finitely many tuple orbits, also over a fixed finite tuple, and invariance is equivalent to definability. In particular membership of a point of one of those sorts in the closure of a tuple of fixed format is a definable relation of uniformly bounded finite degree over the tuple. We freely use finite tagged unions of sorts, or equivalently keep the finitely many cases separate.

Use finite thorn rank $r$ as in OS. We have the usual extension and independence calculus, $r(a b/C)=r(a/bC)+r(b/C)$, rank zero means algebraic, and $a\perp_C b$ means $r(a/bC)=r(a/C)$. A finitely generated closed set has the rank of a finite generating tuple. An intersection of two such sets is finitely generated: take a tuple of maximal rank in the intersection. By OS Theorem 4.1,
$$
a\perp_D b,\qquad D=\operatorname{acl}(a)\cap\operatorname{acl}(b).
\tag{1}
$$
To pass from real to imaginary tuples, choose real representatives $u,v$ of $a,b$ respectively with $u\perp_a b$ and $v\perp_b ua$. Their closures still intersect in $D$, by independence, so real modularity implies (1).

We also use stable triviality from OS Theorem 4.1. For an $i$-definable strongly minimal set $H$ of rank one,
$$
H\cap\operatorname{acl}(i a b)
= H\cap\big(\operatorname{acl}(i a)\cup\operatorname{acl}(i b)\big).
\tag{2}
$$
Here $i,a,b$ may be imaginary tuples. Indeed if $y$ witnesses a failure, take real representatives $c$ of $i$ independent of $a b y$ over $i$, and then real representatives of $a$ and $b$ independently over their respective bases so as not to put $y$ in the closure of either one together with $c$. Naming $c$ preserves finite homogeneity (add the finitely many incidences of the original relations with $c$). Apply the theorem over $c$, if necessary removing the finite subset $H\cap\operatorname{acl}(c)$ first.

For each real singleton orbit choose by OS Proposition 5.1 a finite chain of imaginaries interalgebraic with a representative, each step over its predecessors being algebraic, primitive unstable of rank one, or stable strictly minimal. Take all translates. We use:

* Each strictly minimal step is an indiscernible set, by OS §2.3 (the finite-homogeneity exclusion of infinite group geometries). It is strongly minimal in the ambient structure; also a parameter cutting an indiscernible set into two infinite pieces would immediately give IP.
* A primitive unstable step of rank one is distal, by S Theorem 1.3 as in OS Claim 5.3. We use OS Facts 2.36, 2.39 and 2.40: distal types concatenate along such chains, distality passes to algebraic coordinates, and a distal type adds no algebraic point in a stable set definable over the base. We use distality via the indiscernible insertion test. In particular a distal type stays distal on extending the base, and indiscernibility over a base implies indiscernibility over its algebraic closure. Distality of all real singleton types implies distality of the theory, also by concatenation.

## 3. Normalizing the stable fibres

Take the finite list of families $X_d$ of strictly minimal steps in these chains, with $d$ the predecessor tuple including a family tag. Empty lists are allowed. We want a single collection of pairwise orthogonal indiscernible sets $H_i$, with an index $i$ definable from $d$ and a $d$-definable injection $X_d\to H_i$ with cofinite image. The indexing must identify nonorthogonal fibres even between different families. Here are details of the stable normalization (compare OS Fact 2.30); they spell out the treatment of exceptions at a change of chart.

Call two charts linked if, over some finite parameters including their bases, they have interalgebraic points nonalgebraic over those parameters. Over the given parameters this induces a bijection of the generic parts: a generic point has a unique corresponding generic point. Indeed, if two distinct generics of one chart were interalgebraic over the parameters, (2) would put one in the closure of the other over the chart base alone, impossible by indiscernibility. Generic points form one orbit by strong minimality. The complement of the generic part over a finite tuple means the finite set of points algebraic over it. Over larger parameters the bijections agree on points still generic by the same uniqueness. Composing on common generics gives transitivity. Thus linkage is an invariant, hence definable equivalence relation; use its classes as indices $i$.

For linked $d,e$, there is a canonical bijection on the generic parts over just $de$. Indeed for $x\in X_d$ generic there, take a witnessing parameter tuple as above independent of $x$ over $de$. Its image of $x$ is independent of the choice: use a third witness independent of both choices and $x$ over $de$, so $x$ stays generic over this witness together with either choice. Invariance makes the image definable over $dex$, and it is generic over $de$. The inverse is obtained in the same way. In particular the transition maps are coherent on points still generic over all bases in a comparison.

For pairs $(d,x),(e,y)$ of index $i$, identify them if their transitions agree in a fresh chart $f$ of that index independent of $dexy$ over $i$. For definiteness, for each index orbit fix one chart orbit above it from which to choose $f$. Both points are generic over their own base plus $f$, by independence. The comparison is independent of the fresh choice, by passing to a third chart independent of everything so far and applying coherence: for example $x$ stays generic over $d$ and both the first and the third chart bases. This gives a definable equivalence relation (transitivity uses a common fresh chart). Define $H_i$ by these classes, using disjoint tags for distinct $i$; each chart injects as required. Write $m$ for a point of $H_i$, called a **marker**, with $i$ definable from $m$. No $m$ is algebraic over $i$, by injectivity over a representing chart base.

For clarity, every marker outside $\operatorname{acl}(d)$ in $H_i$ is in the image of $X_d$. Given a representative $(e,y)$ of such a marker $m$, take $f$ fresh over $d e y$. The transition from $e$ gives a representative $(f,z)$ of the same class (use a further fresh chart). Since $m\notin\operatorname{acl}(d f)$ by independence, $z$ is generic over $d f$, so it transfers to $d$, again without changing the class. The image is therefore cofinite. It follows that $H_i$ is strongly minimal of rank one over $i$. Distinct indices give orthogonal sets: interalgebraic generics would transfer to linked charts, using representatives of the index classes chosen independently of the generics over the witnessing parameters.

Moreover distinct markers of $H_i$ cannot be interalgebraic over $i$: choose a chart of index $i$ independently of the two over $i$, pull them both back and use indiscernibility. Thus by (2) distinct points give independent tuples over $i$, in particular $H_i$ is an indiscernible set over $i$.

## 4. Support calculus

Let $F(a)$ be the set of markers in $\operatorname{acl}(a)$, finite with a uniform bound for each fixed tuple format. The key projection rule is
$$
m\in H_i\cap\operatorname{acl}(i a)\quad\Longrightarrow\quad i\in\operatorname{acl}(a).
\tag{3}
$$
Indeed take a finite generating tuple $D$ for the closed intersection in (1), applied to $i,a$. If $i\notin\operatorname{acl}(a)$, take arbitrarily many independent copies $i_j$ of $i$ over $Da$, carrying $m$ along to $m_j\in H_{i_j}$. The indices are distinct, and independent of $a$ jointly over $D$ by (1) and transitivity. Each $m_j$ is nonalgebraic over all the indices and $D$: it is nonalgebraic over $D i_j$ and belongs to $\operatorname{acl}(a i_j)$, and $a$ is independent of the other indices over $D i_j$. They have joint rank equal to their number over the indices and $D$. Otherwise at a first algebraic dependence, one of them becomes algebraic on adjoining one other to a base over which both are nonalgebraic; rank one gives interalgebraicity there, contradicting orthogonality. But together they are algebraic over the indices and $a$, contradicting the fixed rank of $a$. This proves (3).

Consequently
$$
F(ab)=F(a)\cup F(b),\qquad
F(m)=\{m\}\cup F(i)\quad(m\in H_i).
\tag{4}
$$
For the first identity apply (2) over the index of the proposed marker, then (3) on the side contributing it. For the second, suppose $n\in H_j$ is algebraic over $m$ but not over $i$. Then $j\in\operatorname{acl}(i)$, since otherwise $r(m/i)=1$ gives $n\in\operatorname{acl}(ij)$, and (3) again implies $j\in\operatorname{acl}(i)$. Now $m,n$ are interalgebraic over $ij$, so $j=i$ and $n=m$.

In particular every marker of $F(m)$ different from $m$ has strictly smaller rank than $m$. For $m\in H_i$ the rank of $m$ is $r(i)+1$. Arbitrarily large fixed-arity definable relations in the original language cause no extra terms in (4).

## 5. Auxiliary orders

Put an arbitrary dense linear order without endpoints on each $H_i$, writing $M^+$ for the expansion by the fibrewise comparison relation. It can be read as a relation on old real representatives, false outside the appropriate domain. This expansion serves only for compression.

**Decorated diagrams.** For any two such choices of orders, an old map of finite tuples $a\mapsto a'$ induced by an old automorphism, with its action on $F(a)$ preserving all comparisons, extends **with that action** to an isomorphism of the expansions. This applies also to tuples of old imaginaries.

To extend by $b$, first take any old automorphism witnessing the given map. Correct the positions of the new markers of $F(b)\setminus F(a)$ in order of increasing rank, breaking ties arbitrarily. At each step fix the target tuple $a'$, the images of its markers and all markers already placed. Call this tuple $C$. The current marker $m\in H_i$ is outside $F(C)$ by (4) and the rank order. By (3) it remains nonalgebraic even over $Ci$. Hence an old automorphism fixing $Ci$ can move it into the desired interval among the already placed markers in that fibre: all but finitely many points are available. Relative fibre memberships are preserved throughout, since the index is definable from each marker. By (4) these are all the comparisons now required. Back-and-forth proves the assertion.

Thus $M^+$ is $\omega$-categorical, and is NIP. For the latter, for a partition of a tuple into $x,y$, enumerate $F(x)$ and $F(y)$ separately, using arbitrary enumerations fixed separately on the two sides. Every formula on $x,y$ is determined by the old type of these augmented tuples and comparisons between the enumerated markers. There are finitely many lengths and diagrams. The old relations are NIP and so is comparison in a disjoint union of linear orders (the initial segments in different fibres are disjoint). Pullback on each side by any fixed functions preserves the finite-pattern bounds, as do Boolean combinations. This suffices since any finite IP pattern would already be realized in the countable expansion.

**Distality of $M^+$.** Consider one of our chains and write $A$ for the old predecessor tuple of a step $x$. Algebraic steps stay algebraic.

For an unstable rank-one step we have $F(Ax)=F(A)$. Otherwise a new marker $m\in H_i$ is nonalgebraic over $A$ but algebraic over $Ax$; $i\in\operatorname{acl}(A)$ by the rank-one argument in §4 (if not, $m\in\operatorname{acl}(Ai)$, contradicting (3)). This adds a point to a stable set over $Ai$, contrary to old distality of the step and OS Fact 2.40. By (4) tuples of such realizations introduce no new markers either. Their old types over $A F(A)$ therefore determine their expanded types over $A$. The indiscernible insertion test for distality transfers directly: the two singly filled expanded indiscernibles over $A$ are old indiscernibles over $A F(A)$, so the old test gives the doubly filled indiscernible there, and decorated diagrams give it in the expansion.

For a strictly minimal step $X_A$, identify it by its old injection with the generic part of $H_i$ over $A$. The image is exactly that part by §3. Each $x$ adds just its own marker to $F(A)$ by (4), since $i$ is definable over $A$. The markers of $F(A)$ in $H_i$ are individually fixed over $A$ in the expansion by the order on that finite set. A complete expanded type of this step picks an open interval between successive such markers, allowing end intervals. Within the interval, the order and equality pattern of any tuple determines its expanded type over $A$: the old type over $A F(A)$ is unique for distinct generic entries by (2) and indiscernibility, and we apply decorated diagrams. Thus the induced structure there is a pure dense order, distal.

Concatenating these steps and taking algebraic coordinates now proves distality as in §2. This proof only uses the stated decorated diagrams; we do **not** infer finite relational homogeneity of an expansion merely from oligomorphicity.

## 6. Compression in the original language

Let $r_0\ge 2$ bound the arities in $L$, and let $m_0$ uniformly bound $|F(x)|$ for a real singleton $x$.

**Lemma (compression with freshness).** There is a constant $k$ such that for every finite $B\subset M$ and $b\in M$ there is $C\subseteq B$, $|C|\le k$, with
$$
F(b)\cap F(B)\subseteq F(C)
\tag{5}
$$
and
$$
b'\equiv_C b,\qquad F(b')\cap F(B)\subseteq F(C)
\quad\Longrightarrow\quad b'\equiv_B b.
\tag{6}
$$
All types in (5)–(6) are old. In particular, the extra test is just the absence of additional coincidences, not a prescribed enumeration of the shared markers.

**Proof.** Fix an auxiliary expansion. By strong honest definitions for distal theories (S §2.6.1), applied to the finitely many old atomic templates in $b$ with parameters from $B$ and their negations, there is $S\subseteq B$ of bounded size with the following property. In the expansion the type of $b$ over $S$ forces all these old atomic answers over $B$. More precisely, for each such instance on $U\subseteq B$, $|U|\le r_0$, and in **any** other choice of auxiliary orders, it suffices to match the expanded type of $b,S$ and the expanded type of $S,U$ separately. Indeed the first gives the witnessing formula on $b,S$ and the second the universal implication from it to the desired instance. Each template uses a bounded number of parameter tuples from a finite power of $B$; bounded small $B$ can be taken in full. Enlarge $S$ by at most $m_0$ points to cover $F(b)\cap F(B)$ by $F(S)$, using (4).

In the old structure, for each permutation of $F(S)$ which fails to be realizable by an automorphism fixing $S\cup U$ pointwise for **some** $U\subseteq B$ of size at most $r_0$, choose one such witness $U$. Add these witnesses to $S$ to form $C$. The size bound is uniform, for $|F(S)|\le m_0|S|$.

Let $g$ be an old automorphism fixing $C$ and taking $b$ to $b'$ as in (6). Since $g$ preserves $F(C)$ and $F(S)$ setwise, we have $F(b')\cap F(B)\subseteq F(S)$. For any given atomic test on $U$, choose an old automorphism $h$ fixing $S,U$ pointwise and acting on $F(S)$ as $g$ does. This is possible by the choice of $C$. Put $z=h^{-1}b'$. The map $h^{-1}g$ fixes $S,F(S)$ pointwise. Moreover
$$
F(z)\cap F(SU)\subseteq F(S),
$$
since $h$ preserves $F(SU)$ and $F(S)$ setwise. Retain the auxiliary order diagram on $F(SU)$ and put on $F(S z)$ the diagram transported from $F(S b)$ by $h^{-1}g$. They agree on the intersection. In each fibre two finite linear orders agreeing on their common points can be amalgamated, and the resulting finite specification can be included in a dense order without endpoints on that fibre.

Decorated diagrams give the two expanded type matches in this choice of orders. The old atomic answer for $z$ on $U$ is therefore the required one, and the same holds for $b'=hz$. We may use different $h$ and different orders for different tests: each conclusion is in the same **old** structure. Old quantifier elimination proves (6). $\square$

## 7. Finite bounds

Modify the deletion argument in S Theorem 8.3. Choose
$$
n_0>r_0(k+m_0)+r_0+1.
$$
Suppose a finite structure all of whose substructures of size at most $n_0$ embed in $M$ fails to embed, and take a minimal failure, with universe $B\cup\{b\}$. Identify $B$ with an old copy in $M$. Pick distinct $u_1,\ldots,u_{r_0}\in B$ and let $B_j=B\setminus\{u_j\}$. There exists $b_j$ in $M$ realizing the prescribed atomic diagram over $B_j$ by minimality and old homogeneity.

For each $j$ take $C_j$ from the lemma for $b_j,B_j$. Also choose $D_j\subseteq B_j$ of size at most $m_0$ covering
$$
F(u_j)\cap F(B_j)\subseteq F(D_j).
$$
Let $A=\bigcup_j(C_j\cup D_j)$. By the size bound and homogeneity, some $c$ realizes the prescribed diagram over $A$ in $M$. Choose it with
$$
F(c)\cap F(B)\subseteq F(A):
$$
indeed the markers of $c$ outside $F(A)$ have infinite orbit over $A$ and can be moved simultaneously off a finite set. One can use the finite coset covering lemma of B. H. Neumann, or take a copy independent of $B$ over $A$.

For each $j$,
$$
F(A)\cap F(B_j)\ \subseteq\ F(A\cap B_j)\cup F(D_j)=F(A\cap B_j).
$$
This is the reason for the extra witnesses, since the only possible contribution from $A\setminus B_j$ comes from $u_j$. But $c\equiv_{A\cap B_j} b_j$ by old homogeneity, and that base contains $C_j$. Thus (5) for $b_j$ implies $F(c)\cap F(B_j)\subseteq F(C_j)$, and (6) gives $c\equiv_{B_j}b_j$. Each required atomic or equality test involving $b$ uses at most $r_0-1$ other points and is covered by some deletion. This is the forbidden embedding, a contradiction.

## 8. Axioms for the original theory

In addition to finitely many sentences of $T$ we use just the schemes
$$
(\forall i)(\exists^{\ge n}y\in H_i),\qquad n=1,2,\ldots,
\tag{7}
$$
with $i$ ranging over the indicated interpreted index domain. All such assertions translate to $L$ on representatives, counting distinct classes, not representatives. Impose the finitely many interpretation and functionality requirements. If desired, add the disjoint union of the marker sorts and its equal-index relation as a sort and an equivalence, using the finite defining clauses for the quotient maps; this gives the bi-interpretable form of the statement.

Here are details of the **fresh extension axioms**. For each old complete type of a real tuple $a$ of length at most $k$ and a singleton $b$, enumerate the distinct markers
$$
s_1,\ldots,s_t\quad\text{of}\quad F(b)\setminus F(a)
$$
by nondecreasing rank, fixing one joint type for the enumeration. We have $t\le m_0$. Let $P_j(a,s_1,\ldots,s_j)$ isolate the old type of this prefix, so $P_0$ is the type of $a$. Given a prefix before $s_j\in H_i$, the next marker is not in $F(a,s_{<j})$ by (4) and the rank order. Thus it is nonalgebraic even over $a s_{<j}i$, by (3). For this $i$ all but boundedly many points of $H_i$ extend the prefix to $P_j$, by strong minimality. The finite exceptional bound works over every realization of $P_{j-1}$ by conjugacy, choosing $i$ accordingly.

Include the true first-order sentence that for each prefix satisfying $P_{j-1}$ **some** index has this cofinite extension property with that finite bound. At the end include the sentence asserting that each $P_t$ extends by a $b$ of the specified old type over $a$, with the displayed markers exactly $F(b)\setminus F(a)$. These are finitely many finite sentences, including when $t=0$. All the predicates $F$ on bounded tuples here are the fixed old defining formulas. In any model of these sentences and (7) one can therefore extend $a$ by such a $b$ with its new markers avoiding **any given finite set**, choosing one marker at a time. No assumption that the model already has the old algebraic closure calculus is being made.

Also include the finitely many forbidden diagrams from §7, and the following finite local requirements. On real tuples of lengths up to $k+2$, the bounded support predicates used below have their old truth values as functions of the complete atomic diagram. In particular require the old truth values of
$$
F(x)\cap F(y)\subseteq F(a),\qquad |a|\le k,
$$
and of $P_0$ and the real types just used; require the old size bounds on singleton supports. These are finite true axioms by old quantifier elimination.

Take any countable model $N$ of this system. All its finite substructures embed into $M$, so any finite partial isomorphism admits the extension from $N$ to $M$ by homogeneity. In the other direction, let $B\subset M$ be its finite domain and $b$ the next point. Choose $C$ by (5)–(6), enumerated as $a$. In $N$ take the fresh extension over the image of $a$ for the prescribed old type of $a,b$, avoiding the union of the singleton supports of the images of all points of $B$. This union is finite. Embed the resulting finite substructure of $N$ into $M$ aligned over $B$. Its new element $b'$ agrees with $b$ over $C$, and by the local requirements satisfies $F(b')\cap F(y)\subseteq F(C)$ for every $y\in B$. By (4) and (6), $b'\equiv_B b$, proving the required extension. Back-and-forth and downward Löwenheim–Skolem now give the claimed axiomatization.

## 9. Why the schemes cannot all be dropped in the non-distal case

If $M$ is non-distal, some strictly minimal step occurs among our chains: without one, concatenation and algebraic closure as in §2 give distality already in the old structure. We prove non-finite axiomatizability directly.

Take a corresponding infinite strongly minimal imaginary set $Y$ over finite real parameters $c$ (use real representatives of the base), deleting the finite intersection with $\operatorname{acl}(c)$. Thus $Y$ is still definable over $c$. For a finite real tuple $a$ put
$$
G(a)=\operatorname{acl}(ca)\cap Y.
$$
By (2) these supports add by union, and $|G(x)|\le m$ for a fixed bound on real singleton supports.

For any large integer $k$, choose a finite set $J\subset Y$ of size $N>(k+1)m$, and take the induced substructure
$$
M_J=\{x\in M:G(x)\subseteq J\}.
$$
It includes the entries of $c$. For any tuple $a$ in $M_J$ of length at most $k$ and any real $b\in M$, there is $b'\in M_J$ with $b'\equiv_{ca} b$ in $M$. Indeed $G(a)\subseteq J$ has size at most $km$. The distinct points of $G(b)$ outside $G(a)$ can be moved over $ca$ to unused points of $J$: by (2), indiscernibility of the original step and strong minimality, each next distinct point outside $G(a)$ is generic over $ca$ and its predecessors. Equivalently, for $y$ remaining in $Y$, $\operatorname{acl}(cy)\cap Y=\{y\}$ by applying (2) over the original chart base. Use an old automorphism moving this list and fixing $ca$.

It follows by induction on formulas that for tuples $a$ in $M_J$ all formulas over $c$ with tuple length plus quantifier depth at most $k$ have unchanged truth values: use the preceding witness property in the existential step. In particular $M_J$ satisfies any given finite fragment of $T$ if $k$ was chosen large enough.

Yet $M_J$ is not a model of $T$. Choose $k$ also large enough for the fixed domain and equality formulas of the interpretation of $Y$ on one or two representative tuples, and for a formula isolating the parameter-free type of $c$. Thus $c$ still satisfies this formula, and the interpreted quotient over it in $M_J$ injects into $Y$ as computed in $M$. Every represented point is in $J$ by additivity of $G$ on its representative tuple. But $T$ says that **every** tuple of the isolated type of $c$ admits at least $N+1$ pairwise inequivalent representatives. This last assertion is an unpointed sentence, not merely a difference after naming parameters.

This proves the non-distal implication. The converse is S Theorem 8.3. $\square$

The finite bounds and axioms here are existence results; no algorithm extracting them from the language alone, or extension to nonrosy NIP structures, is asserted.
