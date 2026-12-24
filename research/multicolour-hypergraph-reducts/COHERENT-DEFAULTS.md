# Thomas finiteness from coherent defaults and disjoint amalgamation in every dimension

Research draft. Companion to [the free-amalgamation argument](FREE-AMALGAMATION.md). We use its conventions, serial-composition lemma and proof scheme. We specify and prove the changes required when a missing relation is **not** a legal default.

## 1. Scope

**Theorem.** If a countably infinite homogeneous structure in a finite relational language $L$ has an age admitting coherent defaults as defined below, then it has only finitely many first-order reducts up to interdefinability, bounded in number in terms of $L$ alone.

**Consequences.**

1. This applies when the age has $n$-DAP for **every** $n$ (disjoint amalgamation in all dimensions), and to finite free superpositions of such classes and free-amalgamation classes, in disjoint signatures.
2. More generally a bounded-arity first-order reduct of any oligomorphic homogeneous relational structure with $n$-DAP for every $n$ has only finitely many first-order reducts. Here the expanding structure may have a countable relational language with no arity bound.

This is a sufficient condition for Thomas's conjecture, not the full conjecture. It is not a theorem about ordinary strong amalgamation alone. For the definition of $n$-DAP see [Crane–Towsner, Definition 2.17](https://arxiv.org/pdf/1509.06733#page=9); for the related theory of disjoint $n$-amalgamation see [Kruckman](https://arxiv.org/abs/1510.03539). The generic tournament is a test case, **not** a new classification; Bennett's classification is recalled in [Bodirsky–Pinsker–Pongrácz, §2.2.1](https://arxiv.org/pdf/1309.2165#page=5).

### The hypothesis

Let $\mathcal A$ be the age. As in [FREE](FREE-AMALGAMATION.md), a label on a nonempty support $e$ records every relation value with exactly that support, including directed tuples and repetitions. Use ordered coordinates for the finite list of bits in the label. Set $r$ to the maximum arity, or at least one. Labels on larger sets are empty. The **boundary** at $e$ is the diagram on all its proper subsets. Choose, for each size at most $r$, a table
$$
 d_e(\text{ordered boundary})=\text{label on }e,
$$
natural under order-preserving relabelling. It is harmless to make these tables total on formal inputs. They need not give realizable labels in contexts not required below.

We say the tables give **coherent defaults** if the following holds. On two finite sets $S,T$ carrying compatible diagrams in $\mathcal A$, give their union *any* auxiliary linear order. Keep all labels internal to either side. Fill labels on every support meeting both $S\setminus T$ and $T\setminus S$ in order of increasing size by the displayed table, using the order of the support and its already specified boundary. The resulting diagram must always be in $\mathcal A$.

The tables cannot inspect the sides, the size of the whole set, or the order outside the support. Thus this fill commutes with restriction to any subset, using the restricted sides and order. It is essential that the same default is used for a given ordered boundary regardless of **which** pair of points in the support comes from opposite sides.

Free amalgamation permits all-zero tables. For $n$-DAP in every dimension, every compatible list of diagrams on the sets $[n]\setminus\{i\}$, $1\le i\le n$, extends to $[n]$. For each realizable ordered boundary choose one filling (for instance the first in a fixed finite list). In constructing a default amalgam all restrictions to supports are valid by induction on size, including beyond $r$ where the boundary already dictates every relation and $n$-DAP ensures validity. This proves the hypothesis. Free superpositions, meaning that the restrictions to each signature independently belong to their prescribed ages, use the tables componentwise.

Two stress tests:

* On tournaments choose the orientation from the earlier point to the later one as default. Keeping no arc is illegal. If the order is reversed the default may change too.
* Superpose a triangle-free undirected graph and an arbitrary tournament. One may also permit a ternary hyperedge independently on just those triples that form a directed cycle and contain exactly one graph edge. Use no crossing graph edges, forward crossing tournament arcs, and no crossing hyperedges. This works since every old hyperedge retains its internal boundary. This age is neither free in the displayed language (an arc is mandatory) nor $3$-DAP (three graph edges could be requested). It has amalgamation by the indicated fill. More generally one can add arbitrary higher labels with nonempty choices depending on the induced lower diagram, provided any compatible such choices are allowed.

For contrast, finite linear orders have ordinary strong amalgamation, but no coherent defaults in the order signature. When two points have a common third point forced strictly between them, the missing comparison is forced; it can be forced either way with the very same auxiliary order on the two points. Their singleton labels are identical.

## 2. Ramsey property without a new Ramsey hypothesis

We prove that all auxiliary orderings of $\mathcal A$ form a Ramsey class for induced embeddings. We use only the free-amalgamation Ramsey theorem of Nešetřil and Rödl in the form [Evans–Hubička–Nešetřil, Theorem 1.2](https://arxiv.org/pdf/1705.02379#page=3).

Use an unordered relational code language. On each nonempty support of size $s\le r$, one can put either no code or one ordered list of its $s$ distinct points carrying one of the possible $s$-labels. Formally these are $s$-ary predicates, one per label, with at most one tuple across all predicates and all enumerations of the same support. Given a code and a linear order:

1. Ignore every coded tuple not increasing in this order.
2. Decode in increasing order of support size. Retain the label on any surviving tuple; if none survives, fill the label by the default table on the boundary already decoded.

This commutes with induced ordered embeddings of codes: on the image of each support, presence, absence and the listed order of any coded tuple are preserved and reflected. A tuple is discarded on the source exactly when it is discarded on the image. Default choices on the nonretained supports then agree by induction on size.

Let $\mathcal E$ be the class of codes which decode to members of $\mathcal A$ for **every** linear order. This is hereditary. It has free amalgamation: in an unordered free amalgam of codes no tuple is present on a crossing support. In any chosen order the two sides decode validly and agree on their intersection; the remaining labels are exactly the coherent default fill.

Given $A\in\mathcal A$ with an auxiliary order, form its canonical code by recording the increasing tuple and actual label on each support where the label differs from the default for that boundary. This encoding commutes with ordered induced embeddings, and decodes back to $A$ in the reference order. It is in $\mathcal E$. To prove this last assertion, induct on the size of $A$ and choose a different order. Some pair $x,y$ is inverted. Every coded tuple containing both points is discarded. The restrictions omitting $x$ or omitting $y$ decode validly by induction, since canonical encoding commutes with restriction in the reference order. The full decode is their coherent default fill in the new order. This proves the assertion.

Apply the free-amalgamation Ramsey theorem to the canonically encoded ordered patterns and decode its ordered witness. Colourings of embeddings of the smaller pattern pull back to colourings of its code embeddings. Inside the resulting homogeneous copy of the larger code every ordered embedding of the smaller original pattern into the larger original pattern lifts by canonical encoding. The decoded copy is therefore homogeneous for the original colouring, regardless of extra embeddings elsewhere.

### Outside structures over constants

Fix a raw diagram $A$ on a finite ordered $F$. The outside language of [FREE, Lemma 2](FREE-AMALGAMATION.md) records all relations with constants from $F$ substituted in any slots, keeping at least one outside argument, interpreted on outside vertices. Its age here consists of exactly the extensions of $A$ by outside vertices, expressed in that language. This class also admits coherent defaults.

Indeed, give an outside set $O$ its order and use the **reference order**
$$
 F\ \text{first},\qquad O\ \text{second},                               \tag{1}
$$
preserving the individual orders. For an outside support $U\ne\varnothing$, a full outside label comprises all the original labels with supports $H\sqcup U$ for $H\subseteq F$, $|H|+|U|\le r$. Its default is obtained by computing those original defaults in increasing order of $|H|$, with the reference order (1). Their proper boundaries are known, either from $A$, from proper outside subsets of $U$, or from the earlier calculations for the same $U$. This is a table on the ordered outside boundary with $A$ fixed. Filling the crossing outside labels in an amalgam is exactly filling the original crossing labels over the sides each enlarged by $F$, since these are the same recursions respecting proper subsets. Hence the required class has the Ramsey property just proved. It also has joint embedding by default amalgamation.

Consequently the raw canonization conclusion of [FREE, Lemma 2](FREE-AMALGAMATION.md) holds verbatim: over any fixed equivalent pair $A\sim B$ on $F$ we have a simultaneous equivalent output $Y^0(D)$ extending $B$ on raw extensions $D$ of $A$, natural for ordered restriction on outside vertices. The raw choice knows no interleaving between constants and outside indices.

## 3. Correction with two orders

We give details of the transfer, since using the wrong order in the default tests would allow information from hidden constants to enter the transformations.

Fix a closed overgroup and the associated equivalences as in [FREE, §1](FREE-AMALGAMATION.md). Choose the minimal idempotent local retraction $\rho$ there and write $\mathcal D$ for its ordered image. [FREE, Lemma 1](FREE-AMALGAMATION.md) and the proof of minimality require only hereditarity, finite relational tables, and transitivity of equivalence. They apply unchanged. Thus any admissible rule supported on a marked set of at most $r$ points, total on $\mathcal D$ in every mark interleaving, is invertible there with a supported inverse. Recall that support means the rule only changes labels whose supports contain all marks, and it commutes with restriction containing the marks. There is no requirement of commutation among such rules. In particular their serial pass through all possible mark sets in lexicographic order is an admissible local endomap of $\mathcal D$; its composition with $\rho$ is an admissible map on the full age.

Fix reduced $A\sim B$ on ordered $F$ and the raw choice above. There are **two** orders on $F\sqcup O$:

* use (1) for all default calculations, including the active-set tests;
* use an arbitrary **working interleaving**, extending both individual orders, for $\rho$, membership in $\mathcal D$, and all supported operations.

For a raw input $D$ use $Y=\rho(Y^0(D))$ in the working interleaving. Throughout we maintain that $Y$ is reduced and equivalent to $D$, and that its label on $e=H\sqcup V$, $H\subseteq F$, $V\subseteq O$, uses only the raw data on $F\sqcup V$ (with the fixed order of $F$) and the working order restricted to $e$. In particular this label cannot read any working gap relative to $F\setminus H$. As before we seek agreement with the input on $e$ whenever $D|_e$ is reduced in its working order.

Process $J\subseteq F$, $|J|\le r$, by increasing size, aiming to normalize supports with constant part exactly $J$. For $V\subseteq O$ define
$$
 S_J(V)=\bigcup\{e\cap O:e\subseteq F\sqcup V,\ 1\le |e|\le r,\
 e\cap(F\setminus J)\ne\varnothing,\
 D(e)\ne d_e(\partial D|_e)\}.                                      \tag{2}
$$
In (2) labels and boundaries are read **in the reference order**. A present fact need not make its support active; a deviation from the specified default does. A default/nondefault decision on $e$ is unchanged on restriction containing $e$ since the boundary and reference order are unchanged. Consequently $S_J(X)\subseteq S_J(V)$ for $X\subseteq V$, and $X=S_J(V)$ implies $S_J(X)=X$.

For the step at $J$, handle sizes $t=|S_J(V)|$ in increasing order up to $r-|J|$.

**Constructing a supported operation.** Fix $t$ outside marks $X$, an order on $J\sqcup X$ extending that of $J$, and a raw pattern $W$ on $F\sqcup X$ extending $A$ with $S_J(X)=X$. On an arbitrary reduced diagram $C$ with marks $J\sqcup X$ and other indices $Z$, do nothing unless its marked restriction agrees with $W|_{J\sqcup X}$ as a diagram. In case of agreement:

1. Take fresh copies of the missing $F\setminus J$. Amalgamate $W$ with $C$ over $J\sqcup X$ by the default fill using the reference order $F$ followed by $X\sqcup Z$ in the order inherited from $C$. This need not extend the working order on $C$ across $J$, and is not meant to. Coherent defaults apply because these sides are valid diagrams and any auxiliary order is permitted.
2. Choose a working interleaving extending the working order on $C$ and the order on $F$; possible since these agree on $J$. Apply the current $Y$ to the amalgam and return its restriction to $C$'s index set.

This is a total endomap on the reduced diagrams, by heredity of $\mathcal D$ and the equivalence property of $Y$. Each returned label is independent of the choice at step 2 by the maintained locality. Indeed the raw data on $F\sqcup V$ use the fixed reference order and are independent of that choice, even if some defaults involve missing constants. The amalgam commutes with restriction containing the marks, as does the returned diagram. The rule is supported: all labels missing part of $J$ are unchanged by the earlier outer stages. For a support $J\sqcup V$ missing part of $X$, every deviation in (2) involving an outside vertex lies entirely on $F\sqcup X$, because all supports meeting both $F\setminus J$ and $Z$ were filled by the same reference defaults. Thus $S_J(V)\subseteq V\cap X$ and the earlier inner stages ensure agreement there too. Here the visible restrictions are reduced in their working order as restrictions of $C$. The supported inverse therefore exists.

**Applying the correction.** As in [FREE, §4.2](FREE-AMALGAMATION.md), select all $t$-sets $X\subseteq O$ with $S_J(X)=X$, taking $W=D|_{F\sqcup X}$ and the working order on $J\sqcup X$. Choose all inverse rules from $Y$ at entry to the $t$-step and apply them serially to the current output in lexicographic order of $X$. At this application the actual other constants are simply unmarked points. When a rule internally uses fresh hidden constants to define its table, these are separate from the unmarked points.

On $H\sqcup V$ only selections with $J\subseteq H$ and $X\subseteq V$ matter. Selection uses the raw restriction on $F\sqcup V$ with reference order (1), together with the relative working positions of the marks. Both inverse action and the order of the surviving steps are determined on the visible support. Thus locality persists, with no dependence on the working positions of $F\setminus H$.

On $J\sqcup V$ with $D|_{J\sqcup V}$ reduced, only $X\subseteq S_J(V)$ can act. If $|S_J(V)|<t$ none does. If $|S_J(V)|=t$ the unique eligible set is $X=S_J(V)$. Every support meeting $F\setminus J$ and $V\setminus X$ has the prescribed default by (2). Hence the raw diagram on $F\sqcup V$ is exactly the default amalgam of $W$ and $D|_{J\sqcup V}$: prove this by increasing support size, using equality of the two boundaries and the **same reference order** at each crossing support. The previous output on $J\sqcup V$ is precisely the rule applied to $D|_{J\sqcup V}$, so the inverse restores it.

This completes the two inductions. At $O=\varnothing$ the resulting product sends $B$ to $A$. The finite table count of [FREE, §5](FREE-AMALGAMATION.md) proves the theorem.

For example, in the tournament test an arc from a missing constant $f$ to an outside point $z$ is the default even when the working order puts $z$ before $f$. Reversing its default according to the latter position would change (2) on a support which cannot see that position. The separation of orders is what avoids this error.

## 4. Bounded-arity reducts of infinite-language expansions

Let $N$ be a countably infinite oligomorphic homogeneous relational structure with $n$-DAP in every dimension, and let $M$ on the same domain be a parameter-free first-order reduct with all arities at most $s$, where $s\ge1$. Take $N_{\le s}$ to name just the orbits of $\operatorname{Aut}(N)$ on injective tuples of lengths at most $s$. This is a finite relational language. Every relation of $M$ is definable there by orbit and equality patterns.

We check both $n$-DAP and homogeneity of $N_{\le s}$, since simply deleting relation symbols need not preserve either. On a set of size at most $s$, its $N_{\le s}$-diagram determines its entire induced $N$-diagram, by the orbit of an enumeration. More generally, suppose that on all subsets of size at most $s$ we specify compatible diagrams from $N_{\le s}$, interpreting compatibility by restriction. They give compatible $N$-diagrams there. Extend these to larger sets in order of increasing size by $n$-DAP in $N$, since at each step all codimension-one faces have already been specified compatibly. This proves realizability of the entire system in $N$. The same argument works when a prescribed induced $N$-diagram on an old subset must be retained: use its specified restrictions whenever the set under consideration is wholly old.

Given a compatible boundary on $n$ indices in the age of $N_{\le s}$, for $n\le s$ use $n$-DAP directly on the recovered boundary in $N$, and for $n>s$ use the preceding construction. For homogeneity, given a finite partial isomorphism of $N_{\le s}$, prescribe a one-point extension on the target with the required small diagrams and the full *old target* $N$-diagram retained. The preceding construction realizes this in the age of $N$, and homogeneity of $N$ realizes it over the actual old target. Back-and-forth proves homogeneity of $N_{\le s}$. Therefore the theorem applies to $N_{\le s}$, and all reducts of $M$ are reducts of this one finite-language structure. $\square$
