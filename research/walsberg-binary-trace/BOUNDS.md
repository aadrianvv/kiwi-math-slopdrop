# A single finite-incidence invariant for the dense-order core class

Research draft. Proposed proof dependent on proposed intermediates; not externally verified.

## 1. Criterion

Let $\mathcal D$ consist of the countably infinite NIP structures which are parameter-free first-order reducts of homogeneous structures in finite binary relational languages. The ambient homogeneous structure need not be NIP. Languages of reducts may be countable. We compare up to isomorphism and first-order interdefinability without parameters.

For an $\omega$-categorical $M$ define
$$
b(M)=\max_{x,y\in M}\ \max_E |M/E|,
$$
where $E$ ranges over the **finite-index** equivalence relations on the **single real sort** definable over $x,y$. Repetition of parameters is allowed. Equivalently this is the maximum number of strong $1$-types over a pair of reals. Indeed, at fixed $x,y$ there are finitely many definable relations of this arity over those parameters. Their finite-index equivalences have a common finest one, and its classes are algebraic imaginaries over $x,y$. Conversely agreement on a formula with an algebraic parameter over $x,y$ and all its finitely many conjugates gives such an equivalence by oligomorphicity. There are only finitely many orbits of parameter pairs.

**Theorem.** A family in $\mathcal D$ is finite up to the indicated equivalence if and only if $b(M)$ is bounded on the family.

In particular the criterion applies to arbitrary families of rosy finitely homogeneous NIP structures, by the proposed [Grid] theorem. The converse direction is immediate. We prove sufficiency.

For comparison, [Simon, Theorem 6.28](https://arxiv.org/pdf/1807.07102v5#page=83) gives a finiteness conclusion using the number of **ordinary 4-types** in the primitive rank-one setting there; see also the discussion after Conjecture 8.1. Our class and invariant differ. No fixed ordinary tuple length would work on all of $\mathcal D$: consider an equivalence relation with infinitely many classes of the same finite size $k$, with $k$ unbounded. For any fixed tuple length the orbit count stabilizes, whereas naming a point allows its whole finite class to be split into singleton equivalence classes, with the complement one more class. Even **one** real parameter in the definition of $b$ is not enough; see §5.

We use the following **proposed** intermediates in this folder:

* [Grid](GRID.md), especially §§3–7, including its dependency on [T](PROOF.md) as specified in the appendix there;
* [Thomas](THOMAS.md), its finiteness theorem and the prime carriers and palette transport of §§5–7.

The main issue is getting a uniform bound for the size of a *raw word interpretation*, not merely bounding a fixed tuple orbit count in $M$. The interpretation can have arbitrarily complicated individual predicates. The final passage through a binary expansion and [Thomas] deals with all arities at once.

## 2. Prime generators and order coordinates

Fix $b(M)\le b$, write $H=\operatorname{Aut}(M)$, and use “bounded” to mean in terms of $b$ alone. We recall one immediate consequence of the definition:
$$
\text{every open finite-index subgroup of }H_{xy}
\text{ has at most } b\text{ orbits on }M.
\tag{2.1}
$$
Pass to its normal core in $H_{xy}$. This is still open of finite index, so contains the stabilizer of finitely many real points in addition to $x,y$. Its orbit equivalence has finite index and is $H_{xy}$-invariant, hence is definable over $x,y$. This proves (2.1). In particular we can fix **arbitrary finite amounts of algebraic data** over $x,y$ before counting point orbits. No uniform bound on the degrees of that data is required.

Use the finite distributive lattice of algebraically closed sets in imaginaries under a singleton closure $\operatorname{acl}(x)$ from [Grid] §4. Each member $D$ is finitely generated and has the form
$$
D=\operatorname{acl}(x)\cap\operatorname{acl}(y)
$$
for a real $y$, by taking a copy of $x$ independent of $x$ over generators of $D$. Along a strictly increasing chain these witnesses have different $H_x$-orbits, since the ranks of the intersections increase. By (2.1) the rank of every singleton closure is bounded by $b$. Equivalently it has at most $b$ primes below it, by the downset representation. Write $S(x)$ for those primes, called the support of $x$.

Use the canonical generator $p=p_P$ of each prime $P$ occurring in a support, as in [Thomas] §5. This is one imaginary element, represented by a pair of reals modulo equality of the intersections just described, and $\operatorname{acl}(p)=P$. It suffices for the formats in [Grid] (4.5). Let $u$ enumerate the generators of all strict predecessor primes of $P$. All enumerations may be used. There are boundedly many orbits of $(u,p)$: use a real $x$ with $P\in S(x)$, at most $b$ singleton orbits, at most $b$ choices of $P$ in the support and at most $b!$ enumerations.

Apply the common order construction of [Grid] §§3–5 in these formats, altogether. We use notation from [Thomas] §§5–7, with $A=M$, not assuming we have yet bounded any auxiliary group or carrier there. A prime has a set $D_P$ of $n$ fresh order positions: the proper positions in its closure but not in the closure of $u$, counted modulo the identifications of reverse partners. Each comes with an order index algebraic over $u$. All old proper positions over $u$ occur in $D_Q$ for predecessor primes $Q$. Anchors are cuts algebraic over the index alone. For a decorated prime list all its fresh positions, choosing orientations among partners; as base $a$ use $u$, the relevant indices, partners and enumerations of the algebraic cuts over $u$ on those orders. All additional base entries are algebraic over $u$. The joint type of these data gives a chamber: strict order and cyclic order patterns of the positions in the indicated gaps, as in [Thomas] §6. The orbit of the decorated prime over the base projects densely throughout this chamber.

**Claim 1.** For every prime, $2^n\le b^2$.

For $n>0$ take $x$ supporting $P$, fix its decoration and base, and take small pairwise separated open intervals about the fresh positions on their respective lines or circles, inside the chamber. Use a consistent orientation on each actual order. By density obtain a second instance of the decoration over the same base with positions $d'_j$ immediately to the right of the original $d_j$ in these intervals (in the oriented sense, not as immediate successors). Its prime is supported by some real $y$. The indices and all $d_j,d'_j$, with orientations, are algebraic over $x,y$.

For each of the $2^n$ bit patterns take a third instance over the same base, placing position $j$ in the directed interval $(d_j,d'_j)$ for bit one and just before $d_j$ in its small interval for bit zero. All choices are possible by density. The bit pattern is detected even on the **undecorated** third prime: test whether any of its fresh positions lies in each marked interval, using the reverse identifications. The other small intervals in the same order are disjoint from that interval. This is invariant under an open finite-index subgroup of $H_{xy}$ fixing the marked data. Its orbits on primes are at most $b^2$: at most $b$ real orbits by (2.1), at most $b$ primes supported per representative. This proves the claim. $\square$

**Claim 2.** The numbers of anchors, decorations, joint orbit formats, and bases $a$ over a given eligible $u$ are bounded.

Take an occurring order with oriented index $i$. The anchor set is finite for the given structure. As explained in [Thomas] §6, a minimal line has no internal anchors, and on a circle with anchors every complementary arc contains an occurring position. Indeed the arc family is transitive over the oriented index by minimality, and there is an occurring proper position. Choose one real $x$ supporting a prime using that order. Fix $i$ and all its anchors by passing to an open finite-index subgroup of $H_x$, possible since $i\in\operatorname{acl}(x)$. The number of its orbits on occurring positions is bounded: each is represented by one of at most $b$ supporting reals, a prime in that support, and one of its boundedly many fresh positions with a choice of orientation. Thus there are boundedly many complementary arcs, and hence anchors.

It follows that all decoration and base choices **for a given prime and predecessor list** are bounded in number: the old cuts are anchors or proper positions from the bounded list of predecessors. This bounds the numbers of decorated orbit formats. There is a further point when **only** $u$ is fixed. Choose a real $x$ supporting one prime with this predecessor list. Every possible additional base tuple is algebraic over $u$ and hence over $x$. They form a finite set for the given $M,u$, by the finite lists of sorts and oligomorphicity, not yet uniformly. Fix all of them by an open finite-index subgroup of $H_x$. Every one arises from some decorated prime, and this subgroup has boundedly many orbits on such primes by (2.1) and the bounds per prime just proved. This gives the desired uniform bound over $u$. $\square$

## 3. The size of a local palette

For a fixed orbit of decorated prime $c$ over $a$, when $n=0$ there is a finite invariant partition into strongly minimal classes by [Grid] §§3 and 5. When $n>0$, let $J$ be a box in the chamber with endpoints in the occurring positions, as in [Thomas] §6. Write $E_J$ for the palette there. Recall:

1. Each class projects densely in $J$.
2. If $I\subseteq J$ are boxes, classes on $I$ refine those on $J$ by restriction, and the resulting map from classes on $I$ to classes on $J$ is a bijection.
3. The construction is equivariant, and each box has finitely many classes.

For clarity, the bijection uses only the *nonuniform* finiteness in [Grid] §5 and the endpoint argument in [Thomas] §7: for fixed $M,a$ there is a maximum number of classes by oligomorphicity on endpoint lists. A maximizing box can be moved over $a$ to contain a given box by endpoint density. Since every refinement is surjective, every box is maximizing. No bound on the orbit count over its endpoints is assumed here.

**Claim 3.** The size of each palette is bounded in terms of $b$.

In dimension zero, choose $x$ supporting an instance. Fix $a$ and the finite set of classes pointwise by an open finite-index subgroup of $H_x$; the classes are permuted over $a$ and fixing one representative fixes its class. The number of orbits on decorated primes is bounded, as in Claim 2, so the number of classes is bounded.

In positive dimension, the endpoints of $J$ need not be algebraic over any one supporting point. Instead choose an instance $c$ in $J$, supported by $x$, and consider the **germs of classes at its position tuple $d$**. These are the classes of any box around $d$ identified with the classes of smaller boxes around $d$ by the bijections above. Any two such boxes have a common smaller one there. The group fixing $a,c$ acts on this finite set; the action is continuous since a box with its endpoints and a representative of a class specifies a germ. Thus an open finite-index subgroup $K\le H_x$ fixes $a,c$ and all these germs, since $a,c$ are algebraic over $x$.

Choose one representative of every class on $J$ whose positions lie strictly after $d_j$ inside the corresponding interval of $J$, using its given orientation. This is possible by density. Two representatives in the same $K$-orbit belong to the same class. Indeed if $k\in K$ takes the first to the second, the transported class on $kJ$ and the original class on $J$ have the same germ at $d$. Both boxes contain, coordinate by coordinate, the full closed oriented segment from $d_j$ to the corresponding position of the second representative. This handles circles too: the two intervals may have disconnected intersection, but those two endpoints are in the **same** intersection component since the oriented arc is in both intervals. Hence a common smaller box contains both $d$ and the position tuple of the second representative. Restricting to this box identifies the classes there, as required. The bounded orbit count of $K$ on decorated primes now gives the claim. $\square$

## 4. Uniform interpretation and finiteness

Run [Grid] §§6–7 with the preceding prime formats. All generator words have boundedly many shapes of bounded length. Indeed the reference depth is bounded by the singleton rank, branching by the support size, numbers of time and position letters by Claim 1, and format, base and palette multiplicities by Claims 2 and 3. This is a bound on syntax, not on the number of possible orbit diagrams of arbitrarily many occupied words.

Modify **only the real output words** as follows. For each list of at most $b$ occupied generator slots enumerate all real elements whose *entire support* is the set of primes in that list. Include the empty list. If this fibre is nonempty, take a point $x$ there. All the points in the fibre are algebraic over $x$, since their closures are generated by exactly the same primes. There are at most $b$ such points: the finite real algebraic closure of $x$ can be fixed pointwise by an open finite-index subgroup of $H_x$, and (2.1) applies. Thus at most $b$ output tags per list suffice. We do not need a uniform bound on the size of arbitrary joint algebraic closures.

This modification does not affect the grid lemma, which uses no output words. Enumeration of each whole fibre is preserved by the Ramsey extraction because it is determined by the joint orbit type of the inputs and all output slots. In the elementary copy construction each real point has its whole support among the chosen generator slots. Its image has the corresponding support by invariance on the joint type of the real and its support list. Thus it is still among the outputs. The Ramsey color counts for fixed subalphabet sizes need only be finite for each $M$ separately, not uniform in $b$.

Consequently [Grid] §7 gives a word interpretation in $(\mathbb Q;<)$ whose model-complete core is the orbit expansion of $M$, with a bound in terms of $b$ alone on the lengths and numbers of shapes. Padding and equality-pattern tags give a common bounded power of the rationals. As in [Thomas] §1 pass to the unquotiented word domain and take its structure of all unary and binary coordinate order and equality patterns. This has uniformly bounded finite signature. It is homogeneous, NIP and Ramsey, and its age is **3-bounded**: the pattern coordinates on an alleged finite member specify a total preorder of all letter occurrences, since consistency of comparisons and transitivity can be tested on triples of words. Realize the resulting finite quotient order in the rationals; distinct words stay distinct since pair patterns are allowed. Domain membership is unary.

By [Mottet–Pinsker, Theorem 4 and the proof of Lemma 9](https://arxiv.org/pdf/2004.05936#page=6), as in [Thomas] §1, $M$ is a reduct of a homogeneous substructure in that binary language which is still 3-bounded: the additional forbidden diagrams needed there have size at most the maximum arity (one can include all smaller missing sizes as well). It is still NIP by homogeneity and restriction of quantifier-free formulas. There are only finitely many possible resulting ages, hence finitely many homogeneous structures up to isomorphism. For each, [Thomas] gives only finitely many reducts up to interdefinability. This proves the theorem. $\square$

## 5. Why two parameters

For each $n\ge1$ take the countable homogeneous structure of $n$ independent named oriented circular orders: the age is all finite sets with $n$ circular orders, embedded as induced substructures. This class has amalgamation, since each circular order can be amalgamated separately on the free set amalgam. The structure belongs to $\mathcal D$. Indeed take the countable generic $n$ independent linear orders and pass to their cyclic orientations. This has the indicated age and extension property: cut a proposed finite circular extension separately in each order in the gap giving the existing linearization on the old finite set, then use linear extension in the generic structure. The linear expansion is binary homogeneous and NIP by quantifier elimination, since its atoms are order comparisons and equalities.

Fix a point $x$. On the complement the orders cut at $x$ are again the generic $n$ independent linear orders, with full automorphism group induced by $H_x$. In particular this action is transitive and preserves no nontrivial finite-index equivalence. To see the latter directly, the color of an ordered pair of distinct points is its $n$ comparison signs. For any prescribed signs and any length there is a sequence whose pairs, in index order, have those signs. Any finite-index invariant equivalence must identify two terms, hence every pair of those signs. This holds for all signatures. Thus the largest index over one parameter is exactly two.

Over two distinct parameters, membership in the oriented interval between them in each circular order gives $2^n$ realized bit patterns. Hence $b(M)$ is unbounded in this family. This shows that one parameter cannot replace two, even in the finitely homogeneous case.
