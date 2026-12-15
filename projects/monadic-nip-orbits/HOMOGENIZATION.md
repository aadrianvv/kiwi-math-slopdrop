# Finite homogenization and finite bounds from labelled orbit wqo

These are proposed consequences of [UNBOUNDED](UNBOUNDED.md), including its [guard](EXPONENTIAL.md) and [patch](PATCHES.md) dependencies, not externally verified. The arguments from labelled wqo below are elementary and do not require the unlabelled converse.

## 1. Statements

Let $M$ be a countably infinite $\omega$-categorical structure in a countable language. Assume that it is **monadically NIP**: every expansion of a model of its theory by unary predicates is NIP. Put $G=\operatorname{Aut}(M)$ with its pointwise convergence topology. Then:

1. $M$ is parameter-free first-order interdefinable, on the same domain, with a homogeneous structure $M_0$ in a **finite relational language**. One can take all orbit predicates of $G$ through some bounded arity.
2. Every such homogeneous finite relational presentation is **finitely bounded**: a finite structure in that language embeds in it iff it omits each member of a finite list of finite structures as an induced substructure.
3. $G$ is **G-finite** in Lascar's terminology: for every open subgroup $U\le G$, the intersection $U^\circ$ of all open finite-index subgroups of $U$ has finite index in $U$. Equivalently one can intersect the open normal subgroups of finite index, by taking finite-index cores. See [Bodirsky, *Automorphism Groups*, Definition 6.6.13](https://wwwpub.zih.tu-dresden.de/~bodirsky/Automorphism-Groups.pdf#page=118).

Homogeneity means that every isomorphism of finite induced substructures extends to an automorphism. We use purely relational presentations without constants; a named point can instead be named by a singleton predicate for the purpose of describing its automorphism group. In the original structure functions can be handled via their graphs. We are not claiming finite boundedness in the original language. Interdefinability does not require the original presentation to be homogeneous, or even to use a bounded-arity signature.

In particular there are at most countably many such structures up to interdefinability and change of underlying set: finite relational languages up to renaming and finite forbidden lists give countably many choices, and a homogeneous structure is determined by its age by back-and-forth. The claims include structures with at most exponential growth of the number of orbits on unordered finite sets, by the known implication to monadic NIP recalled in [EXPONENTIAL, §1](EXPONENTIAL.md). No uniform effective bounds on the presenting language or the forbidden list are asserted.

**Comparison.** For $\omega$-categorical monadically stable structures, finite homogenization goes back to Lachlan, and finite boundedness follows with Knight–Lachlan; see [Bodor, *Classification of $\omega$-categorical monadically stable structures*, §1.1 and Theorem 4.9](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/classification-of-omega-categorical-monadically-stable-structures/5511A2BD8D0094442186848A1BF84978). [Bodor, *Structures with not too fast unlabelled growth*, §§1.1–1.2](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/structures-with-not-too-fast-unlabelled-growth/F96E4D6688BE25AA1DFF82321B12AA49) gives these conclusions and countability for the class $\mathscr S$ with no polynomial $p$ giving the lower bound $2^n/p(n)$ on unlabelled orbit growth, including the subexponential case. Here we require no such small growth bound or stability. We do not assert interpretability in the rationals with order.

## 2. Two named points force a finite arity

Use the theorem of [UNBOUNDED, §1](UNBOUNDED.md): for any finite set of colours, finite subsets of $M$ with arbitrary colours are wqo under the relation of being carried by an element of $G$ onto a colour-preserving subset. This means that each infinite sequence has such a comparison from an earlier member to a later one.

In fact we need here only the restriction to configurations
$$
 (x,y;A),\qquad x\ne y,\qquad A\subset M\setminus\{x,y\}\ \text{finite},
$$
with $x$ red, $y$ blue and $A$ unmarked. Say that a configuration separates if $x,y$ are in different orbits of the pointwise stabilizer $G_A$. Separation is inherited upwards under these embeddings: pull back a proposed match by conjugation. Thus every separating configuration contains a separating subconfiguration with the **same two names** and at most $k$ unmarked points, for one finite $k$. Otherwise successively take separating configurations above which none of the preceding ones embeds, by asking for one with no separating subconfiguration as small as any preceding one. This contradicts wqo.

Put $r=\max(2,k+1)$. If two tuples agree in orbit on each list of at most $r$ corresponding coordinates, they agree in full orbit. Indeed a counterexample of minimal length $n$ has $n>r$ and has no repetitions by the equality pattern and minimality. Align the first $n-1$ entries by an automorphism, using minimality once more, and let $A$ be the common set of those entries. The remaining entries $x,y$ are distinct and $(x,y;A)$ separates. Its small witness $A_0\subseteq A$ gives a disagreement on at most $k+1$ corresponding coordinates, a contradiction.

Naming all tuple orbits through length $r$ therefore gives a homogeneous structure with automorphism group exactly $G$. The language is finite by oligomorphicity. The orbit predicates are parameter-free definable in $M$ by $\omega$-categoricity; conversely each relation of $M$, including any graph of a function or named singleton, is definable from the finite orbit language by the arity argument. This proves (1).

## 3. A separate finite-obstruction argument

Here we use wqo for larger **finite** sets of colours. Compare the labelled-wqo bounds principle of Pouzet (1972) recalled for relational structures in [Oudrar–Pouzet–Zaguia, §3.2.2, Theorem 1](https://arxiv.org/pdf/2206.01557#page=6). We give the argument for homogeneous structures of any finite relational signature, as in the earlier [Ramsey draft, §1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/monadic-nip-homogeneous-binary/HOMOGENEOUS-RAMSEY.md). No assertion about minimal excluded structures is inferred merely from plain age-wqo.

Let $M_0$ be a homogeneous finite relational presentation with automorphism group $G$, and let $d\ge2$ bound its arities. A minimal forbidden $B$ is a finite structure not embeddable into $M_0$ whose proper induced substructures all embed. If there are infinitely many pairwise nonisomorphic such structures, take a sequence all of sizes at least $d+1$. In each $B$ choose distinct $x_1,\dots,x_{d+1}$ and let $A$ be the remaining points. For $1\le i\le d+1$ realize $B-\{x_i\}$ separately in $M_0$ by embeddings $e_i$, agreeing pointwise on $A$ by homogeneity.

Take the finite union of these images in $M_0$. Give each point $v$ the colour
$$
 \{(i,j):1\le i,j\le d+1,\ i\ne j,\ e_i(x_j)=v\}.
$$
The empty colour denotes precisely the common image of $A$. We allow arbitrary coincidences of special points from different copies and require **equality** of the entire colours.

A forward colour-preserving match of two unions by $g\in G$ exists by wqo. Map the first $B$ into the second $B'$ by $x_j\mapsto x'_j$ and the induced injection of the cores from $g$. This is injective and on each deletion it commutes with $g$ through $e_i,e_i'$ by the colours. Every atomic test, including repeated arguments, lies in at least one such deletion, so is preserved and reflected. This embeds $B$ in $B'$, contradicting minimality and nonisomorphism. The finitely many minimal forbidden structures give (2).

## 4. Finite residuals

A failure of monadic NIP in a countable-language **$\omega$-categorical** $P$ already occurs on some unary expansion of $P$ itself: retain the finite language of added predicates used by an IP formula and take a countable elementary submodel containing the finite tables of all sizes. Its reduct is isomorphic to $P$. If each relation of $P$ on the same domain is definable in $M$ with finitely many parameters per relation, translate the formula using those definitions, treating the fixed parameters as additional coordinates. This contradicts monadic NIP of $M$.

Let $U\le G$ be open. It contains some $G_F$ for $F$ finite and hence is itself oligomorphic. It is closed. By [EXPONENTIAL, §3, residual lemma](EXPONENTIAL.md), $U^\circ$ is closed, normal and oligomorphic. For completeness: for each arity the orbit equivalence relations of open normal subgroups of finite index in $U$ are $U$-invariant, so there are only finitely many possibilities. Their intersection is attained by a finite intersection of such subgroups, and has finitely many classes. These intersection relations admit one-point extension on either side by using the attaining subgroup at the next arity. Back-and-forth yields exactly the orbits of $U^\circ$, since every open subgroup is closed in $U$.

For any closed normal oligomorphic $L\trianglelefteq U$ apply (1) to its canonical structure $P_L$ naming all tuple orbits. Indeed this has automorphism group $L$ by closedness, hence is $\omega$-categorical. Each fixed arity's $L$-orbit equivalence is $U$-invariant, thus $G_F$-invariant, hence definable in $M$ over $F$. Naming a representative of an individual orbit therefore defines it over finitely many parameters, so the preceding change-of-language argument applies.

By (1), $L$ is determined as a permutation group by finitely many of its orbit predicates. For each of their arities $U$ permutes the finitely many $L$-orbits by normality; the kernel of this action is open (fix representatives pointwise) and has finite index. Intersecting these kernels for the finitely many arities gives $L$. Taking $L=U^\circ$ proves (3). $\square$
