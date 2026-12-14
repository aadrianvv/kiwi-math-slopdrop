# Finite-dimensional FAC weakenings on countably many pieces

Research draft. Proposed proof, pending independent review. This is a consequence of the ordinal-coordinate decomposition for well-quasi-orders and the structure theory of FAC posets. We include the arguments so the result can be read independently.

## 1. Statement

A poset has **FAC** if it has no infinite antichain. A weakening on the same set retains only comparisons of the original order; equivalently the original order is an augmentation of the weakening. Finite dimension means that the order is the intersection of a positive finite number of linear orders on the same set.

**Theorem.** Every FAC poset can be partitioned into countably many sets, on each of which its order admits a **finite-dimensional weakening which itself has FAC**.

This addresses the strengthening question of Pouzet [P, slides 21–22]. Requiring FAC also for the weakening is significant: without it one could simply use an antichain, the intersection of two opposite linear orders. We do not claim that the inherited orders themselves have finite dimension.

For well-quasi-orders (wqo) the weakenings will be intersections of finitely many **well-orders**. This is the ordinal-coordinate statement from the proof of the Abraham–Bonnet–Kubiś conjecture, reproduced in Section 2. The passage to arbitrary FAC uses lexicographic sums, not a claim that arbitrary products of FAC orders have FAC. The latter is false even for the product of $\omega$ with its reverse.

## 2. Well-founded FAC orders

A well-founded FAC order is a wqo: every infinite sequence admits a forward comparable pair. We prove that every wqo poset is a countable union of pieces $C$ admitting maps $h:C\to\prod_{j=1}^d\theta_j$, where $1\le d<\omega$ and the $\theta_j$ are ordinals, such that
$$
 h(x)\le h(y)\ \text{coordinatewise}\quad\Longrightarrow\quad x\le y. \tag{1}
$$
This suffices: $h$ is injective by antisymmetry, a finite product of ordinals is wqo (successively thin to an infinite nondecreasing subsequence in each coordinate), and the coordinate order is the intersection of the lexicographic well-orders with each coordinate in turn given first priority.

Induct on the cardinality $\kappa$ of the wqo $P=P_0$, the at most countable case using singletons. Assume $\kappa$ uncountable. For $n<\omega$ let $P_{n+1}$ consist of the nonempty lower sets of $P_n$ in which every countable subset has an upper bound in the set. Order them by inclusion. All levels are wqo: from a bad sequence $I_i$ in the next level choose in each $I_i$ one common upper bound of a family of witnesses from $I_i\setminus I_j$, one for each $j>i$. These upper bounds would be a bad sequence in the previous level. All levels have size at most $\kappa$ since complements of lower sets in wqos have finite upward bases.

In the disjoint union of the levels call a set $S$, with parts $S^n\subseteq P_n$, closed for the following rules. For every finite $F\subseteq S^n$, including the empty set, form $D=P_n\setminus\uparrow F$, with upward closure taken in $P_n$.

* If $D\in P_{n+1}$ require $D\in S^{n+1}$.
* If $D$ is nonempty but not countably directed, require that a prechosen countable subset of $D$ without an upper bound there be included in $S^n$.

The witnesses are chosen once for all applicable pairs $n,F$. Closing any set of size at most an infinite $\nu$ costs at most $\nu$ objects by iterating the rules $\omega$ times. Increasing unions of nonempty chains of closed sets are closed because premises are finite.

For closed $S$ and $x\in P_n$ there is $D\in S^{n+1}$ with
$$
 x\in D,\qquad D\cap S^n=(\downarrow x)\cap S^n. \tag{2}
$$
Indeed, the elements of $S^n$ not below $x$ have a finite upward basis $F$ relative to $S^n$, a wqo. The ambient complement $P_n\setminus\uparrow F$ satisfies (2). Were it not countably directed, its prechosen witness would lie in its trace on $S^n$ and thus be bounded by $x$ in the complement. This proves the claim.

Enumerate the disjoint union in $\kappa$ steps. Starting with a countable closed set, form an increasing continuous family $(S_\alpha)_{\alpha\le\kappa}$ by adding the next object and closing at successors, and taking unions at nonzero limits. The size of $S_\alpha$ for $\alpha<\kappa$ is at most $\max(\aleph_0,|\alpha|)<\kappa$ by the closure estimate and the same bound on the union of at most $|\alpha|$ earlier stages. This includes singular $\kappa$.

Every object has a first stage, its birth, zero or a successor. For an $x\in P_n$ of birth $\alpha+1$, choose $D_x$ by (2) at $S_\alpha$. It has strictly earlier birth at the next level. For $x,y$ on the same level with births $\alpha+1<\beta+1$,
$$
 D_x\subseteq D_y\quad\Longrightarrow\quad x\le y,
$$
because $x\in D_y\cap S_\beta^n$ and (2) applies to $y$.

On each birth layer at each level use cardinal induction to choose local colors in $\mathbb N$ with coordinates as in (1). Give birth-zero elements distinct terminal colors within their level. Recursively give every later element $x$ the color consisting of its local color and positive local dimension followed by the color of $D_x$. These strings are finite, as birth strictly decreases. Hence only countably many colors occur.

Verify (1) on fixed colors by induction on string length simultaneously at all levels. Terminal colors give singletons. For a longer fixed color use first the coordinates for $D_x$ in its fixed shorter color. Adjoin, for each local coordinate $g_j$, the pair $(\alpha,g_j(x))$ in lexicographic order, where the birth is $\alpha+1$. The order of possible pairs is a well-order and can be replaced by its ordinal type. Coordinatewise comparison now forces nondecreasing birth, as there is at least one local coordinate. For equal births the local coordinates give the result. For increasing births inclusion of the projections gives it by the preceding implication. This proves (1).

## 3. Sums and augmentations

Say that an order has property $\mathcal F$ if its domain has a countable partition as in the theorem. This property passes to restrictions, reversals and augmentations. It also passes from restrictions covering the domain in countably many sets to the whole order, by using their partitions and removing repetitions. All linear orders have $\mathcal F$, and so do wqos and reverse wqos by Section 2.

**Sum lemma.** Let $I$ have $\mathcal F$, and for each $i\in I$ let $Q_i$ have $\mathcal F$. Then their lexicographic sum has $\mathcal F$. In this sum two different blocks are compared in their entirety just when their indices compare in $I$.

Choose partitions of $I$ and each $Q_i$ with witnessing weakenings, numbering the pieces locally by natural numbers. Partition the sum by the triple consisting of the index-piece number, block-piece number and dimension of the chosen block-piece weakening. For one triple use as weakening the lexicographic sum of the block-piece weakenings over the index-piece weakening, omitting unused indices. It is a weakening both inside each block and across blocks.

It has FAC: an antichain projects to an antichain of distinct used indices and has only finitely many elements at each. For finite dimension, let $d,e$ be the numbers of realizing linear orders in the index piece and in each used block piece respectively. Pad the shorter lists with repetitions to length $\max(d,e)$. For each position in these lists form the linear sum of the corresponding block orders in the corresponding index order. Within a block their intersection is the chosen block weakening, and between distinct blocks it is determined by the intersection of the index orders. Thus these finitely many linear orders realize the required weakening. $\square$

## 4. General FAC orders

At this point one can apply [ABCDT, Definitions 6.1–6.2 and Theorem 6.4] directly, taking $\mathcal G_0$ to be **all** linear orders. It contains a nonempty order and is closed under restrictions and reversals. The theorem includes every FAC poset all of whose chains belong to $\mathcal G_0$, hence every FAC poset here, in the closure of $\mathcal G_0$ under augmentations and lexicographic sums indexed by wqos, reverse wqos or members of $\mathcal G_0$. Section 3 gives precisely these closure properties. No scatteredness assumption is used.

For clarity, here are the structural steps of that application, following [ABCDT, Lemma 2.13 and Theorem 6.4].

First, any FAC order $Y$ is an augmentation of a lexicographic sum of blocks having maxima, indexed by a wqo of those maxima. At each stage choose a point $p$ not below any previously chosen maximum and take as its block all still uncovered points below or equal to $p$. Among eligible $p$ choose one minimizing by inclusion the set of preceding maxima below $p$. The preceding maxima form a wqo: no later one is below an earlier one, so they are well-founded, and FAC holds by restriction. Their lower sets are well-founded under inclusion (a strictly decreasing sequence would give a bad sequence by choosing points lost at successive steps), so this minimizing choice is possible. Each point in the new block was itself eligible and must have the same set of earlier maxima below it by minimality. Thus when one maximum is below another, its entire block lies below the entire other block. The recursion ends since each step covers a new point. This proves the assertion.

Induct now on the rank of the tree of finite sequences of pairwise incomparable elements of an FAC poset $P$, ordered by extension. The tree is well-founded. The subposet of elements incomparable with any fixed $p$ has smaller rank, by prepending $p$, and has $\mathcal F$ by induction.

Relate $x,y\in P$ when they are incomparable, equal, or the closed interval between them has $\mathcal F$. This is an equivalence relation. To check transitivity for $x$ related to $y$ and $y$ related to $z$, it suffices by symmetry to consider $x<z$. Points of $[x,z]$ below or equal to $y$ lie in $[x,y]$ when this interval exists. Those above or equal to $y$ lie in $[y,z]$ when it exists. The rest are incomparable with $y$. Each of these three parts has $\mathcal F$ by restriction, so the interval has it. The classes are convex, again by restriction. Distinct classes are linearly ordered with uniform cross comparisons, since incomparable points are equivalent and convexity forbids a point of one class between two of another.

In one class fix $c$. Its incomparable part has $\mathcal F$. For the part strictly above $c$ use the decomposition into blocks with maxima just proved. A block with maximum $p$ lies in $[c,p]$, which has $\mathcal F$ by the definition of the class. By the sum lemma and augmentation the entire upper part has $\mathcal F$. Use the reverse argument for the lower part. Adding the singleton $c$ proves the property of the class. Finally the linear sum of the classes has $\mathcal F$ by Section 3. This proves the theorem. $\square$

## References

* [P] M. Pouzet, [Hereditary classes and better quasi-ordering](https://algos2020.loria.fr/wp-content/uploads/2020/08/openprob-27-18h-maurice-pouzet.pdf#page=21), ALGOS 2020, slides 21–22.
* [ABCDT] U. Abraham, R. Bonnet, J. Cummings, M. Džamonja and K. Thompson, [A scattering of orders](https://www.math.cmu.edu/users/jcumming/papers/final_sep_2010.pdf#page=14), Lemma 2.13, Definitions 6.1–6.2 and Theorem 6.4 in the linked version. The FAC structure argument in Section 4 is theirs; the use here is the closure of the finite-dimensional weakening property following the wqo case.
* For the well-quasi-order decomposition problem see [On the ABK Conjecture, alpha-well Quasi Orders and Dress-Schiffels product](https://arxiv.org/abs/2303.11451), Conjecture 1.4.
