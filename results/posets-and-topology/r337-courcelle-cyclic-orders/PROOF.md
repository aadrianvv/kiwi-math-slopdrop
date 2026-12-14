# Two circular orders suffice for nondefinability

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Bruno Courcelle's Question 1 at Luminy 2000 [1] asks whether a ternary relation's consistency with a circular order is expressible in monadic second-order logic. Its parenthetical note asserts a positive result when the constraints contain two circular orders whose domains cover the ground set. The construction below gives a negative answer even with that promise, for the literal language specified in the question. It also treats the second cyclic-order question in the Courcelle–Engelfriet manuscript [2, §9.1.2, p. 628], which asks about recognition of intersections of circular orders.

Throughout, quantification is over elements of the domain and subsets of that same domain. In particular there are **no** variables ranging over sets of tuples. The positive incidence-logic result of [2, Proposition 9.9] permits just such variables and is not contradicted here.

## Theorem

For a ternary relation $X$ on a finite set $D$, call it consistent if some oriented circular order $R$ on $D$ includes $X$. For consistent $X$, write $\widehat X$ for the intersection of all such orders. None of the following properties is MSO-definable in the one-relation vocabulary, even when $X$ contains two complete circular orders on disjoint subsets partitioning $D$:

1. $X$ is consistent.
2. $X$ is consistent and $X=\widehat X$.
3. $X$ has exactly one extending circular order.

For 2 and 3, nondefinability holds even on the promise of consistency. For 1 and 2, the inputs may moreover satisfy cyclic symmetry, asymmetry and the usual four-point transitivity axiom. We use “intersection” in 2 in the precise sense of [2], not as a synonym for those local axioms.

## Alternating gaps

Let $n,m\ge2$ and let $A,B$ be disjoint sets with their oriented circular orders given by
$$
 A=(a_1^-,a_1^+,\ldots,a_n^-,a_n^+),\qquad
 B=(b_1^-,b_1^+,\ldots,b_m^-,b_m^+).
$$
Include in $X_{n,m}$ all triples true in each of the two circular orders separately. In addition, for every $i,j$ include the two triples
$$
 (b_j^+,b_{j+1}^-,a_i^-),\qquad (b_j^-,b_j^+,a_i^+)
 \tag{1}
$$
and their cyclic rotations, taking subscripts on $B$ modulo $m$. No other triples are included. Call the open gap after $b_j^-$ in the restricted $B$-order a minus gap and the open gap after $b_j^+$ a plus gap.

In any extending order, $(u,v,x)$ with $u,v$ consecutive in the restricted $B$-order excludes $x$ from the open forward gap $u\to v$. Thus (1) is precisely the condition that each $a_i^-$ lies in a minus gap, and each $a_i^+$ lies in a plus gap. A gap can contain at most one $A$-point: all $A$-points in it would have the same sign, but successive ones in that interval have opposite signs in the restricted $A$-order. So $n\le m$ is necessary. It is sufficient by using the first $n$ pairs of gaps, inserting $a_i^-$ just after $b_i^-$ and $a_i^+$ just after $b_i^+$.

More precisely, fix the gap of $a_1^-$. As one visits the $A$-points cyclically, the successive advances in the indices of the $2m$ gaps are positive odd integers $1+2h_1,\ldots,1+2h_{2n}$. The sum is $2m$ and the $h_i$ are nonnegative. Conversely every such list determines a unique placement; all proper partial sums are positive and less than $2m$, so there are no repeated gaps. Consequently for $n\le m$ the number of extensions is
$$
 m\binom{m+n-1}{2n-1}.
$$
If we add the triple $(b_1^-,a_1^-,b_1^+)$ and its rotations, the initial gap is fixed and the factor $m$ disappears. This anchored relation has exactly one extension if $n=m$ and more than one if $n<m$.

## Which relations are intersections?

For $n\le m$ we claim
$$
 X_{n,m}=\widehat X_{n,m}\quad\Longleftrightarrow\quad n<m.
$$
For $n=m$, all advances equal one. Every forward arc $a_i^-\to a_i^+$ therefore contains exactly one $B$-point, of plus sign. For example $(a_1^-,a_1^+,b_1^-)$ holds in every extension but is not in $X_{n,m}$.

Suppose $n<m$. We check all mixed triples.

* A specified $A$-point may occupy any gap of its sign, by rotations of the $B$ labels by whole pairs in any valid placement. Hence for distinct $u,v\in B$, the orientation $(u,v,a)$ is forced exactly when the forward arc $u\to v$ has no gap of the permitted sign for $a$. Gaps alternate in sign. Such an arc must be a single forbidden gap, which is exactly (1).
* Fix any directed gap between successive $A$-points in their restricted order. Assign at least one unit of the slack $\sum h_i=m-n$ to its advance. The corresponding arc then contains at least three consecutive $B$-points, in particular both signs. Rotating the $B$ labels by whole pairs puts any prescribed $B$-point into this arc. Given any two distinct $A$-points, apply this construction to a gap on each of their two intervening arcs separately. Neither orientation with a specified $B$-point is forced.

Pure triples are already fixed, proving the claim.

The local axioms hold even when $n>m$. On any at most four points the induced relation agrees with a restriction of some $X_{n,m'}$ with $m'>n$: if any $B$-point is missing from the selected points, insert sufficiently many new pairs into a gap with a missing endpoint, retaining alternation. Only the old adjacency at that gap changes, and no selected mixed triple uses both endpoints. If all $B$-points were selected there is no $A$-point among the selected points, and the same extension is harmless. Since $X_{n,m'}$ is an intersection of circular orders, all universal local axioms on at most four variables hold on the original relation as well.

## The logical obstruction

Consider finite words with linear order and four letter predicates of the regular form
$$
 (A^- A^+)^n(B^- B^+)^m,\qquad n,m\ge2.
$$
On exactly the word positions, without introducing any tuple elements, the relation $X_{n,m}$ is first-order definable. For pure triples take the cyclic orientation of the linear order restricted to the given letter family. For (1) use the signs and the cyclic consecutive-position relation within the $B$-family, first-order definable by absence of an intervening $B$-position, with wrap from last to first. The anchor uses the first occurrence of three specified letters and is first-order definable too.

Substituting these definitions for every atomic occurrence of $X$ in a proposed MSO test gives a word MSO sentence. The resulting language intersected with the displayed regular input form would be regular. For completeness, this fact follows by tracking free set variables as extra letter bits and free element variables as singleton bits. Atomic tests are regular; Boolean operations and projection of tracks implement connectives and quantifiers.

For consistency such a finite automaton would recognize $n\le m$. Two different prefixes of $n$ and $n'>n$ pairs of $A$-letters must reach the same state in a deterministic automaton, but appending $n$ pairs of $B$-letters distinguishes them. For the other two tests, append instead $n'$ pairs. Both resulting inputs are consistent. The unanchored relation is an intersection for the shorter prefix only, and the anchored relation has a unique extension for the longer prefix only. This proves even the promised versions. $\square$

The word argument works unchanged with fixed modular counting predicates, since these remain regular on word tracks. The same proof also excludes an MSO definition of the individual forced triples $\widehat X(x,y,z)$ on consistent inputs: comparing it with $X$ on every triple would decide property 2. Property 3 rules out an MSO characterization of unique extension, not arbitrary combinatorial characterizations.

## Sources

1. B. Courcelle, “Circular order”, Luminy 2000, §2.3 in Berwanger and Grädel (maintainers), [*Problems in Finite Model Theory*](https://logic.rwth-aachen.de/Research/AlMoTh/problems.pdf#page=18), printed p. 12.
2. B. Courcelle and J. Engelfriet, [*Graph Structure and Monadic Second-Order Logic: A Language-Theoretic Approach*](https://www.labri.fr/perso/courcell/Book/TheBook.pdf#page=638), author's manuscript, §9.1.2, printed p. 628, immediately before Proposition 9.9, referring to Questions 9.2 on p. 624. This proof treats the **cyclic-order** questions there, not the distinct linear betweenness questions.
