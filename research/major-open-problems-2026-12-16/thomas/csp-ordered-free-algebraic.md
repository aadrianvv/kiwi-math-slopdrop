# Algebraic formulation of the ordered hypergraph dichotomy

For each finite-signature template $A$ in the [ordered free-amalgamation hypergraph theorem](csp-ordered-free-hypergraphs.md), including the [ordered Henson case](csp-ordered-henson-all.md), precisely one of the following holds:

* $\operatorname{Pol}(A)$ has a uniformly continuous minion homomorphism to the projection clone, and $\operatorname{CSP}(A)$ is NP-complete;
* it has no such map, and $\operatorname{CSP}(A)$ is in P.

This is the formulation of [Mottet–Pinsker, Conjecture 1](https://arxiv.org/pdf/2011.03978#page=2) restricted to the indicated templates. It is not a classification of all their polymorphism clones.

**Proof.** By [Barto–Opršal–Pinsker, Theorem 1.8](https://arxiv.org/pdf/1510.04521#page=4), a pp-construction of $K_3$ is equivalent to a uniformly continuous minion homomorphism from $\operatorname{Pol}(A)$ to $\operatorname{Pol}(K_3)$: $A$ is countable and $\omega$-categorical and the target finite. A minion homomorphism is arity-preserving and commutes with substitution of variables, equivalently it preserves height-one identities. The projection clone maps to $\operatorname{Pol}(K_3)$ by using the corresponding projections. There is also a uniformly continuous minion map in the reverse direction, by sending each polymorphism to its unique essential coordinate.

For clarity, the last classical fact follows from the following short argument. A polymorphism of arity $n$ is a 3-coloring of the graph with adjacency matrix $(J_3-I_3)^{\otimes n}$. Its degree is $2^n$, minimum eigenvalue $-2^{n-1}$, and the minimum eigenspace consists of sums of mean-zero one-coordinate functions, by tensor decomposition. For a color class with indicator $f$ and density $p$, the normalized inner product with the adjacency operator $M$ gives
\[
  0=\langle f,Mf\rangle\ge 2^np^2-2^{n-1}(p-p^2).
\]
Thus all three classes have density exactly $1/3$, and each indicator minus its mean lies in the minimum eigenspace. At most one summand can be nonconstant, since two independently varying real summands give at least three values. Disjoint classes cannot depend on different coordinates, so the coloring is a projection followed by a permutation. Taking its coordinate commutes with minors and is uniformly continuous, the domain of each arity being finite.

Consequently existence of the stated map is equivalent to pp-construction of $K_3$, giving NP-hardness; membership in NP is in the main theorem. Suppose the map does not exist. In the directed case the proof of the theorem gives the polynomial algorithm under exactly the hypothesis that $K_3$ is not pp-constructed. In the remaining alternatives of the unnamed transfer:

* For a temporal template or a homomorphically equivalent temporal template use [Bodirsky–Bonnet–Semanišinová, Theorem 45](https://arxiv.org/pdf/2409.07285#page=26): absent a pp-construction of $K_3$ the CSP is in P. For the betweenness, cyclic order and separation orbit cases, their Proposition 46 gives a pp-construction of $K_3$ on the corresponding one-relation temporal template, excluding each case. Here pp-constructions transfer through homomorphic equivalence (apply both maps coordinatewise to the same pp formulas) and through taking pp-defined predicates (substitution).
* The one-element case is immediate. The unordered homogeneous cases already satisfy the stated algebraic alternative, by [Mottet–Pinsker, Theorem 2](https://arxiv.org/pdf/2011.03978#page=4) for $k=2$ and [Mottet–Nagy–Pinsker, Theorem 22](https://arxiv.org/pdf/2301.12977#page=23) for $k\ge3$, with hypotheses checked in the main theorem.

This proves the claim without any separation assumption on P and NP.
