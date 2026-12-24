# Cameron and Glynn products: a collision of types gives different algebras

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r508.md). This is not peer review or formal verification.

The negative result concerns age algebras of induced types. The affirmative all-graphs case in §4 is included only as context.

## 1. Which question?

[Sam Tarzi, *Multicoloured Random Graphs: Constructions and Symmetry*, Ch. 5 §2](https://arxiv.org/pdf/1406.7870#page=132), printed p. 103, takes functions on finite subsets constant on **isomorphism classes of induced substructures**, over $\mathbb C$. The two products on the direct sum over subset sizes are
$$
(f\circ g)(Y)=\sum_{U\cup V=Y,\ U\cap V=\varnothing} f(U)g(V),
\qquad
(f*g)(Y)=\sum_{U\cup V=Y} f(U)g(V).
$$
Call the first algebra $C$ (Cameron) and the second $B$ (Glynn). The latter is filtered; we ask about an **abstract algebra isomorphism**, without a filtration or grading condition.

[Conjecture 5.9, printed p. 107](https://arxiv.org/pdf/1406.7870#page=136), states:

> If M is an age-inexhaustible relational structure then the Cameron and Glynn algebras are isomorphic.

The definition on the preceding page asks for disjoint copies of any two finite substructures. We give a negative answer even for a simple graph. This does **not** settle the separate permutation-group question, posed in terms of actual orbits by [Cameron, Oberwolfach Report 37/2007, p. 2232](https://publications.mfo.de/bitstream/handle/mfo/3023/OWR_2007_37.pdf?isAllowed=y&sequence=1#page=60) and distinguished also in Tarzi's “Group Case” on p. 107.

## 2. One infinite clique and isolated points

Fix $r\ge2$. On the disjoint union of two countably infinite sets $D,I$, take as sole relation the $r$-uniform hypergraph consisting of **all** $r$-subsets of $D$. The two parts are not named. For $r=2$ this is the familiar graph in [Pouzet–Thiéry, Examples 2.5](https://arxiv.org/pdf/math/0601256#page=4); neither that graph nor its profile is new. [Pouzet–Thiéry, 2013, Example A.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p1/pdf#page=25) also describe its disjoint-product age algebra as a free module of rank two over a polynomial subalgebra. The comparison with the cover product is the issue here.

Any finite sets can be copied away from one another by preserving both part counts. A finite subset with counts $(i,j)$ from $D,I$ has its isomorphism type determined by those counts. In reverse, for $i\ge r$ the non-isolated vertices are exactly the $i$ points in $D$, so the type recovers both counts. At fixed total size $n$, all pairs with $i<r$ instead represent the same empty hypergraph on $n$ points. This is the only identification.

We claim, writing $R=\mathbb C[T,X]$ and $P_r(X)=\prod_{i=0}^{r-1}(X-i)$, that
$$
C\ \cong\ \mathbb C[T]+X^r R,
\qquad
B\ \cong\ \mathbb C[T]+P_r(X)R.
\tag{1}
$$

**Disjoint multiplication.** First allow arbitrary finitely supported count tables $a_{ij}$. The transform
$$
a\longmapsto \sum_{i,j} a_{ij}\frac{X^i Y^j}{i!j!}
$$
identifies disjoint multiplication with ordinary multiplication, by counting choices in each part. Put $T=X+Y$. In degree $n$ the condition on the terms with $i<r$ is exactly that, modulo $X^r$, the polynomial agrees with $a_{0n}T^n/n!$. This is equivalent to the first formula.

**Cover multiplication.** On the same tables use instead
$$
a\longmapsto F(X,Y)=\sum_{i,j}a_{ij}\binom Xi\binom Yj.
$$
This is a linear bijection onto the polynomial ring by the binomial basis. At nonnegative integer coordinates it sums the input over all subsets of a host with those part sizes. Multiplying two sums and grouping by union gives precisely the cover multiplication. These evaluations determine the polynomial.

Again put $T=X+Y$. The type identification implies $F(i,T-i)=F(0,T)$ for $0\le i<r$: first take all integer $T\ge i$, since these hosts are empty hypergraphs, then use polynomial identity. Conversely these identities force the same type identification for $a$, by ordinary subset Möbius inversion on each empty host: the subset sums depend only on cardinality for every subset of the host. Thus $F(X,T-X)-F(0,T)$ is divisible by all $X-i$ for $0\le i<r$. They are pairwise comaximal, giving exactly the second formula in (1).

## 3. The normalization distinguishes them

For either monic polynomial $P=X^r$ or $P=P_r(X)$ put $S=\mathbb C[T]+PR$. The fraction field of $S$ equals that of $R$ since $X=(XP)/P$. The element $X$ is integral over $S$ by the monic polynomial $P(Z)-P(X)$ in $Z$. Hence $R=S[X]$ is the normalization of $S$, being a polynomial ring and integrally closed.

Its conductor $\{a\in R:aR\subseteq S\}$ equals $PR$. Indeed $PR$ works, while any conductor element lies in $S$, so is congruent modulo $P$ to some $b(T)$. Its product with $X$ must still belong to $S$. Since $1,X$ are linearly independent over $\mathbb C[T]$ modulo $P$ for $r\ge2$, this forces $b=0$.

An isomorphism would induce one of the normalizations carrying conductor to conductor. But $R/(X^r)$ has the nonzero nilpotent class of $X$, whereas $R/(P_r)$ is a product of $r$ polynomial rings and reduced. This disproves the conjecture.

Here even deleting finitely many points leaves an isomorphic structure. But the graph or hypergraph is not homogeneous: the singleton isomorphism between the two parts cannot extend. If actual automorphism orbits are used instead, the count tables have **no** identifications and both transforms give the full polynomial ring. Thus there is no negative implication for the orbit version.

## 4. Prior context: the generic graph case is affirmative

[Tarzi, printed pp. 105–106](https://arxiv.org/pdf/1406.7870#page=134), discusses separately whether the two products give isomorphic algebras on all finite graphs (equivalently the random graph age). The affirmative answer for all finite graphs follows already from known results. [Pouzet–Thiéry, Example A.7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p1/pdf#page=26) give the polynomiality of the disjoint-product algebra on connected generators. For the cover product, send the indicator of each type to its induced-subgraph count on all finite hosts. The map is injective by triangularity in the host size, and its image is the span of pattern functions: multiplying two counts and grouping by the union of the two subsets gives precisely the cover product. [Penaguiao, *Pattern Hopf Algebras*, Theorem 1.3](https://arxiv.org/pdf/2001.09800#page=4) gives this multiplication, while [Example 2.7](https://arxiv.org/pdf/2001.09800#page=9) records polynomiality on connected generators (extend scalars to the complex numbers), with earlier graph work of Whitney noted [after Theorem 1.7](https://arxiv.org/pdf/2001.09800#page=7). We give a direct argument to explain why this positive case does not extend automatically to every age.

In general the filtration of $B$ by maximum set size has associated graded $C$, since terms of top possible size are exactly the disjoint splittings. Whenever $C$ is polynomial on positive-degree homogeneous generators, any lifts of these generators give polynomial generators of $B$. Generation follows by cancelling top terms and descending in degree; a nonzero relation is impossible by taking its top weighted-degree part. This elementary filtered observation does not require finite generation.

For ordinary graphs the polynomiality input is classical. For example, on a host of the prescribed size use the number of spanning subgraphs of each given isomorphism type. These functions form a basis, triangular in edge count with diagonal one. Products for connected types give the corresponding disjoint-union basis vector times the product of component multiplicity factorials. Thus connected types freely generate and the lifted isomorphism follows. The counterexample above concerns a particular hereditary graph age, not the age of all graphs.
