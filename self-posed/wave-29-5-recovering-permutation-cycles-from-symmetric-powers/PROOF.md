> **ID:** `Wave 29.5` · **Category:** Self-Posed Follow-Up
> **Field:** Permutations, words and enumeration · **Source Year:** —
> **Target / Source:** [Self-posed](https://arxiv.org/abs/2605.27214)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Self-posed converse to the forward question of Astaiza et al. (Problem 8.1 of the published version, 8.4 of arXiv:2309.13741v1). Forward fixed-point formula and order preservation for K = S_k: Caballero–Villamizar, arXiv:2605.27214, Theorems 3.3 and 2.1; formula (1) is the standard Burnside/cycle-index count. Retained: the monotone triangular inverse for every coordinate subgroup K, and an explicit C2×C2 pair of non-isomorphic G-sets whose even symmetric powers are isomorphic.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-29-5.md)

---

# A fixed symmetric power remembers the underlying permutation's cycle type

**Self-posed exact converse to a published counting problem.** Astaiza et al. (*Symmetric tensor powers of graphs*, arXiv:2309.13741; published in Series A: Mathematical Sciences 36(3) (2026) 13–35), Problem 8.1 of the published version as cited by Caballero–Villamizar (Problem 8.4 in arXiv v1: "How are the cycle decompositions of a permutation and its symmetric tensor powers related?"), ask for the forward relationship between permutation cycles and symmetric tensor powers; [Caballero–Villamizar (2026), Theorems 3.3 and 4.1](https://arxiv.org/pdf/2605.27214) give the full fixed-point formula and a formula in the single-nontrivial-cycle case. General forward counts follow by standard fixed-point inversion. The contribution here is exact reconstruction in the reverse direction, even for an arbitrary subgroup of coordinate symmetries, and a counterexample to reconstructing the whole finite group action instead of each element's cycle type.

*Conventions.* $`K\le S_k`$ acts on $`X^k`$ by permuting coordinates, σ acts diagonally, and $`\overline\sigma`$ is the induced permutation of the set $`X^k/K`$ of K-orbits. For $`K=S_k`$, $`X^k/S_k`$ is the set of k-multisets on X and $`\overline\sigma`$ is the symmetric tensor power $`\sigma^{\odot k}`$ of Astaiza et al. and Caballero–Villamizar.

**Theorem.** Fix k≥1 and a subgroup $`K\le S_k`$. For any finite nonempty set X and permutation σ of X, the cycle type of the induced permutation on $`X^k/K`$ determines the cycle type of σ. In particular any one fixed, known positive symmetric tensor power in the multiset model is injective on permutation cycle types. More generally, if two finite $`G`$-sets have equivalent induced permutation characters after this construction, their original permutation characters coincide. One cannot replace character equality by $`G`$-set isomorphism: for every even k, the symmetric k-multiset construction takes two different six-point $`C_2\times C_2`$-sets to isomorphic sets.

## Recovery of cycle types

Let $`a_d=|\mathrm{Fix}(\sigma^d)|`$ and $`b_d=|\mathrm{Fix}(\overline{\sigma}^d)|`$, where the bar is the action on the coordinate-orbit set $`X^k/K`$. The joint fixed-point formula is

```math
b_d=\frac{1}{|K|}\sum_{\pi\in K}\prod_{C\in\mathrm{Cycles}(\pi)} a_{d|C|}. \qquad (1)
```

Indeed count tuples x and coordinate permutations π with $`\sigma^d x=\pi x`$. A coordinate orbit either is not fixed, contributing zero, or contributes $`|K|`$ pairs (its size times the stabilizer size of any of its tuples). For prescribed π, on one of its cycles of length r the value of one coordinate fixes the rest and needs exactly the closure condition $`\sigma^{dr}x_i=x_i`$. Cycles of π contribute independently. This gives (1). When K is the full symmetric group it is the standard generating-coefficient identity for symmetric powers; equivalently the forward fixed-point formula counts multiplicities constant on each cycle of σ^d.

The order L of $`\overline\sigma`$ equals that of σ (for $`K=S_k`$ this is Caballero–Villamizar, Theorem 2.1, with the same proof) because the constant tuples form an invariant copy of X on the orbit set and the bar construction cannot increase order. The data therefore determine L and every b_d for divisors d of L. For any j≥1,

```math
a_{jd}=a_{\gcd(jd,L)}.
```

Process the divisors d of L in decreasing order. For each j of a cycle length appearing in (1), the right-hand index $`\gcd(jd,L)`$ is either d or a strict multiple of d, and values of the latter type are already recovered. Equation (1) is consequently an equation $`P_d(a_d)=b_d`$. The polynomial $`P_d`$ has nonnegative coefficients (the already recovered values are nonnegative), and contains the term $`a_d^k/|K|`$ from the identity coordinate permutation. Hence it is strictly increasing on nonnegative integers. There is exactly one possible value of $`a_d`$ for any valid input, and it can be found by integer binary search, bounded by $`a_L=|X|`$ obtained at d=L from the action's cardinality. Möbius inversion

```math
c_d=\frac1d\sum_{e\mid d}\mu(d/e)a_e
```

gives the number of cycles of length d. This proves injectivity and gives an explicit inverse. The argument works elementwise for any $`G`$-set and determines its permutation character. No polynomial bit-complexity claim about finding all divisors of L or enumerating an unspecified K is needed.

## Why entire group actions need not be recovered

Take $`G=C_2\times C_2`$, with its three subgroups $`J_1,J_2,J_3`$ of order 2, and use

```math
X=G/\{1\}\ \sqcup\ 2(G/G),\qquad
Y=\bigsqcup_{i=1}^3 G/J_i.
```

They are not isomorphic: X has two globally fixed points and Y has none. Their restrictions to any proper subgroup are isomorphic. For the trivial subgroup both have six points. For $`J_i`$, X has two fixed points and two 2-orbits, as does Y because exactly the coset pair of $`J_i`$ is fixed. It follows that all proper-subgroup fixed-point marks still agree after taking any symmetric k-multiset action. For the full group, the generating functions in k for the marks are respectively

```math
\frac{1}{(1-z)^2(1-z^4)}
\quad\text{and}\quad
\frac{1}{(1-z^2)^3}.
```

Their ratio is $`1+2z/(1+z^2)`$: the second series is even, so the two series have identical even coefficients. Thus for every even k the marks at all subgroups coincide. These marks determine a finite G-set up to isomorphism: write a G-set as a disjoint union of transitive G-sets, and recover counts of $`G/J`$ over conjugacy classes of J by descending size, using that $`(G/J)^H`$ is nonempty only if H is conjugate to a subgroup of J and $`|(G/H)^H|>0`$. This finishes the counterexample.

## Prior work and what is new

- **Forward direction.** For $`K=S_k`$, Caballero and Villamizar, *On the cycle structure of the symmetric tensor power of permutations*, arXiv:2605.27214 (May 2026), prove that $`\sigma^{\odot k}`$ has the same order as σ (Theorem 2.1), give the number of fixed points of $`\sigma^{\odot k}`$ from the cycle type of σ (Theorem 3.3; equivalent to (1) at d = 1 for $`K=S_k`$), and count s-cycles when σ has a single nontrivial cycle (Theorem 4.1). Formula (1) for general K is the standard count of fixed points of commuting actions (Burnside's lemma / Pólya's cycle index), and the passage between fixed-point counts and cycle counts is Möbius inversion.
- **G-sets.** Non-isomorphic G-sets with the same permutation character ("linearly equivalent" G-sets) exist exactly for non-cyclic G (B. Webster, *Small linearly equivalent G-sets and a construction of Beaulieu*, arXiv:math/0610205, Corollary 2.4, with references to the classical literature); the pair X, Y above is an instance for the smallest non-cyclic group. That a finite G-set is determined by its marks is Burnside's theorem on the table of marks.
- **What is new here.** The reverse direction: a fixed, known coordinate-quotient power determines the cycle type of σ, through the monotone triangular recovery over divisors of the order, for every subgroup K; and the observation, with the explicit pair, that for every even k the symmetric k-multiset construction identifies two non-isomorphic $`C_2\times C_2`$-sets, so only the permutation character, not the G-set, can be recovered. Searches (see the review report) found no earlier statement of either; this is a negative search result, not a priority certificate.

## Reproducibility

Pure proof; no computation is used or bundled (computation role: NONE).
