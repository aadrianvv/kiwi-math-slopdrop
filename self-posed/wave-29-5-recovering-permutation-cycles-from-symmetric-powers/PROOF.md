> **ID:** `Wave 29.5` · **Category:** Self-Posed Follow-Up
> **Field:** Permutations, words and enumeration · **Source Year:** —
> **Target / Source:** [Self-posed](https://arxiv.org/abs/2605.27214)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A fixed symmetric power remembers the underlying permutation's cycle type

**Self-posed exact converse to a published counting problem.** Astaiza et al., Problem 8.1, ask for the forward relationship between permutation cycles and symmetric tensor powers; [Caballero–Villamizar (2026), Theorems 3.3 and 4.1](https://arxiv.org/pdf/2605.27214) give the full fixed-point formula and a formula in the single-nontrivial-cycle case. General forward counts follow by standard fixed-point inversion. The contribution here is exact reconstruction in the reverse direction, even for an arbitrary subgroup of coordinate symmetries, and a counterexample to reconstructing the whole finite group action instead of each element's cycle type.

**Theorem.** Fix k≥1 and a subgroup $`K\le S_k`$. For any finite nonempty set X and permutation σ of X, the cycle type of the induced permutation on $`X^k/K`$ determines the cycle type of σ. In particular any one fixed, known positive symmetric tensor power in the multiset model is injective on permutation cycle types. More generally, if two finite $`G`$-sets have equivalent induced permutation characters after this construction, their original permutation characters coincide. One cannot replace character equality by $`G`$-set isomorphism: for every even k, the symmetric k-multiset construction takes two different six-point $`C_2\times C_2`$-sets to isomorphic sets.

## Recovery of cycle types

Let $`a_d=|\mathrm{Fix}(\sigma^d)|`$ and $`b_d=|\mathrm{Fix}(\overline{\sigma}^d)|`$, where the bar is the action on the coordinate-orbit set $`X^k/K`$. The joint fixed-point formula is

```math
b_d=\frac{1}{|K|}\sum_{\pi\in K}\prod_{C\in\mathrm{Cycles}(\pi)} a_{d|C|}. \qquad (1)
```

Indeed count tuples x and coordinate permutations π with $`\sigma^d x=\pi x`$. A coordinate orbit either is not fixed, contributing zero, or contributes $`|K|`$ pairs (its size times the stabilizer size of any of its tuples). For prescribed π, on one of its cycles of length r the value of one coordinate fixes the rest and needs exactly the closure condition $`\sigma^{dr}x_i=x_i`$. Cycles of π contribute independently. This gives (1). When K is the full symmetric group it is the standard generating-coefficient identity for symmetric powers; equivalently the forward fixed-point formula counts multiplicities constant on each cycle of σ^d.

The order L of $`\overline\sigma`$ equals that of σ because the constant tuples form an invariant copy of X on the orbit set and the bar construction cannot increase order. The data therefore determine L and every b_d for divisors d of L. For any j≥1,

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

**Prior-art boundary.** Equation (1) is ordinary commuting-action cycle-index enumeration; Caballero–Villamizar's direct forward formulas and the standard Möbius relation are prior. The new candidates are the monotone inverse for any fixed coordinate subgroup and the character-versus-G-set reconstruction distinction with the explicit equal even-power example. Exact-term searches including the cited source and public GitHub/Lean did not locate these inverse statements; no priority certification is implied.
