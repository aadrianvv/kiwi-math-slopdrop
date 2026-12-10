# The nominal antepenultimate coefficient in balanced matroids

> **Proposed theorem; full argument not independently cleared.** The balanced local specialization steps remain a priority target for specialist matroid-theory review; finite matroid catalogues test a specified finite domain, not all matroids.

**Proposed theorem.** For every matroid $`M`$ of rank $`r\ge3`$ and corank $`r`$, the coefficient $`[t^{r-2}]g_M(t)`$ is nonnegative.

The complete proof is split below into two branches. The top, linear, and [nominal penultimate](../proofs/penultimate.md) signs are inputs, not assumed for unproved coefficients. In particular neither branch presupposes a sign in degree $`r-2`$.

## Reductions

Use induction on size. Loops and coloops give zero. In a direct sum or proper 2-sum, let the factors have ranks $`r_j`$, coranks $`c_j`$. The rank sum and corank sum equal $`r`$ for a direct sum and $`r+1`$ for a 2-sum. The polynomial is a product in the first case, a product divided by $`t`$ in the second. If all factors are balanced, the target term in the product uses either one antepenultimate factor (subject to induction), or two penultimate factors, and top factors elsewhere. For small ranks the absent or constant terms are zero, as appropriate. If the imbalances are not all zero, then

```math
\sum_j\min(r_j,c_j)
=\sum_j r_j-\tfrac12\sum_j|r_j-c_j|
\le\sum_j r_j-1.
```

Thus only nominal top or penultimate factor coefficients can enter the target term, or the term is zero. This reduces to a 3-connected matroid.

For a 3-connected matroid on $`2r`$ elements, nonnegative deficit $`d(X)=2r(X)-|X|`$ on every subset is equivalent by matroid union to a partition into two bases. If it fails, a proper subset is positively crowded (the whole set has zero deficit). These cases exhaust the remaining matroids.

## Branch A: two disjoint bases

Apply [the exact two-base proof](two-bases.md). The [deficit-two](deficit-two-packets.md) and [deficit-one](deficit-one-packets.md) packet formulas are proved separately. The [full-line slice proof](first-line-slices.md) and [positive-quadrant two-sweep weights](two-sweeps.md) give the geometric multiplicities. The [connected-prefix cell lifts](connected-prefix-lifts.md), using the single-element specialization and Boolean-cell lemmas, pay each surviving debt once. The endpoint proof specifically bypasses all disconnected first prefixes and uses only reserve that survives the other packet's cancellations.

## Branch B: a proper positively crowded subset

Apply [the dense-cut theorem](dense-cuts.md), using [the word counts and comparison lemmas](dense-word-lemmas.md) and [the saturated inner deletion identity](inner-deletion.md). The crowding bound gives zero unless a minimal positive-crowding cyclic cut has excess one. For that cut the exact identities are $`g_i(M)=A(T)K+W_2`$ and $`g_i(M-x)=A(T-x)K+W_{1,x}`$. The inner deletion identity and Boolean groups give

```math
4W_2-\sum_x W_{1,x}=\sum_F P_F\ge0,\qquad W_2\le0 .
```

Thus the smaller penultimate theorems force $`K\ge0`$ whenever the sum of the smaller cut multipliers is positive. The cut multiplier comparison gives $`4A(T)\ge\sum_x A(T-x)`$, with $`A(T)=0`$ in the zero-sum case. Combining them proves

```math
4g_i(M)\ \ge\ \sum_{x\in T}g_i(M-x)\ \ge\ 0 .
```

This covers the other branch and proves the theorem.

The [independent verification map](AUDIT.md) records the source-to-receiver allocation, the noncyclic deletion case, and the fresh exact supporting checks. The result is for balanced matroids, not unrestricted unequal rank and corank. The dense-cut argument separately covers the stated crowded high-rank orientation.
