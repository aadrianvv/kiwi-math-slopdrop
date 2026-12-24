# The nominal antepenultimate coefficient in balanced matroids

> **Proposed theorem; full argument not independently cleared.** The balanced local specialization steps remain a priority target for specialist matroid-theory review; finite matroid catalogues test a specified finite domain, not all matroids.

> **Verification campaign (2026-12):** GAP-OPEN — [report](../../../review/reports/p2h.md). The files below present a complete proof of the proposed theorem, but no one has independently checked its local steps. Those steps are listed under "Status of each part" at the end. Until they are checked, "proves the theorem" in this file and "found no invalid step" in [AUDIT.md](AUDIT.md) are the drafts' own claims, not a cleared result.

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

## Status of each part (verification campaign, 2026-12)

**Inputs, all reviewed and VERIFIED elsewhere in the campaign:**
* top coefficients (Berget–Fink, Thm E);
* the nominal penultimate theorem and the `inputs/` files it uses (P2b);
* the crowding bound at $`i=c-2`$ (P2k).

**Checked in this review:**
* The connectivity reduction (§ Reductions). Specifically: the rank and corank sums, the imbalance inequality, and the claim that only top or penultimate factor coefficients enter when an imbalance is nonzero. I also checked numerically that $`g`$ of a 2-sum is the product of the factors' polynomials divided by $`t`$.
* The dichotomy between two disjoint bases and a positively crowded proper subset.
* The structural claims for a minimal dense set $`T`$: rank $`q`$, size $`2q+1`$, and $`T`$ a cyclic flat.
* Branch B cannot occur for $`n\le9`$. A 3-connected matroid needs $`\lambda(T)\ge2`$, which forces $`r-q\ge3`$ and $`q\ge2`$, so $`r\ge5`$. An exhaustive check of all balanced 3-connected matroids on at most 8 elements confirms that each has two disjoint bases.
* Numerical tests of the final inequality $`4g_{r-2}(M)\ge\sum_{x\in T}g_{r-2}(M-x)`$, the local comparison $`4A(T)\ge\sum_xA(T-x)`$, and the structure of $`T`$:
  * 121 random 3-connected GF($`p`$)-represented balanced matroids with $`r=5`$ (Branch B);
  * 7 with $`r=6`$, $`q=3`$;
  * 8 unbalanced cases with $`(r,c)=(6,5)`$ (the dense-cut theorem).

  There were no failures.

These numerical checks are evidence, not proof. Details are in the report.

**Proposed, not independently checked.** These are the "local specialization steps" of the header.
1. *Branch A geometry.* The two-ray multiplicity formulas in [two-sweeps.md](two-sweeps.md) and [first-line-slices.md](first-line-slices.md).
2. *Branch A cancellations.* The exact packet formulas in [deficit-two-packets.md](deficit-two-packets.md) and [deficit-one-packets.md](deficit-one-packets.md). The latter takes its ordinary-factor formula from [AUDIT.md](AUDIT.md) §A.2.
3. *Branch A debt assignment.* The assignment and receiver lifting in [two-bases.md](two-bases.md) §§1–2 and [connected-prefix-lifts.md](connected-prefix-lifts.md).
4. *Branch B identities.* The word-count identities: the proper-join factorization and the spanning-join counts in [dense-word-lemmas.md](dense-word-lemmas.md), identities (I) and (II) in [inner-deletion.md](inner-deletion.md), and the bound $`W_2\le0`$ in [dense-cuts.md](dense-cuts.md) §§2–3.

**Scope.** Two points about scope:
* [dense-cuts.md](dense-cuts.md) states a further proposed theorem beyond the balanced case: $`g_{c-2}(M)\ge0`$ for every 3-connected $`M`$ with corank $`3\le c\le r`$ that has a positively crowded proper subset.
* The scripts cited in [AUDIT.md](AUDIT.md) ("Exact support and limitations") are not bundled. These are the four dense-cut fixtures, the 7,658-configuration dense-core multiplier script and the two-bases replay. The only bundled check is `../checks/verify-balanced-novelty-witness.py`, which tests the witness's baseline exclusions.

## Prior work and what is new (verification campaign, 2026-12)

The following are the closest results found. None of them covers the antepenultimate coefficient of all balanced matroids.
* Fink–Shaw–Speyer, arXiv:2411.19521, §12. It treats the top coefficient of balanced matroids. Its Thm 1.5 gives all coefficients only when every proper-flat contraction is connected.
* Gao–Xie, arXiv:2609.35550 (28 Sep 2026): split matroids.
* Wang, arXiv:2609.30597 (24 Sep 2026): paving matroids.
* Speyer (2009): matroids representable in characteristic zero.

Searches of arXiv, the web and Zenodo, through 12 Dec 2026, found no record of the balanced antepenultimate statement.
