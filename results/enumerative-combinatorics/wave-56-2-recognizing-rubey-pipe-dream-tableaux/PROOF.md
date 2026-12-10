> **ID:** `Wave 56.2` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [arXiv:2507.18852](https://arxiv.org/abs/2507.18852)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A quadratic direct test for Rubey pipe-dream tableaux

**Target.** Billey–McCausland–Minnerath, *A Proof of Rubey's Lattice Conjecture*, [arXiv:2507.18852v3](https://arxiv.org/html/2507.18852v3), Problem 6.1 asks which bounded integer fillings of the Rothe diagram of $`w`$ are pipe-dream tableaux. We give an if-and-only-if test using only $`w,T`$ and a scan of a list of labels, with quadratic time. This is a procedural characterization; it is not a description using a fixed set of inequalities on each pair of cells. Problem 6.2 (direct join) is not asserted here.

## Test

For $`w\in S_n`$, index entries $`t_{xy}`$ by inverse inversions: $`x<y`$ and $`w^{-1}(y)<w^{-1}(x)`$, representing cell $`(w^{-1}(y),x)`$. Mark every entry unused and initialize

```math
b_x=\#\{i\le w^{-1}(x):w(i)\le x\}.
```

Start with the active list $`[1,\ldots,n]`$. For each row $`i=1,\ldots,n`$, with active list $`a_1,\ldots,a_m`$:

1. Set the hand $`h=a_m`$ and decrement $`b_h`$.
2. At $`j=m-1,\ldots,1`$, put $`v=a_j`$. If the entry $`t_{vh}`$ exists, is unused, and equals $`b_v`$, set $`a'_j=v`$ and mark that entry used; keep $`h`$ unchanged. Otherwise set $`a'_j=h`$, set the hand to $`v`$, and decrement $`b_v`$.
3. Require $`h=w(i)`$, then replace the active list with $`a'_1,\ldots,a'_{m-1}`$.

Reject immediately on a negative budget, and after the last row require that every entry is used and all budgets are zero. The test visits $`n(n+1)/2`$ list entries and takes $`O(n^2)`$ time and space with an inversion-indexed array (or just $`O(n)`$ auxiliary working space above a mutable, direct-index input). It also returns the unique pipe dream, by declaring crosses in step 2 exactly where the entry is used.

## Why this recognizes exactly the valid tableaux

Use the usual triangular picture with potential crosses at $`i+j\le n`$; crossing $`(i,j)`$ is labeled $`s_{i+j-1}`$ in the reduced-word reading (the classical compatible-sequence representation). Boundary tiles at $`i+j=n+1`$ are elbows. Thus an active vertical list of length $`n+1-i`$ enters row $`i`$ from above. Its rightmost label necessarily becomes the first horizontal input: the top segment bends left at the boundary, consuming one of its left bumps. At any remaining tile, denote its vertical input $`v`$, horizontal input $`h`$. A cross keeps the vertical and horizontal pipes on their respective axes. An elbow sends $`h`$ down and bends $`v`$ left, consuming one left bump of $`v`$.

In an actual reduced pipe dream the initial $`b_x`$ counts the total left bumps of $`x`$ (Lemma 5.4). Immediately before processing a tile, $`b_v`$ still includes exactly the unprocessed left bumps of its vertical pipe. If this tile is a cross, those bumps are all in strictly lower rows: while $`v`$ stays vertical at the cross it leaves the whole row. The entry must therefore exist, must be unused, and must equal $`b_v`$. Conversely, suppose the entry exists, is unused, and equals $`b_v`$, but this tile is an elbow. Then $`v`$ has just spent a left bump, and its next possible crossing as the vertical pipe is in a strictly lower row. Every later crossing by $`v`$ as the vertical pipe now has fewer than $`b_v`$ left bumps strictly below it. In a reduced pipe dream the pair $`v<h`$ must cross once, always with $`v`$ vertical, and this cross has not occurred yet. It cannot have the requested value later. Thus a cross is forced. The scan exactly follows every valid pipe dream, so it never rejects a valid tableau.

Conversely, an accepting scan provides a triangular diagram by installing crosses at the decisions in step 2 and elbows at all other tiles. The active-list rule is the actual drawing rule for the labels, so the exits spell $`w`$. Every inverse inversion is used once and no other pair crosses. In particular the diagram is reduced. As the budgets finish at zero, at each cross the budget was precisely the number of subsequently consumed bumps in lower rows of the corresponding vertical pipe. The test used the prescribed $`t_{vh}`$, so the reconstructed tableau equals $`T`$. This proves sufficiency without first assuming that $`T`$ is a tableau, and the forced decisions prove uniqueness.

## Independent check

The replay enumerates every possible crossing subset inside the triangle through $`n=6`$, traces each pipe separately, and compares the resulting tableaux with the scan. It also checks the entire entrywise-bounded set of integer fillings through $`n=5`$, including those that cannot occur.
