# S0369: partial formalization (counting core)

This is a **partial** Lean development for [S0369](../results/number-theory-and-additive/s0369-tao-distinct-summands-balog-szemeredi/PROOF.md);
the ranked minimax statement is **not** closed and no badge is claimed.

## Checked in `KiwiLean/S0369/Main.lean`

- `card_box`: the digit box `Fin n → Fin q` has `q ^ n` points.
- `card_fiber`: a coordinate fibre of the box has `q ^ (n - 1)` points (via `Fin.insertNth`).
- `addE`, `addE_self`, `addE_of_ne`: the sum of a box point with a basis vector, digitwise into `ℕ`.
- `addE_inj_core`: `a + e_i` determines both `a` and `i` when the `i`-th digit is maximal. This is
  the injectivity that makes the pairs *dropped* by the graph useful, because their sums leave the
  box.
- `card_maxPairs`: the dropped pairs of `A × I` are counted coordinate by coordinate.

All four carry only `propext`, `Classical.choice`, `Quot.sound`.

## Remaining obligations for the ranked statement

1. The exact restricted sumset `A +_G B = A₀ \ {0}` (size `q ^ n - 1`), so that `K = 1` applies
   strictly, and the edge count `|G| = n (q - 1) q ^ (n - 1)` (density `1 - 1/q`).
2. The row count: with `X (a) = #{i : a i = q - 1}`, the second-moment identity
   `∑ a, X a ^ 2 = n q ^ (n-1) + n (n-1) q ^ (n-2)` and the resulting Chebyshev bound
   `#{a : X a < n/(2q)} ≤ 4 q ^ n q / n`. This yields
   `|A' + B'| ≥ (c^3/32) (1 + ε n) q ^ n` for `|A'| ≥ c q ^ n` and `|B'| ≥ c n`.
3. The general inclusion–exclusion bound `|A + B| ≤ |A +_G B| + (m n - |G|)`, giving the matching
   upper bound `1 + ε n`.
4. The asymptotic statement that no constants `c, C` depending only on `δ` work, and the
   arbitrarily slowly diverging aspect-ratio refinement of the sidecar manuscript.

Items 2 and 3 are the remaining mathematical content; item 2 needs the two-coordinate fibre count
`q ^ (n - 2)`.
