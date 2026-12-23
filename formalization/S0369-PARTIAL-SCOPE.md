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
- `removeNth_fiber_inj`, `removeNth_fiber_image`: the `i`-th fibre of the box is isomorphic to the
  box of one lower dimension via `Fin.removeNth i`.
- `card_fiber2`: a two-coordinate fibre of the box has `q ^ (m - 1)` points.
- `sum_X`, `sum_X_sq` (`sum_XI`, `sum_XI_sq`): the first and second moments of the number of
  maximal digits, `∑ (X a) = n q ^ (n-1)` and `∑ (X a)^2 = n q ^ (n-1) + n (n-1) q ^ (n-2)`,
  in the version over the whole coordinate set and over an arbitrary coordinate subset `I`.

Every listed theorem carries only `propext`, `Classical.choice`, `Quot.sound`, and the file checks
cleanly under `lake env lean -DwarningAsError=true --error=hasSorry`.

```sh
lake build KiwiLean.S0369.Main
lake env lean -DwarningAsError=true --error=hasSorry KiwiLean/S0369/Main.lean
```

## Remaining obligations for the ranked statement

1. The exact restricted sumset `A +_G B = A₀ \ {0}` (size `q ^ n - 1`), so that `K = 1` applies
   strictly, and the edge count `|G| = n (q - 1) q ^ (n - 1)` (density `1 - 1/q`).
2. The row count. The two moment identities are checked; still missing is their consequence, the
   Chebyshev bound `#{a : X a < n/(2q)} ≤ 4 q ^ n q / n` with `X` taken over `I`, which requires
   the variance identity `∑ a, (X a - |I|/q)^2 = |I| q ^ (n-1) (q - 1)` in `ℝ` and the resulting
   `|A' + B'| ≥ (c^3/32) (1 + ε n) q ^ n` for `|A'| ≥ c q ^ n` and `|B'| ≥ c n`. The remaining
   difficulty is real-arithmetic bookkeeping of the `ℕ`-valued moments, not new mathematics.
3. The general inclusion–exclusion bound `|A + B| ≤ |A +_G B| + (m n - |G|)`, giving the matching
   upper bound `1 + ε n`.
4. The asymptotic statement that no constants `c, C` depending only on `δ` work, and the
   arbitrarily slowly diverging aspect-ratio refinement of the sidecar manuscript.

Items 2 and 3 are the remaining mathematical content; item 2 needs the two-coordinate fibre count
`q ^ (n - 2)`.
