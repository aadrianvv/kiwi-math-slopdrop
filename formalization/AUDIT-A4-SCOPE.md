# Audit A4 scope: sharp density for connected mixed palettes

Status: ✅ `KiwiLean.AuditA4.audit_a4_ranked_closure` proves the complete ranked connected-palette statement and passes the strict 42-module cold replay with 65 allowed-axiom reports.

## Ranked statement and Lean semantics

For every positive `k`, the closure packages two obligations:

- For every finite nonempty indexed palette `C` of `Shape k` and every infinite translational packing `P` that is maximal, every `ε > 0` eventually gives
  ```lean
  (k : ℝ) / (k ^ 2 - armA k ^ 2 - armB k ^ 2 : ℕ) - ε ≤
    ((occupiedSquare C P n).card : ℝ) / (n : ℝ) ^ 2.
  ```
  `Shape k` contains an actual finite cell set with an origin, cardinality at most `k`, and connectedness of its edge-adjacency graph. `infinitePacking` and `infiniteMaximal` are the actual disjointness and maximality predicates; no periodicity or global regularity hypothesis is added.
- There is an explicit `Unit`-indexed palette and infinite maximal packing whose occupied-square densities tend to exactly
  ```lean
  (k : ℝ) / (k ^ 2 - armA k ^ 2 - armB k ^ 2 : ℕ).
  ```

Together these prove the sharp minimum over connected mixed palettes, rather than only a lower bound for one shape or only an abstract torus estimate. The finite-square comparison, planar density argument, connected-palette surplus charges, and explicit L-shaped attaining packing are local Lean proofs.

## Ranked boundary

This covers every finite nonempty palette of connected shapes with at most `k` cells, using translates only. It does not claim the unrestricted question allowing disconnected polyominoes, prescribed rotational orbits, or the exact clumsiness of each individual palette.

## Verification

From `formalization/` run:

```bash
./replays/check-audit-a4-cold.sh
```

The replay checks all 42 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 65 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. No external certificate is a premise.
