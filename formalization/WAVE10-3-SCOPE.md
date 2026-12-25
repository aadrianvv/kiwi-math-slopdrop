# Wave 10.3 scope: asymptotic uniform permanents over odd prime fields

Status: ✅ `KiwiLean.Wave10_3Finish.wave10_3_ranked_closure` proves the complete ranked statement and passes the strict 22-module cold replay with 98 allowed-axiom reports.

## Ranked statement and Lean semantics

The closure packages two forms of the theorem:

- For every prime `p > 2`, every `0 < η < 1`, and every `ε > 0`, there is a bound `B` such that for every `n ≥ B`, every family of independent entry laws on `Fin n → Fin n → ZMod p` with nonnegative weights, row sums one, and every atom at most `η`, and every residue `z`,
  ```lean
  |permanentMass p n w z - (p : ℝ)⁻¹| < ε.
  ```
  `permanentMass` sums the actual product law over all entry matrices and filters by mathlib's `Matrix.permanent`. Thus the estimate is uniform over all independent, possibly inhomogeneous entry laws with the common atom cap and over all residues.
- The literal Barbados workshop model: `workshopWeight` assigns probability `1/2` to each of `0` and `1` in `ZMod 3` and zero to the other residue. For every `ε > 0`, eventually every residue `z : ZMod 3` satisfies
  ```lean
  |permanentMass 3 n (fun _ _ => workshopWeight) z - (3 : ℝ)⁻¹| < ε.
  ```
  The wrapper proves nonnegativity, total mass one, and the `1/2` atom bound for this explicit law, so the source's uniform random balanced bipartite graph is a direct instance.

The square-zero product identification with the actual permanent, collision estimates, frequent/rare coordinate decomposition, recurrence, and final averaging argument are local Lean proofs. No external random-matrix theorem or sanity computation is a premise.

## Ranked boundary

This covers every fixed odd prime and independent nonuniform entries with atom probabilities bounded away from one, including the original modulo-three uniform-bit question. It does not claim uniformity in `p`, prime-power fields with nonuniform entries, characteristic two, or a quantitative rate beyond the displayed eventual `ε` bound.

## Verification

From `formalization/` run:

```bash
./replays/check-wave10-3-cold.sh
```

The replay checks all 22 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 98 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms.
