# Wave 50.8 scope: sharp uniform cycle-descent asymptotics

Status: ✅ `KiwiLean.Wave50_8.wave50_8_ranked_closure` proves the complete ranked statement and passes the strict 31-module cold replay with 88 allowed-axiom reports.

## Ranked statement and Lean semantics

The closure packages both required conclusions:

- `UniformCycleFraction`: the actual `maximumError beta betaCycle n` tends to zero.
- `sharp_uniform_cycle_error`: there is a real constant `C` such that eventually
  ```lean
  1 / ((n : ℝ) - 1) ≤ maximumError beta betaCycle n
  maximumError beta betaCycle n ≤ 1 / (n : ℝ) + C / (n : ℝ)^2
  ```
  and, for every sufficiently large odd `n`,
  ```lean
  maximumError beta betaCycle n = 1 / ((n : ℝ) - 1).
  ```

Here `beta n I` and `betaCycle n I` are literal `Nat.card` counts of permutations with exact descent set `I`, with `betaCycle` additionally requiring `p.IsCycleOn Set.univ`. `maximumError` takes the supremum over the actual finite type `nontrivialCuts n`, and its relative-error formula is proved equal to the absolute signed error. Thus the formal statement is about the source's permutation counts, not an abstract character surrogate.

The descent-set decomposition, cycle reindexing, divisor estimates, shuffle lower bounds, endpoint and fringe estimates, and final sharp assembly are local Lean proofs. The separate character-theoretic companion with published inputs is not a premise of this closure.

## Ranked boundary

This proves uniform convergence, the sharp `1/n + O(1/n²)` upper order with the stated lower bound, and the exact `1/(n−1)` value for all sufficiently large odd `n`. It does not classify the maximizer for general even `n`, give an explicit effective threshold, or formalize every special case in the source paper.

## Verification

From `formalization/` run:

```bash
./replays/check-wave50-8-cold.sh
```

The replay checks all 31 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 88 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms.
