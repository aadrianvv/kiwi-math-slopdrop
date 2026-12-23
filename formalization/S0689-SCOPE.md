# S0689 formalization scope

Status: 🟡 verified factorial weighted-norm upper bound, not a closure of the complete ranked row.

## Checked statements

`KiwiLean/S0689/Factorial.lean` uses zero-based indices: `generator i = (i+2)! - 1` and `weight i = (i+1)⁻¹` are the manuscript's `p_{i+1}` and `a_{i+1}`. A representation is a finitely supported integer function `c : ℕ →₀ ℤ`; `weightedSum c` is its exact integer weighted sum, and `representationCost c` is the sum of `weight i * |c i|`. `gleasonNorm x` is the real `sInf` of all such costs with weighted sum `x`.

The module proves:

- `generator_sub_mul_generator_pred`: the exact factorial recurrence underlying the manuscript's three-term identity.
- `weightedSum_tripleCoeff_eq` and `representationCost_tripleCoeff`: the weighted sum and exact cost of the explicit three-coefficient representation, with distinctness hypotheses for the nonlinear cost calculation.
- `exists_triple_parameters`: for every `x` and every `k ≥ 1` with `|x| < k`, there is `j ≥ k+2` giving the required representation.
- `tripleCoeff_cost_le`: that representation has cost at most `1 + 4/(k+1)`.
- `gleasonNorm_le_one`: for every integer `x`, `gleasonNorm x ≤ 1`.
- `gleasonNorm_nonneg` and the general `gleasonNorm_le_of_weightedSum` infimum API.

This is the upper-bound half of the supplied factorial example's diameter calculation. It does not prove the matching lower bound `1 ≤ gleasonNorm 1`, the exact diameter, or any completed-group statement.

## Reproducible verification

From `formalization` run:

```bash
lake build KiwiLean.S0689.Factorial
./replays/check-s0689.sh
```

The replay checks the source hash, compiles from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints six axiom reports.

## Outstanding ranked scope

The matching factorial lower bound and exact diameter remain unformalized. For general admissible sequences, the weighted-sequence metric completion, stable greedy section, total separation, small inductive dimension exactly one, dense small cyclic generators, and Gleason partition are all outside the checked scope. No general topological closure is claimed.
