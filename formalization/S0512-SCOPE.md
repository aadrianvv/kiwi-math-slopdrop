# S0512 formalization scope

Status: 🟡 verified dual algebra, not a closure of the complete ranked row.

## Checked statements

`KiwiLean/S0512/Dual.lean` defines the manuscript’s high forecast `l+d`, denominator, dual coefficients, and three-pair prior. It proves:

- `one_sub_dualC_mul_denom`: the exact denominator identity `(1-c)M = d(2l+d)` used to reduce feasibility to the quadratic condition.
- `capped_dual_identity`: the complete capped-case dual expression equals `d(y-l)^2 / (M y (y+d))`, including every denominator and the final square numerator.
- `pairPrior_dual_eq`: at the three-pair prior `p_l = 2lh/(l+h)`, the dual upper bound `a p_l + c(1-p_l)` is exactly `p_l/h`.

These are algebraic supporting lemmas only. No random variable, calibration hypothesis, expectation, probability bound, or attaining probability space has yet been formalized.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0512.sh
```

The script checks the source hash, compiles from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints all three axiom reports.

## Outstanding ranked scope

The general calibrated dual pointwise inequality and its expectation argument, all nonlinear/affine/flat regimes and endpoints, the finite attaining laws, both directions of every formula, and the exact fixed-prior supremum remain unformalized. The endpoint cases `d=1/2` and `d=1` and the claimed finite three-pair attaining distribution are outside the current checked scope.
