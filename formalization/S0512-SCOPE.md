# S0512 formalization scope

Status: 🟡 verified dual algebra and an explicit finite calibrated attaining law, not a closure of the complete ranked row.

## Checked statements

`KiwiLean/S0512/Dual.lean` defines the manuscript’s high forecast `l+d`, denominator, dual coefficients, and three-pair prior. It proves:

- `one_sub_dualC_mul_denom`: `(1-c)M = d(2l+d)`.
- `capped_dual_identity`: the complete capped-case expression equals `d(y-l)^2 / (M y (y+d))`.
- `pairPrior_dual_eq`: at `p_l = 2lh/(l+h)`, the dual upper bound is exactly `p_l/h`.

`KiwiLean/S0512/FiniteLaw.lean` constructs the actual finite law on three forecast pairs `(l,h)`, `(h,l)`, `(l,l)` and two outcome values, hence eight atoms. Its masses are:

- `p_l/2` for outcome `B=1` at each off-diagonal pair;
- `(p_l/(2h))(1-h)` for outcome `B=0` at each off-diagonal pair;
- zero for `B=1` at `(l,l)` and `1-p_l/h` for `B=0` at `(l,l)`.

Under the stated positivity and denominator hypotheses, the module proves every mass is nonnegative, the total mass is one, and the `B=1` mass is exactly `p_l`. `calibrated_forecastX` and `calibrated_forecastY` prove the calibration equation at every real forecast value in the product form `E[B·1_{X=x}] = xP(X=x)`, and similarly for `Y`; no division by a zero-probability conditioning event is hidden. `disagreementMass_eq` proves the disagreement probability is `p_l/h` when `d>0`.

`finite_law_dual_eq` identifies this disagreement probability with the dual upper bound, and `finite_law_spec` packages nonnegativity, total mass, prior, both calibrations, disagreement, and dual equality into one checked theorem.

`KiwiLean/S0512/General.lean` now provides the general finite-law expectation API. `PointCalibrated` uses fiberwise product-form calibration at every real forecast value, and `pointCalibrated_of_product` converts the equivalent indicator-sum form. `correction_eq_zero` proves that every calibrated correction expectation `(B-X)f(X)` vanishes by grouping atoms into forecast fibers, without dividing by zero-probability events. `expectation_dual_bound` proves the dual expectation inequality from nonnegative masses, total mass one, calibration of both forecasts, and an explicit pointwise dual inequality. This is the general expectation argument required by manuscript equation (3); the pointwise inequality itself is still a separate obligation.

`KiwiLean/S0512/DualPointwise.lean` defines the manuscript’s `q_L`, `q`, `f`, and `r` functions and proves `x f(x) = q(x)`, both outcome reductions, the high-forecast formula `r(x) = max((c/2-1)(1-x)/x, -a/2)`, and the global lower bound `-a/2 ≤ r(x)` on `[0,1]`. It proves `lowQ` nonnegativity from the exact dual hypothesis, `q ≤ c/2`, and monotonicity of `lowQ` by cross-multiplied ratio estimates. `dual_false_of_disagreement` proves every ordered and unordered `B=0` discrepancy case, while `dual_false_of_no_disagreement` and `dual_true_of_no_disagreement` prove both outcome cases without discrepancy. The remaining pointwise obligation is `B=1` with a discrepancy, including its capped and uncapped subcases.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0512.sh
```

The script builds the pinned dependencies, checks source hashes, compiles `Dual.lean`, `FiniteLaw.lean`, `General.lean`, and `DualPointwise.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints twenty-six axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

The `B=1` discrepancy pointwise inequality and its capped/uncapped subcases, all nonlinear/affine/flat regimes and endpoints, mixing constructions for the flat and affine portions, both directions of every fixed-prior formula, and the exact supremum `F_d(p)` remain unformalized. The finite law is an attaining construction for the three-pair nonlinear case, and the general module supplies its expectation bound once the pointwise inequality is supplied; neither is a proof of the complete ranked theorem.
