# S0580 formalization scope

Status: 🟡 verified exact two-state hitting/mixing family and all five uniform sharpness lower bounds, not a closure of the general ranked row.

## Checked statements

`KiwiLean/S0580/TwoState.lean` constructs the two-state continuous-time family with rates `0 → 1` equal to `p` and `1 → 0` equal to `1-p`, target `{1}`, and `0 < p < 1`. The uniformized stochastic matrix is obtained from the existing S0001 `Uniformization.transition` at clock rate one. The continuous-time kernel is the actual matrix exponential `exp (t • (K - 1))`, and `survival p t x` applies the killed matrix exponential for target `{1}` to the alive vector.

The module proves:

- Nonnegative stochastic rows, a normalized nonnegative stationary law, and stationarity under the uniformized transition.
- Exact discrete killed survival `(1-p)^n` from state `0` and zero from state `1`.
- The Poisson-mixture identity for the actual killed matrix exponential, hence `survival p t 0 = exp (-(p*t))` and `survival p t 1 = 0` for `t ≥ 0`.
- `stationarySurvival p t = (1-p) * exp (-(p*t))`.
- `meanFrom p 0 = 1/p` and `meanFrom p 1 = 0`, where `meanFrom` is the integral of the exact continuous-time killed survival, the same expected-hitting-time tail semantics used by S0001.
- `stationaryMean p = (1-p)/p` for the integral of stationary survival and `weightedMean p = (1-p)/p` for the stationary-weighted sum of starting-state means.
- The combined `twoState_chain_and_hitting` theorem assembling all of these claims.
- The full transition formula `fullTransition p t x z = stationary p z + exp (-t) * ((if x = z then 1 else 0) - stationary p z)`, proved from idempotence of the uniformized matrix and the Poisson tail series.
- Exact row total variations and, for `0 < p < 1/2`, `worstTV p t = (1-p) * exp (-t)`, with the maximum taken over both states.
- For `0 < b < 1-p`, `mixingTime p b = log ((1-p)/b)`, where `mixingTime` is the literal `sInf` of `{t | 0 ≤ t ∧ worstTV p t ≤ b}`.
- Exact sharpness data: `exp (p*t) * stationarySurvival p t = 1-p`, quasi-stationary point mass at zero with TV distance `p`, rate/mean and amplitude absolute errors `p`, and `mixingRatio p b = p * log ((1-p)/b) / (1-p)`.
- The combined `twoState_sharpness_data` theorem assembling these formulas.
- Uniform sharpness lower bounds: `mixingRatio` is positive and at most `2*p*log(1/b)`, and every error `E = p` satisfies `(1/2)/log(1/b) ≤ E / mixingRatio p b`. `twoState_sharpness_lower_bounds` instantiates this for the rate/mean error, amplitude error, QSD TV error, and time-zero Kolmogorov error.
- `normalizedSurvival p t = (1-p) * exp (-(1-p)*t)` is proved equal to `stationarySurvival p (stationaryMean p * t)` for `0 < p < 1` and `t ≥ 0`, so it is exactly the survival function of the hitting time normalized by its mean.
- `normalizedW1 p` is defined directly by the standard nonnegative-scalar survival-integral formula `∫ t in Ioi 0, |normalizedSurvival p t - exp (-t)|`; no optimal-transport API or external premise is assumed. Its integrand is proved integrable.
- On `0 ≤ t ≤ 1/4`, `normalizedSurvival_sub_exp_le` gives a uniform negative survival-difference bound using `Real.exp_le_two_add_div_two_sub`. Full-set integral monotonicity then proves `p * exp (-(1/4)) / 8 ≤ normalizedW1 p` and `(exp (-(1/4))/16) / log(1/b) ≤ normalizedW1 p / mixingRatio p b`.
- `twoState_all_sharpness_lower_bounds` combines the rate/mean, amplitude, QSD, time-zero TV, and normalized-W1 lower bounds.

## Reproducible verification

From `formalization` run:

```bash
lake build KiwiLean.S0580.TwoState
./replays/check-s0580.sh
```

The replay checks nine source hashes, recompiles the eight local S0001 dependency modules and the S0580 module from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints thirty-five new axiom reports.

## Outstanding ranked scope

The general finite irreducible-chain bounds, killed-semigroup resurrection contraction, general quasi-stationary fixed point, general rate and amplitude estimates, TV/W1 bounds, reversible estimates, and maximal correlation remain unformalized. For the two-state family, all five explicit uniform positive lower bounds are proved, including normalized W1. The remaining ranked scope is the general finite irreducible-chain theory: killed-semigroup resurrection contraction, general quasi-stationary fixed points, general rate and amplitude estimates, TV/W1 bounds, reversible estimates, and maximal correlation.
