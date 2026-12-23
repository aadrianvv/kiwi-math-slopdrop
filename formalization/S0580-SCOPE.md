# S0580 formalization scope

Status: 🟡 verified exact two-state hitting-time family, not a closure of the complete ranked row.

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

## Reproducible verification

From `formalization` run:

```bash
lake build KiwiLean.S0580.TwoState
./replays/check-s0580.sh
```

The replay checks eight source hashes, recompiles the seven local S0001 dependency modules and the S0580 module from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints twelve axiom reports.

## Outstanding ranked scope

The general finite irreducible-chain bounds, mixing-time ratio, killed-semigroup resurrection contraction, quasi-stationary fixed point, rate and amplitude estimates, TV/W1 bounds, reversible estimates, maximal correlation, and general sharpness asymptotics remain unformalized. The exact full transition matrix and mixing-time function `d(u) = (1-p)e^{-u}` for this two-state family are also not yet proved, so no complete sharpness claim is made.
