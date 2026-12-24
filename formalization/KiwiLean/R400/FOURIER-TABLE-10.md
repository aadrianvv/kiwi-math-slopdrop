# R400 §5: the exact discrete Fourier replay and table (10)

This is the next verification layer after the separate interval-sample and geometric alias proofs. It uses the actual 24 `sampleDBox` rows, not supplied rectangles for an already evaluated average. Each case reuses its samples, checks all modes from −10 to 10, and rejects on any failed division or terminal margin.

## Soundness

1. `averageBox_sound` follows the original left fold of products of sample and phase rectangles, then the original outward-rounded complex division by 24. The indexing is `j−12` and the phase is `exp(−inθ)`. The resulting mathematical object is exactly `fourierAverage24` from the alias module.
2. For a rectangle B, the code's scalar upper bound is its summed coordinate magnitudes divided by `10^36`. Acceptance proves the strict rational margin with the allowance `6001 / 6^(24−|n|)`; the proof checks that this exact rational is the alias allowance used by the earlier theorem.
3. At nonzero n the checked bound is `|n| H_n / 10^6` before division. `table10_of_checkedFourierCase` transfers it to the exact logarithm coefficient under `h_n = D_n/n`. At n=0 the code first adds the integer t, then tests the `1/10` margin; `winding_of_checkedFourierCase` gives winding `−t` under the known integrality of `D_0`.

The explicit analytic inputs are the Fourier expansion of the exact sample formula, the strip coefficient decay (9), and the logarithm coefficient relation (or integrality at zero). The length parameter uses the earlier checked cosh bracket. This layer does not derive those analytic facts and does not assert the full Goldberg theorem.

## Source and replay

Source: Kiwi main `fbd11aa70792ef21f83c97d8dd8155b7314b6ed3`, R400 `checks/general.py`:167–191 (H and the original `fourier` function; raw average at line 184), and `PROOF.md`:162–188,197–211 ((9), (10) and the alias-aware discrete calculation). The earlier files are `FourierIntervalReplay.lean`, `FourierSampleD.lean` and `FourierAlias24.lean`. No earlier source bytes are changed.

From Kiwi's `formalization` directory, with Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`:

```sh
set -o pipefail
lake build +KiwiLean.R400.FourierTable10
lake env lean -j1 --error=hasSorry -DwarningAsError=true \
  checks/R400FourierTable.lean | python3 checks/r400_fourier_table_hashes.py
```

The executable test compares every integer endpoint in the 42 raw average rectangles and every literal H entry (40 rows) with the actual Python function instrumented after ordinary division by 24. The hashes are checked executable diagnostics, not closed Lean proofs of the concrete trace equality. The semantic theorems say what any accepted replay certifies.
