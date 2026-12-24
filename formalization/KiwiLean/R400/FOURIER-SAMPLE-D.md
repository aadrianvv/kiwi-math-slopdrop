# R400 §5: the full sample-value rectangle

This packet completes the interval arithmetic for the source’s `sample(t, theta)` formula for `D(iθ)`. It consumes `FourierIntervalReplay` for the scale, Machin π, length bracket, complex interval operations and the two exponentials. It does not derive the modular identification used to state (4), certify the Fourier sums or prove table (10).

## Main steps

1. The line-145 factor is `−2i·sqrt(6)·αu/(u−i)²`; the line-146 factor is `α·(1−2u/(u−i))`. The code uses the original rounded complex divisions. The differentiation lemmas identify these with `τ′` and `τ″/τ′`; the sample-angle theorem discharges the nonzero factors from `cosh ℓ=5`, the nonzero sign and the fact that `u` is real and positive.
2. The exact theta coefficients have square support (with multiplicity two except at zero) or pronic support `m(m+1)` (with multiplicity one). Lean checks that both restrict to the literal source tables through mode 42. The finite recurrence accumulates the same `q^n`, unweighted sum and `n`-weighted sum as Python.
3. The executable nome guard gives `‖q‖<23/100`. For both sums the omitted terms start at `n=43` and are bounded by `2n·(23/100)^n`. Their sum is exactly `2r^43(43−42r)/(1−r)^2`, strictly below `10^-23`. The original rectangular padding therefore encloses both true infinite sums in both coordinates. The checked division and the second case’s `1/4` term give the exact theta ratio.
4. `sampleDBox_sound` consumes the real accepted length check and the accepted sample computation, then proves that the actual returned rectangle contains the full sample formula defined from these exact complex series and factors.

## Source and replay

Source pin: Kiwi main `fbd11aa70792ef21f83c97d8dd8155b7314b6ed3`; R400 `checks/general.py`:140–164, blob `5e65c59066db470ea4923cfd410a3780e3ffc550`. The exact formulas are in `PROOF.md`:80–88 and 197–209. In one strict cached Lean 4.35.0 check (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`), build the actual module and run the checked trace:

```sh
set -o pipefail
lake build +KiwiLean.R400.FourierSampleD
lake env lean -j1 --error=hasSorry -DwarningAsError=true \
  checks/R400SampleD.lean | python3 checks/r400_sample_d_hash.py
```

The hash checker compares all four integer endpoints of all 48 rectangles with the authentic Python `sample` entry point, for both cases and `j=-12,…,11`. It checks 7,430 bytes with SHA-256 `8a406ac59ecb1af20ad5cfc9ffa46bf3fc1b89fc45029c2be6d0ab0c54796862`. This exact executable trace match is not a kernel proof of the numerical equality. The conditional soundness theorem gives the kernel-level semantics of any accepted replay.

The next independent step is the signed interval Fourier sum and its alias allowance, followed by comparison to the table (10) caps. This packet contains no Goldberg theorem or badge changes.
