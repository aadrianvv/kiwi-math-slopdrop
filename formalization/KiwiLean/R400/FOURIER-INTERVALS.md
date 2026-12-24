# R400 §5: exact rectangular exponentials for the Fourier replay

This formalizes a subfamily of the original 24-sample calculation, not the theta quotient or the final Fourier table. The same executable definitions are used in both the proofs and the trace checker.

- Integer endpoints are scaled by exactly `10^36`. Real products use all four corners, with downward rounding for the minimum and upward rounding for the maximum. Complex division checks that its real squared-norm interval has a strictly positive lower endpoint.
- `Rectangle.expBox_sound` certifies the original complex exponential calculation: divide by 64, evaluate the degree-35 polynomial by descending Horner steps, enlarge both coordinates by one scaled unit, and square six times. The known positive integer divisors in the Horner loop and rescaling are proved positive directly, so their redundant dynamic check need not be repeated. The Taylor bound uses the input's proved rectangle magnitude, not a floating-point estimate.
- `piBox_sound` proves the actual 32-term Machin seed from the adjacent even and odd arctangent sums. `phaseBox_sound` therefore certifies the computed box for `exp(-inθ)` at each of the 24 angles with no external π enclosure.
- The two authentic sample exponentials are `u = exp(α iθ)` and `q = exp(iπτ)` with `τ = 3 + sqrt(6)(u+i)/(u-i)`. `sampleExponentPair_sound_of_cosh` certifies these exact computed boxes from successful execution and the original nonnegative parameter with `cosh ℓ = 5`. It proves the square-root box and uses the actual two computed cosh comparisons to bracket ℓ. `nomeShort_sound` turns the checked squared-coordinate magnitude into `‖q‖ < 0.23`.

Source pin: Kiwi main `fbd11aa70792ef21f83c97d8dd8155b7314b6ed3`. R400 `checks/general.py`:37–119 (rectangles, exponential), 122–137 (Machin, length and square-root brackets), 140–148 (the two sample exponentials and nome guard), 176–184 (angles and Fourier phase weights). `PROOF.md`:59–67 and 197–211 describes the matching modular and sample expressions.

From the Kiwi `formalization` directory, with Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, the exact strict command is:

```sh
set -o pipefail
lake build +KiwiLean.R400.FourierIntervalReplay
lake env lean -j1 --error=hasSorry -DwarningAsError=true \
  checks/R400FourierIntervals.lean | python3 checks/r400_interval_hashes.py
```

The assertion checker compares SHA-256 over every endpoint line with the exact instrumented Python-source output: 504 phase rectangles (`n=-10,…,10`, `j=-12,…,11`) and 96 sample rectangles (two exponentials for each of the two cases at the 24 angles). It also runs the two length-bracket checks and all 48 nome-size checks. This trace match is an executable test, not a closed Lean proof of the numerical hashes. The semantic theorems instead say exactly what a successful checked operation encloses.

The remaining §5 work is to enclose `τ′`, `τ″/τ′`, the theta numerator and denominator with their degree-42 remainder, the quotient and `D(iθ)`, and then the interval weighted sum and table (10). This module does not prove (10), (7) for a particular analytic map, or the Goldberg theorem.
