# R400 §6: cyclic majorant and exact arithmetic replay

The proof file supplies a Lean interface for the cyclic computation in §6; it is not the analytic proof of R400. It separates the infinite nonnegative Laurent series from finite indexed integer arrays and reproduces all 130 numerical cases.

* `foldLaurent_convolution` proves that folding nonnegative Laurent coefficients modulo (m) commutes exactly with convolution. Tonelli and the change of variables ((n,i) leftrightarrow (i,n-i)) justify all changes of order in `ℝ≥0∞`.
* `foldedBounds20` takes a certified folded cap and passes it to the original mode (1) and to the geometric sum starting at mode (2). The numerator uses exponents (2,ldots,21), not (1,ldots,20).
* `roundedCyclicDiv_sound` and `roundedCyclicPower_sound` prove upper enclosures with the exact scale and upward division convention. Iterating with divisor (1) gives the powers of (Q); iterating with divisor (k) at step (k) gives (P^k/k!). `packedRoundedCyclicDiv_slot` checks that the evaluator's concrete 20-slot calculation is this same operation.
* `expUpperRational_sound` gives a rational upper bound for the real exponential on (|x|le4), namely (sum_{j<36}x^j/j!+2|x|^{36}/36!). `le_scaledCeil_decode` proves that rounding a nonnegative rational up to scale (10^{36}) preserves an upper cap. `shiftCells_cover` covers the entire allowed real shift interval, including the final short cell.

The arithmetic uses the source's cyclic period, scale, (P,Q) mass checks, individual finite harmonic bounds, common residue tails, cell endpoints and strict final comparisons. The real scalar exponentials use the proved Taylor bound instead of the Python's rectangular exponential routine. The original source is Kiwi main `fbd11aa70792ef21f83c97d8dd8155b7314b6ed3`, R400 `PROOF.md`:213–246 (equation (11) at 229–235) and `checks/general.py`:193–256 (cyclic multiplication 202–207; majorant 210–247; final check 250–256).

The exact executable `majorantReplay` returns `Except.ok ((190505, 9185), 528280, 16199)`. Exact Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` checked the single file with `--error=hasSorry` and warnings as errors; the replay and axiom checks were run by appending `private/CheckR400Majorant.lean` through stdin:

```sh
cat KiwiLean/R400/CyclicMajorant.lean /path/to/CheckR400Majorant.lean |
  lake env lean --stdin -j1 -M3500 --error=hasSorry -DwarningAsError=true \
    -DautoImplicit=false -DrelaxedAutoImplicit=false
```

The guide's replay check is an executable diagnostic, not a proof of the concrete cell inequalities. The proof does not yet compose every finite charge into a proof that the computed row majorizes the entire (11). It also does not prove (10)'s actual Fourier interval evaluation, the analytic derivation of (11), or the analytic starting and tail envelopes. In particular, do not claim a formalization of (7) or of the Goldberg theorem from this file alone.
