# R400 §6: soundness of the cyclic majorant replay

This is a conditional formalization of the numerical majorant stage, not of the analytic Goldberg theorem. The main theorem, `KiwiLean.R400.replayMajorantCell_sound`, refers to the same `replayMajorantCell` that the numerical checker calls. If the code accepts one cell and returns two rationals, those two numbers bound the two expressions in (7), assuming the source’s pointwise inputs.

## Exact inputs and output

- `a` is the nonnegative Laurent majorant for the coefficients of `p`, with `a 0 = 0`. Its first sixteen modes on each side are bounded by the rational expression from (5), using the correct cell endpoint for each sign. Larger modes are bounded by `2·r_*^|n|`.
- `H` supplies the positive and negative coefficient caps: table (10) through mode 10 and `3000·6^-|n|/|n|` outside that range. The finite code does not establish those facts about the analytic map.
- The analytic comparison is exactly that each **positive** target mode is bounded by the corresponding coefficient of the complete Laurent expression (11). No hypothesis at mode zero is needed. The weight radius is at most `r_* = 161/1000`.
- The strict numerical targets in the executable are `0.21` for `t=1`, `0.54` for `t=2`, and `0.025` for the higher-mode sum in either case. The separate `shiftCells_cover` theorem handles the full interval and the short final cell.

## Proof route

1. Add nonnegative Laurent coefficients within each residue modulo 20. Tonelli and the exact change of variables `(n,i) ↔ (i,n-i)` give `fold(P*Q)(r) = Σ_j fold(P)(j) fold(Q)(r-j)`. In `fold_charge11`, a signed harmonic `j` therefore reads the input residue `r-j`.
2. `initialMajorantRows_dom` proves all three integer initial arrays from the pointwise envelopes. Each finite signed charge is rounded upward in its own residue. The omitted modes cost at most `4·Σ_{n≥17}(n+2)r_*^n = 4·r_*^17(19−18r_*)/(1−r_*)²`, charged independently to every residue. Total nonnegative mass multiplies under cyclic convolution.
3. The logarithm retains powers 2 through 32 and bounds the rest geometrically. The retained harmonics use their exponential powers 0 through 32; for the omitted factorial terms the successive ratio is at most `1/2` beginning at degree 33. The large harmonics start at absolute frequency 11. Their exponential factor and the total mass of the inner exponential combine into the rate `exp(0.323+0.27)/6`. Both signs are counted.
4. Upward integer division at scale `10^36`, real exponential Taylor upper enclosures, and rational-to-scaled rounding are checked separately and then applied to the actual packed rows. Input row masses and the geometric-ratio test are extracted from successful execution. All three series remainders after initialization are supplied by proved lemmas.
5. The higher-mode readout begins at `n=2`; every block of 20 contributes the same cyclic numerator and an extra factor of `r_*^20`. This is why the numerator includes modes 2 through 21 and is divided by `1−r_*^20`.

## Source and replay

Source pin: Kiwi main `fbd11aa70792ef21f83c97d8dd8155b7314b6ed3`. R400 `PROOF.md`:98–106 for (5), 114–119 for (7), 162–188 for the two Fourier enclosures, and 213–246 for the exact expression (11) and numerical reduction. The runnable source is `checks/general.py`:193–256 (cyclic multiplication 202–207; majorant 210–247; final check 250–256). The Lean evaluator uses a proved Taylor real-exponential allowance in place of that Python script's rectangular exponential allowance.

From the Kiwi `formalization` directory with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, replay the exact source plus the separate checker:

```sh
cat KiwiLean/R400/CyclicMajorant.lean checks/R400Majorant.lean |
  lake env lean --stdin -j1 -M3500 --error=hasSorry -DwarningAsError=true \
    -DautoImplicit=false -DrelaxedAutoImplicit=false
```

The strict entry point executes all 130 cells and verifies `((190505, 9185), (528280, 16199))` in millionths. This exact-rational replay is an executable assertion, not a closed kernel proof of all concrete cell results. It does not derive (11) from the analytic logarithm, prove (5) for an actual map, evaluate the 24 samples that justify (10), or prove the Goldberg theorem. The word, moment-margin and Fourier-alias components are distinct records.
