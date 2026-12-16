# R400 §5: from a pointwise strip bound to Fourier reconstruction

The manuscript’s (9) has two distinct statements: a pointwise bound on `D` and a bound on the Fourier coefficients. This chapter proves the second from the first and removes the separate Fourier-series assumption at the sample points. It does not certify the Jacobi-product estimate for the pointwise bound.

1. A mode coefficient is the normalized integral of `D(z) exp(-n z)` over the central vertical line and one period. For either shift `x=±9/5`, Cauchy–Goursat on the rectangle gives the same value: the horizontal integrals cancel because the integrand is `2πi`-periodic. `verticalIntegral_eq_center` handles both orientations.
2. Shift right for a nonnegative mode, left for a negative mode. The modulus of the demodulation factor becomes `exp(-(9/5)|n|)`. The pointwise cap `3000` therefore yields `3000 exp(-(9/5)|n|)`, and a seven-term real exponential lower bound verifies `exp(9/5)>6`. In particular the exact decay used by the alias checker follows.
3. The continuous periodic trace descends to `AddCircle (2π)`. Its canonical circle Fourier coefficients agree with the contour coefficients. Their two-sided geometric bound makes the sequence summable, so Mathlib gives the pointwise Fourier expansion on the whole central line, not only at the 24 sample points.
4. `table10_of_pointwiseStrip` and `winding_of_pointwiseStrip` feed these two consequences directly to the accepted original rectangle replay. For a logarithm coefficient the relation `h_n = D_n/n` remains explicit, whereas winding needs integer `D_0`. `coefficient_eq_centeredIntegral` also supplies the normalized integral on `[-π,π]` without needing the pointwise bound or holomorphicity.

Source: R400 `PROOF.md` at Kiwi main `fbd11aa70792ef21f83c97d8dd8155b7314b6ed3`, lines 162–178 (pointwise bound and contour shift), 180–188 (table), and 210–211 (Fourier sampling). The analytic premise is differentiability on the closed strip `|Re z|≤9/5`, vertical periodicity on that strip, and `‖D(z)‖≤3000` there. The handoff additionally requires that `D` on the central sample points agrees with the formula evaluated by the rectangle replay. It does not derive the modular identification in (4).

The open analytic work begins at the pointwise 3000 estimate itself. The source reduces it to bounds on `Im τ`, the two geometric derivative factors, and a Jacobi-product logarithmic derivative estimate; the present `coefficient_decay` theorem never assumes or proves those from any finite sample. These facts are separate from the verified Fourier reconstruction.

The pinned checker was run with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Use the complete core source and exact existing four module sources, then the additive `FourierStripHandoff.lean`. The supplied private flattening helper emits the same source stream as the targeted stdin check; it does not copy any archive fixtures or change the previous replay.

```sh
lake build +KiwiLean.R400.FourierStripHandoff
lake env lean -j1 --error=hasSorry -DwarningAsError=true checks/R400FourierStrip.lean
```
