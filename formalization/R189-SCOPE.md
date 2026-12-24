# R189: simultaneous bounds for a lattice basis and its dual

The complete sharp Lean entry point is [SeysenFromLRR](KiwiLean/R189/SeysenFromLRR.lean). It proves the [ranked bound and smaller-peel companion](../results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/SMALL-PEELS.md).

- `sharp_polynomial_seysen`: for each ε > 0, one positive constant independent of the lattice and its positive rank n gives a basis with every unsquared product of paired basis and dual-basis norms bounded by Cε n^(16+ε).
- `sharp_polylog_seysen`: for each fixed 0 < β ≤ 1/10, the exact family with polynomial exponent 16+4β and logarithmic exponent 2+2/β.

The unit reverse-Minkowski estimate is proved, not assumed. It comes from the [audited pinned source port](vendor/anthropic-lrr-gaussian/SOURCE.md) of the existing Letwin–Reis–Rothvoss formalization, with the original license and notice retained. This is an existence result. It does not assert a polynomial-time algorithm, optimality of the exponent, or an exact exponent of 16.

From `formalization/`:

```sh
lake build +KiwiLean.R189.SeysenFromLRR:olean
lake env lean -DwarningAsError=true --error=hasSorry checks/R189SharpSeysen.lean
```

Both bounds and the reverse-Minkowski input use only `propext`, `Classical.choice`, and `Quot.sound`. The donor modules are not added to the default build, and the repository's Lean and Mathlib pins are unchanged.
