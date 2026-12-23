# S0141: Lassak's simplex-cycle inequality

The Lean theorem [`KiwiLean.S0141.lassak_simplex_cycle_ambient`](KiwiLean/S0141/Ambient.lean)
checks the full ranked statement of [S0141](../results/discrete-geometry-and-tilings/s0141-lassak-simplex-cycle/PROOF.md),
including the claimed ambient-dimension freedom.

- `K = {x | N x ≤ 1}` is the unit ball of a gauge `N` on a real inner product space `E`: `N 0 = 0`,
  `N x > 0` for `x ≠ 0`, positive homogeneity `N (t • x) = t * N x` for `t ≥ 0`, and convexity of the
  unit ball. `E` is any real inner product space, so the ambient dimension is unrestricted; the
  simplex dimension `d` is positive and unrelated to `dim E`.
- `vol_d` is the intrinsic `d`-volume of a simplex, computed by `volumeE` from the Gram determinant
  of the difference vectors `v (succ c) - v 0`. This is the `d`-dimensional Euclidean volume of the
  simplex inside its own affine hull, so it needs no ambient dimension and agrees with
  `simplexVolume` (the determinant formula in coordinates) in the special case `E = ℝ^d`.
- `M` is an arbitrary real upper bound for the intrinsic volumes of all simplices whose vertices
  satisfy `N (z i) ≤ 1`, i.e. the ranked `M_d (K)` up to an explicit choice of bound. The conclusion
  is the sharper `M`-relative form
  `(d+1)^(d+1) vol(S)/M ≤ (∑ i, N (y_{i+1} - y_i))^d`.
- Nondegeneracy is the linear independence of the difference family
  `fun c : Fin d => y (succ c) - y 0`; it yields positivity of every cyclic edge gauge through
  `edgeOf_ne_zero_of_linearIndependent`.
- The root form `∑ i, ℓ i ≥ (d+1)^((d+1)/d) (vol(S)/M)^(1/d)` is
  [`lassak_simplex_cycle_rpow`](KiwiLean/S0141/Main.lean), and the planar corollary
  `3√3 ≤ ∑ i, ℓ i` for maximum-area triangles is `triangle_perimeter_ge_three_sqrt_three`.

The proof keeps the manuscript architecture. `Volume.lean` proves that normalizing the cyclic edges
`e_i = v_{i+1} - v_i` by their gauges multiplies the simplex volume by exactly `(∑ ℓ)/(∏ ℓ)`, via a
rank-one update of the difference matrix, and then AM–GM on `∏ ℓ ≤ ((∑ ℓ)/(d+1))^(d+1)` closes the
inequality. `Ambient.lean` transports the coordinate theorem along an isometry of
`EuclideanSpace ℝ (Fin d)` onto the span of the difference family and pulls the gauge back, which is
what removes the ambient-dimension restriction. No external computation, no assumed isoperimetric
input, and no symmetry of the gauge is used.

Not claimed: sharpness of the constant in dimension at least three, equality classification, and the
Hamiltonian-cycle average for symmetric norms, which the manuscript states but which is a separate
consequence.

## Replay

From `formalization/`, with its pinned Lean and Mathlib:

```sh
sh replays/check-s0141.sh
```

or manually:

```sh
lake build KiwiLean.S0141.Ambient
lake env lean -DwarningAsError=true --error=hasSorry KiwiLean/S0141/Basic.lean
lake env lean -DwarningAsError=true --error=hasSorry KiwiLean/S0141/Volume.lean
lake env lean -DwarningAsError=true --error=hasSorry KiwiLean/S0141/Main.lean
lake env lean -DwarningAsError=true --error=hasSorry KiwiLean/S0141/Ambient.lean
```

The theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
