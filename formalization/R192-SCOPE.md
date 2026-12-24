# R192: sharp volume product for real Lp subspaces

[Original result](../results/discrete-geometry-and-tilings/r192-lp-subspaces-volume-product/PROOF.md).
The final Lean module is [LpVolumeComparison](KiwiLean/R192/LpVolumeComparison.lean).

- `lpSubspaceUnitBody_ge_coordinate` proves the sharp lower bound for the actual closed unit ball of any positive-dimensional real Mathlib Lp subspace in linear coordinates, for each real \(1<p<2\). It uses Lebesgue volume and the actual signed polar, and does not assume the underlying measure is finite.
- `lpSubspaceUnitBody_eq_benchmark_iff` characterizes equality exactly as invertible real linear images of the closed coordinate p-ball.

From `formalization/`, build the named module and audit the two endpoints:

```sh
lake build +KiwiLean.R192.LpVolumeComparison:olean
lake env lean -DwarningAsError=true --error=hasSorry --stdin <<'LEAN'
import KiwiLean.R192.LpVolumeComparison
#print axioms KiwiLean.R192.LpVolumeComparison.lpSubspaceUnitBody_ge_coordinate
#print axioms KiwiLean.R192.LpVolumeComparison.lpSubspaceUnitBody_eq_benchmark_iff
LEAN
```

Both endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.
The repository pins the toolchain and Mathlib revision. The separate literature review is not changed.
