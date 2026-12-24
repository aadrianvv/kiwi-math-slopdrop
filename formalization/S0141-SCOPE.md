# S0141: Lassak's simplex-cycle inequality — full ranked closure

Status: ✅ the ranked ambient-dimension statement, its root form, and the maximum-area planar corollary are proved and strictly replayed.

The main theorems are [`KiwiLean.S0141.lassak_simplex_cycle_ambient`](KiwiLean/S0141/Ambient.lean) and [`KiwiLean.S0141.lassak_simplex_cycle_ambient_rpow`](KiwiLean/S0141/Ambient.lean). They check the full ranked statement of [S0141](../results/discrete-geometry-and-tilings/s0141-lassak-simplex-cycle/PROOF.md), including ambient dimension greater than the simplex dimension.

- `K = {x | N x ≤ 1}` is the unit ball of a gauge `N` on an arbitrary real inner product space `E`: `N 0 = 0`, `N x > 0` for `x ≠ 0`, positive homogeneity for nonnegative scalars, and convexity of the unit ball. No symmetry of `N` is assumed.
- `volumeE` is intrinsic `d`-volume, computed from the Gram determinant of the difference vectors. It is independent of ambient dimension and agrees with `simplexVolume` in coordinates.
- `M` is an arbitrary positive upper bound for all intrinsic volumes of simplices whose vertices lie in `K`. This is stronger than using only the ranked largest volume `M_d(K)`: whenever that largest volume exists, it is an admissible `M`. No existence theorem for a maximizer is hidden or assumed.
- Nondegeneracy is linear independence of the difference family. The powered conclusion is `(d+1)^(d+1) volumeE y / M ≤ (∑ i, N (edgeOf y i))^d`; `lassak_simplex_cycle_ambient_rpow` proves the literal root conclusion in the same arbitrary ambient space.
- `triangle_perimeter_ge_three_sqrt_three` in `Main.lean` takes an actual volume-maximizing nondegenerate triangle and proves `3√3 ≤ ∑ i, N (edgeOf y i)`.

`Volume.lean` proves the normalized cyclic-edge volume identity by a rank-one update and finishes with AM–GM. `Ambient.lean` transports the coordinate theorem along an isometry onto the span of the difference family and pulls back the gauge. The root theorem is then derived explicitly from the ambient powered theorem using positivity of every cyclic edge.

Not claimed: sharpness of the constant in dimension at least three, equality classification, or the Hamiltonian-cycle average for symmetric norms.

## Strict replay

From `formalization/` run:

```sh
./replays/check-s0141.sh
```

The script checks source hashes, builds the pinned dependencies, removes the local project olean path, and recompiles `Basic`, `Volume`, `Main`, and `Ambient` sequentially into an empty cold directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 12 axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. There is no `sorry`, `admit`, `native_decide`, or custom axiom in the S0141 sources.
