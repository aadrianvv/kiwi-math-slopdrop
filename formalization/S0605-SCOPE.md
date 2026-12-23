# S0605 formalization scope

Status: ✅ full ranked closure. The complete stationary, jointly ergodic, simple, disjoint, intensity-one pair and the literal closed-segment no-perfect-matching claim are proved. No independent-Poisson or general-position claim is made.

## Final ranked theorem

`KiwiLean/S0605/Closure.lean` proves `s0605_ranked_closure` for the explicit `JointProcess` on the probability space `Phase = AddCircle 6 × AddCircle 6` with normalized product Haar measure `phaseMeasure`. The theorem packages:

- `measurePreserving_phaseShift`: every real translation preserves the phase probability measure.
- `jointProcess_shift`: the process is exactly equivariant, with both colors translated by the same vector.
- `jointProcess_ergodic_event`: every measurable event invariant under all real phase shifts is almost empty or almost universal. This uses mathlib's ergodicity of the regular action of a group on itself, with exact equivariance transferring the statement to the joint process.
- `jointProcess_disjoint`: the red and blue sets are disjoint at every phase.
- `jointProcess_intensity_one` and `jointProcess_largeRegion_intensity`: exact period-cell counts and the standard large-region intensity limit for both colors.
- `jointProcess_simple`: the lattice parametrization is injective; the process is represented by sets, without multiplicities.
- `no_planarRedMatching_jointProcess`: at every phase, every assignment of blue partners to all red points with pairwise disjoint **closed** segments is contradictory. No injectivity, surjectivity, locality, measurability, stationarity, or translation invariance of the proposed matching is assumed, so this is stronger than the ranked no-perfect-matching claim.

## Construction and deterministic obstruction

The manuscript's original construction is also checked in `Lattice.lean` and `Periodic.lean`: kernel computation proves 1,764 red residues and 2,016 candidate residues in the 210-period box and constructs an equal-cardinality blue selection.

For the final probability development, `Compact.lean` uses a smaller valid alternative construction:

```text
red  = 10ℤ²
blue = ((12ℤ² ∪ 15ℤ²) \ 10ℤ²).
```

Both have period 60 and exactly 36 residues per color in the half-open period box, so no blue subselection is needed. A general `a < k` screening lemma puts another red point in the open segment from zero to every candidate blue point. `Normalized.lean` divides coordinates by ten, giving period six, and proves the same no-matching obstruction for every common real translation.

## Intensity one

`Intensity.lean` defines the half-open cell `[0,6) × [0,6)` and its translates by `6ℤ²`. It proves:

- `volume_periodCell`: each cell has area 36.
- `periodTiling_cover` and `periodTilingCell_pairwise`: the translated cells cover the plane and are pairwise disjoint.
- `normalizedRed_intensity_one` and `normalizedBlue_intensity_one`: every cell in every translated period tiling contains exactly 36 points of each color.

`Large.lean` proves that the union of an `N × N` block of these cells is exactly the geometric square `[0,6N) × [0,6N)`, up to the common translation. `volume_largeSquare` computes its area as `36*N²`, and `ncard_inter_bigPeriodCell` proves that it contains exactly `36*N²` points of either color. Consequently `largeRegionDensity` is exactly one for every positive `N`, and `jointProcess_largeRegion_intensity` proves the large-region limit is one at every phase. This is an exact large-region intensity statement, not merely a periodic counting convention.

## Reproducible verification

From `formalization` run:

```bash
lake build KiwiLean.S0605.Closure
./replays/check-s0605.sh
```

The replay checks all eight source hashes and compiles `Lattice`, `Periodic`, `Compact`, `Normalized`, `Phase`, `Intensity`, `Large`, and `Closure` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`. It then prints 45 axiom reports, including `s0605_ranked_closure`. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`. The finite residue counts use `decide +kernel`, not `native_decide`.

## Outstanding ranked scope

None. The complete ranked row is closed. Independent Poisson processes, general-position variants, and other Holroyd questions are outside the ranked statement and are not claimed.
