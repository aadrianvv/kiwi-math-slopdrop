# S0605 formalization scope

Status: 🟡 verified deterministic obstructions, a compact equal-density periodic construction, and its stationary common-Haar-phase joint process, not a closure of the complete ranked row.

## Checked statements

`KiwiLean/S0605/Lattice.lean` defines integral points, the lattices `Lat k`, the candidate blue set `(6ℤ² ∪ 7ℤ²) \ 5ℤ²`, and their embedding into `ℝ × ℝ`.

For every `r ∈ 210ℤ²` and every candidate blue point `b`, `exists_red_screen` constructs a red point `q ∈ 5ℤ²` distinct from both `r` and `b` and lying in the open real segment from `r` to `b`. The proof writes `b-r = k • u` with `k = 6` or `k = 7` and takes `q = r + 5 • u`; no gcd or primitivity normalization is needed.

`no_planar_matching_of_candidate_subset` proves the deterministic closed-segment obstruction for **every** blue subset of the candidate set. Given any function assigning a blue partner to every red point of `5ℤ²`, pairwise disjointness of all closed matched segments is contradictory: the screening point lies on the segment from `r` and is also the left endpoint of its own matched segment. The theorem assumes no injectivity, surjectivity, locality, invariance, or stationarity of the assignment, so it also covers every perfect matching.

## Periodic construction and translation invariance

`KiwiLean/S0605/Periodic.lean` uses residue type `Fin 210 × Fin 210`. Kernel computation proves `redResidues.card = 1764` and `candidateResidues.card = 2016`; `exists_blueResidues` then constructs a blue residue subset of exactly the red cardinality. `PeriodicBlue B` is the union of the 210-periodic extensions of the selected residues, and `candidate_of_mem_periodicBlue` proves that every point in this extension remains a candidate.

The module defines `TranslatedRed z`, `TranslatedBlue z B`, and `PlanarRedMatching`. The main theorem `not_planarRedMatching_translatedPeriodicBlue` proves that for **every** common real translation `z`, every blue residue subset, and every real-valued assignment of blue partners to the translated red points, pairwise disjointness of all closed matched segments is impossible. The proof pulls the real assignment back to integer coordinates and applies the screening theorem. It assumes no injectivity, surjectivity, locality, measurability, stationarity, or translation invariance of the assignment, so it covers every perfect matching.

## Compact equal-density alternative

`KiwiLean/S0605/Compact.lean` formalizes a smaller alternative construction: `CompactRed = 10ℤ²` and `CompactBlue = ((12ℤ² ∪ 15ℤ²) \ 10ℤ²)`. Both have period 60. Kernel computation proves that each color has exactly 36 residues in the half-open 60-by-60 period box, so no blue subselection is necessary. After division by ten, the common period is six and each color has 36 points per 36-square-unit period cell.

The module proves a general screening lemma for red lattice `aℤ²` and a difference divisible by `k > a > 0`. Specializing to `a = 10` and `k = 12` or `15` shows that every compact candidate segment from zero contains another red point. A generic zero-screen theorem then proves `not_planarRedMatching_compactTranslated`: every common real translation of the compact periodic sets admits no real-valued red-to-blue assignment with pairwise disjoint closed segments.

## Normalized stationary joint process

`KiwiLean/S0605/Normalized.lean` divides all coordinates by ten. The resulting red and blue sets have period six, and `not_planarRedMatching_normalized` proves the closed-segment obstruction directly for every translation. The module also proves exact 6-periodicity, translation covariance, injective point representation, and red/blue disjointness.

`KiwiLean/S0605/Phase.lean` uses the common phase `AddCircle 6 × AddCircle 6` with representatives in `[0,6)`. Changing a representative changes the normalized sets only by a full period, so `normalizedRed_phaseShift` and `normalizedBlue_phaseShift` prove exact equivariance under every real translation. `circleProbability` is volume normalized to mass one on each circle, and `phaseMeasure` is its product probability measure. `measurePreserving_phaseShift` and `stationary_joint_process_event` prove invariance of every measurable joint-process event. The process-level results `jointProcess_shift`, `jointProcess_disjoint`, and `no_planarRedMatching_jointProcess` package the construction.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0605.sh
```

The script checks all five source hashes, compiles all five modules from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints the axiom reports for all checked theorems.

## Outstanding ranked scope

The normalized common-phase process is now stationary, simple by injective set representation, disjoint, and unmatchable at every phase. Joint ergodicity under the full translation action and the exact intensity-one calculation remain outside the checked scope. This is not marked as a full ranked closure.
