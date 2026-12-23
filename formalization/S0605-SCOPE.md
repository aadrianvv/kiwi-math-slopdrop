# S0605 formalization scope

Status: 🟡 verified deterministic obstruction, not a closure of the complete ranked row.

## Checked statements

`KiwiLean/S0605/Lattice.lean` defines integral points, the lattices `Lat k`, the candidate blue set `(6ℤ² ∪ 7ℤ²) \ 5ℤ²`, and their embedding into `ℝ × ℝ`.

For every `r ∈ 210ℤ²` and every candidate blue point `b`, `exists_red_screen` constructs a red point `q ∈ 5ℤ²` distinct from both `r` and `b` and lying in the open real segment from `r` to `b`. The proof writes `b-r = k • u` with `k = 6` or `k = 7` and takes `q = r + 5 • u`; no gcd or primitivity normalization is needed.

`no_planar_matching_of_candidate_subset` proves the deterministic closed-segment obstruction for **every** blue subset of the candidate set. Given any function assigning a blue partner to every red point of `5ℤ²`, pairwise disjointness of all closed matched segments is contradictory: the screening point lies on the segment from `r` and is also the left endpoint of its own matched segment. The theorem assumes no injectivity, surjectivity, locality, invariance, or stationarity of the assignment, so it also covers every perfect matching.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0605.sh
```

The script checks the source hash, compiles the module from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints the axiom reports for all checked theorems.

## Outstanding ranked scope

The periodic residue counts `1764` and `2016`, selection of exactly `1764` candidate residues, normalization by five, and the common Haar-phase construction are not yet formalized. The stationary, simple, disjoint, jointly ergodic intensity-one point-process statement and its translation-invariant formulation therefore remain outside the checked scope. This is not marked as a full ranked closure.
