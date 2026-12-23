# S0282 formalization scope

Status: 🟡 verified progression geometry, not a closure of the complete ranked row.

## Checked statements

`KiwiLean/S0282/Geometry.lean` works in an arbitrary real inner-product space.

- `constant_of_sphere_threeAP` proves that if `x`, `u`, and `z` have the same squared norm and `x+z = 2 • u`, then `x=u` and `u=z`. Thus a round sphere contains no nonconstant three-term arithmetic progression.
- `two_norm_step_sq_le_four_width` proves that whenever `u-h`, `u`, and `u+h` lie in a shell defined by `|‖x‖²-C| ≤ w`, the step satisfies `2‖h‖² ≤ 4w`. This is the exact parallelogram obstruction used for the manuscript’s thin shell.

The proofs use mathlib’s parallelogram law directly and make no finite-dimensional or coordinate assumptions.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0282.sh
```

The script checks the source hash, compiles from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints both axiom reports.

## Outstanding ranked scope

The lattice-sphere construction, sign-symmetry variance estimate, random syndrome matrix and kernel condition, weighted same-cell selection, no-carry integer embedding, thin-sumset asymptotics, and weighted pair-mass limit are not formalized. In particular, these geometry lemmas do not construct the required sets `A` and `S`, prove their cardinalities, or establish any fixed-`ε`/`δ` counterexample. No full ranked closure is claimed.
