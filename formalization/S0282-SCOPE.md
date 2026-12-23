# S0282 formalization scope

Status: 🟡 verified progression geometry, not a closure of the complete ranked row.

## Checked statements

`KiwiLean/S0282/Geometry.lean` works in an arbitrary real inner-product space.

- `constant_of_sphere_threeAP` proves that if `x`, `u`, and `z` have the same squared norm and `x+z = 2 • u`, then `x=u` and `u=z`. Thus a round sphere contains no nonconstant three-term arithmetic progression.
- `two_norm_step_sq_le_four_width` proves that whenever `u-h`, `u`, and `u+h` lie in a shell defined by `|‖x‖²-C| ≤ w`, the step satisfies `2‖h‖² ≤ 4w`. This is the exact parallelogram obstruction used for the manuscript’s thin shell.

The proofs use mathlib’s parallelogram law directly and make no finite-dimensional or coordinate assumptions.

`KiwiLean/S0282/Embedding.lean` formalizes the deterministic no-carry integer conversion. For base `8m+1`, it defines `embed m x = ∑ j, x j * (8m+1)^j` and shifted natural digits `x j + 4m`. On the full box `|x j| ≤ 4m`, it proves the shifted-digit `ofDigits` formula, the digit bound `x j + 4m < 8m+1`, and injectivity of `embed` using `Nat.ofDigits_inj_of_len_eq`. It also proves additivity, compatibility with doubling, reflection of a three-term equation when both sides remain in the box, and preservation in the forward direction.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0282.sh
```

The script checks source hashes, compiles `Geometry.lean` and `Embedding.lean` from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints eleven axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

The lattice-sphere construction, sign-symmetry variance estimate, random syndrome matrix and kernel condition, weighted same-cell selection, thin-sumset asymptotics, and weighted pair-mass limit are not formalized. The checked geometry and embedding lemmas do not themselves construct the required sets `A` and `S`, prove their cardinalities, or establish any fixed-`ε`/`δ` counterexample. No full ranked closure is claimed.
