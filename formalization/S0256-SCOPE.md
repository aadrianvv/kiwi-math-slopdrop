# S0256 formalization scope

Status: 🟡 verified central determinant estimate, not a closure of the complete ranked row.

## Checked statements

`KiwiLean/S0256/MatrixNorm.lean` uses the Euclidean operator norm on real square matrices and proves Euclidean-column Hadamard, column and real-eigenvalue operator-norm bounds, and norm one for nonempty diagonal sign matrices.

`KiwiLean/S0256/SignAverage.lean` proves a general weighted determinant identity for independent finite row profiles. Specializing to `Fin 2` signs gives exact uniform and biased sign averages. If every normalized signed determinant is positive at scale `s`, the minimum-profile-probability argument proves

```text
(1 - s / r) ^ card ι ≤ det (1 - diagonal S * (r⁻¹ • A))
```

for `0 < s ≤ r`. Clearing denominators gives `(r-s)^card ι ≤ det (rI - diagonal S * A)`. The sequence `sₖ = a + (r-a)/(k+1)` then removes the auxiliary scale and proves the exact limit bound `(r-a)^card ι ≤ det (rI - diagonal S * A)` for `0 ≤ a < r`.

`KiwiLean/S0256/Eigenvalue.lean` defines real eigenvalues by a nonzero real kernel vector and proves their equivalence with characteristic-polynomial roots. Mathlib’s monic-polynomial eventual-sign theorem turns a bound on every real eigenvalue into strict characteristic-polynomial positivity. The final checked theorem `det_sub_diagonal_mul_lower_bound_of_eigenvalues` therefore proves the exact central determinant estimate from the single hypothesis that every signed real eigenvalue `λ` satisfies `|λ| ≤ a`.

These are substantial supporting results for the ranked global Elsner estimate; they do not yet define the sign-real spectral radius or prove the two-matrix Hölder inequality.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0256.sh
```

The script builds the pinned mathlib dependencies, checks source hashes, compiles all three local modules from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints fifteen axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

Still unformalized are the sign-real spectral radius as a supremum, its nonnegativity and operator-norm bound, selection of a signed eigenvector at the radius, the first-column/Hadamard assembly of the global two-matrix Hölder estimate with exponent `1/n`, the bounded-set formulation, the explicit sharpness family, and the `n=1` convention and optimal-exponent claim.
