# S0256 formalization scope

Status: ✅ full ranked closure: global Elsner bound, bounded-set form, explicit sharpness family, and optimal exponent in every dimension.

## Checked statements

`KiwiLean/S0256/MatrixNorm.lean` proves Euclidean-column Hadamard, column and real-eigenvalue operator-norm bounds, and norm one for nonempty diagonal sign matrices.

`KiwiLean/S0256/SignAverage.lean` proves a general independent-profile weighted determinant identity, exact uniform and biased `Fin 2` sign averages, and the minimum-profile-probability determinant estimate. Clearing denominators and taking `sₖ = a + (r-a)/(k+1)` gives the exact bound `(r-a)^card ι ≤ det (rI - diagonal S * A)` for `0 ≤ a < r`.

`KiwiLean/S0256/Eigenvalue.lean` defines real eigenvalues by nonzero real kernel vectors, proves their equivalence with characteristic-polynomial roots, and derives strict characteristic positivity from eigenvalue bounds using the monic-polynomial eventual-sign theorem.

`KiwiLean/S0256/Radius.lean` defines `signRealRadius A` as the supremum of zero and all absolute real eigenvalues of all diagonally signed matrices. The set is finite and nonempty, so the supremum is attained. The development proves nonnegativity, the operator-norm bound, every-eigenvalue lower bounds, positive-radius sign normalization, and the radius-specialized determinant estimate.

`KiwiLean/S0256/Orthonormal.lean` proves Hadamard’s inequality in an arbitrary orthonormal basis, determinant invariance under that basis change, and extension of a unit vector to a basis whose zeroth vector is the given vector.

`KiwiLean/S0256/Perron.lean` proves a general weighted-maximum-coordinate Perron bound: if a nonnegative matrix has a positive eigenvector with eigenvalue `r`, every signed real eigenvalue has absolute value at most `r`. Together with the unsigned eigenvalue lower bound, `signRealRadius_eq_of_nonneg_of_pos_eigenvector` computes the sign-real radius exactly from any such positive eigenvector.

`KiwiLean/S0256/Elsner.lean` assembles the attaining signed eigenvector, the small first column, and the remaining column norms. For every `n` and every pair of real `Fin (n+1)` square matrices, `elsner_abs_radius_bound_succ` proves the complete global inequality

```text
|signRealRadius A - signRealRadius B| ≤
  (‖A‖ + ‖B‖) ^ (1 - 1 / (n+1 : ℝ)) * ‖A-B‖ ^ (1 / (n+1 : ℝ)).
```

This includes dimension one, where the first exponent is zero. `elsner_bounded_set_bound_succ` gives the uniform bounded-set form with explicit factor `(2*R)^(1-1/(n+1))` whenever both operator norms are at most `R`.

`KiwiLean/S0256/Sharpness.lean` defines the literal family `elsnerFamily n ε = I + J + εE_{n1}` on `Fin (n+1)`, with `J` the superdiagonal shift. For `ε > 0`, the positive vector `v i = (familyT n ε)^i.val`, where `familyT n ε = ε^(1/(n+1))`, proves the Perron root and `signRealRadius_elsnerFamily` gives radius `1 + familyT n ε`. The reducible base is handled separately by upper-triangular characteristic polynomials, yielding `signRealRadius_base = 1`. The corner projection computation proves `‖elsnerFamily n ε - elsnerFamily n 0‖ = |ε|`, and the shift projection gives the uniform family norm bound needed on `0 < ε ≤ 1`.

For every `α > 1/(n+1)`, `exists_familyT_counterexample` chooses an explicit `ε = (1/(K+1))^(1/(α-1/(n+1)))` to defeat any constant-factor improved bound. `elsnerFamily_no_improved_norm_factor` transfers this to the literal norm factor, and `elsner_exponent_optimal` proves that no global two-matrix inequality with exponent `α` holds. `s0256_ranked_closure` packages this optimality theorem together with `elsner_abs_radius_bound_succ`.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0256.sh
```

The script builds the pinned mathlib dependencies, checks source hashes, compiles all eight local modules from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints forty-two axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Ranked scope result

All ranked obligations are closed. The global inequality includes every positive dimension and the dimension-one convention; the explicit family proves that no larger Hölder exponent works in any fixed dimension. No `sorry`, `admit`, custom axioms, or unapproved assumptions are used.
