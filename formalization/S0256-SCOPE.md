# S0256 formalization scope

Status: 🟡 verified partial infrastructure, not a closure of the complete ranked row.

## Checked statements

`KiwiLean/S0256/MatrixNorm.lean` uses the Euclidean operator norm on real square matrices and proves:

- `abs_det_le_prod_norm_euclideanCol`: Hadamard’s determinant inequality, with the absolute determinant bounded by the product of the Euclidean column norms. The proof uses mathlib’s oriented volume-form bound and the standard Euclidean orthonormal basis.
- `euclideanCol_eq_toEuclideanCLM_basisVector` and `norm_euclideanCol_le`: every Euclidean column has norm at most the matrix operator norm.
- `norm_diagonal_eq_one_of_sign`: a diagonal matrix with entries `±1` has operator norm one on a nonempty index type.
- `abs_eigenvalue_le_norm`: a real eigenvalue with a unit eigenvector is bounded in absolute value by the operator norm.

These are supporting lemmas for the ranked global Elsner estimate; they do not themselves define the sign-real spectral radius or prove that estimate.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0256.sh
```

The script builds the two required pinned mathlib modules, checks source hashes, compiles `MatrixNorm.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints all five axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

Still unformalized are the sign-real spectral radius itself, the determinant lower bound `det (rI - SA) ≥ (r-a)^n` for `r > a`, assembly of the global two-matrix Hölder estimate with exponent `1/n`, the bounded-set formulation, and the explicit sharpness family. The n=1 convention and optimal-exponent claim also remain outside the checked scope.
