# R189: the original polynomial Seysen bound

[The Lean entry point](KiwiLean/R189/CoarsePolynomialSeysen.lean) proves the original [coarse theorem](../results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/PROOF.md): there is one absolute constant (C>0) such that every positive-rank Euclidean lattice has an integral basis whose norm products with its actual reciprocal basis are at most (Cn^{1441}) at every index.

The proof constructs the stable factors in arbitrary finite rank, verifies the starting Gaussian bounds in each scaled factor, splices the ordered Gram–Schmidt lengths, and applies the determinant-one integer shear to the actual lattice basis. It uses no reverse-Minkowski premise for this coarse bound.

This does **not** formalize the sharper [small-peels bound](../results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/SMALL-PEELS.md) highlighted in the ranking, nor does it give an efficient algorithm.

From `formalization/`:

```sh
lake build +KiwiLean.R189.CoarsePolynomialSeysen
lake env lean --stdin <<'LEAN'
import KiwiLean.R189.CoarsePolynomialSeysen
#print axioms KiwiLean.R189.CoarsePolynomialSeysen.polynomial_seysen_bound
LEAN
```

The endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`.
