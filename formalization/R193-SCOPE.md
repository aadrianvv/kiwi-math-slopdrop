# R193: discrete slicing scope

The [upper theorem](KiwiLean/R193SlicingUpper.lean) covers arbitrary full-rank lattices, all volumes, and every codimension (1\le j<n). It returns an actual lattice-spanned section of dimension (n-j), and proves the original counting factor with (T=n(\operatorname{vol}(K)/\operatorname{covol}(L))^{1/n}).

Two classical geometric results are explicit theorem premises: the reverse volume-product bound for the original body and the equal-volume midpoint-difference case of Brunn–Minkowski for the relevant section measures. The proof does not assume covers, polar minima estimates, or a separately chosen volume chain. It checks those parts and applies them to the same section. Neither external inequality is yet supplied by a checked dependency in this project.

The [crosspolytope lower theorem](KiwiLean/R193DiscreteSlicingLower.lean) is checked separately, without the two upper-bound premises.

From `formalization/`, with its existing pinned dependencies:

```sh
lake build +KiwiLean.R193SlicingUpper +KiwiLean.R193DiscreteSlicingLower
```

The two endpoints were imported and checked with warnings promoted to errors; both use only the standard Lean axioms. The upper endpoint still has the two mathematical hypotheses above.
