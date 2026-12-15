# R193: discrete slicing scope

The [upper theorem](KiwiLean/R193SlicingUpper.lean) covers arbitrary full-rank lattices, all volumes, and every codimension $1\le j<n$. It returns an actual lattice-spanned section of dimension $n-j$, and proves the original counting factor with $T=n(\operatorname{vol}(K)/\operatorname{covol}(L))^{1/n}$.

The base upper theorem keeps two classical inputs explicit. The [linked upper theorem](KiwiLean/R193HoSupplier.lean) supplies the equal-volume midpoint-difference case of Brunn–Minkowski, leaving only the reverse volume-product bound for the original body as a separate premise. The proof checks the covers, polar minima estimates, and volume chain, and applies them to the same section.

The Brunn–Minkowski supplier adapts [Jonathan Ho’s Lean proof](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f) to the existing Kiwi pins. The [Apache-2.0 license](KiwiLean/ThirdParty/HoBrunnMinkowski/LICENSE) and [source and change notices](KiwiLean/ThirdParty/HoBrunnMinkowski/NOTICE) are bundled alongside the port.

The [crosspolytope lower theorem](KiwiLean/R193DiscreteSlicingLower.lean) is checked separately, without the two upper-bound premises.

From `formalization/`, with its existing pinned dependencies:

```sh
lake build +KiwiLean.R193HoSupplier +KiwiLean.R193DiscreteSlicingLower
```

The endpoints use only the standard Lean axioms. The linked upper endpoint is not yet a full formalization: its reverse volume-product hypothesis is still explicit.
