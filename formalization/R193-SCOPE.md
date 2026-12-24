# R193: discrete slicing in every codimension

The [upper theorem](KiwiLean/R193ReverseVolumeSupplier.lean) covers arbitrary full-rank real lattices, all body volumes, and every codimension `1 ≤ j < n` in dimension `n ≥ 2`. It returns an actual lattice-spanned section of dimension `n − j` and proves the original factor `(6 · 2^16 · T)^j`, where `T = n (vol(K)/covol(L))^(1/n)`. It requires no Brunn–Minkowski or reverse-volume premise beyond the stated geometric hypotheses on the centrally symmetric convex body.

The [crosspolytope lower theorem](KiwiLean/R193DiscreteSlicingLower.lean) proves the matching lower order `(n/(2e))^j` on the standard lattice. The [optimal-factor theorem](KiwiLean/R193OptimalFactor.lean) proves both inequalities for the same infimum over all admissible bodies and lattices: `(n/(2e))^j ≤ Dₙⱼ ≤ (6 · 2^16 · n)^j`. This does not determine the exact optimal constant.

The upper proof adapts [Jonathan Ho’s Lean proof](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f) for Brunn–Minkowski and [OpenAI’s Lean proof of the symplectic-ball embedding](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts) for the reverse volume product. The embedding at radius one is converted to the Euclidean polar volume estimate in [the symplectic volume bridge](KiwiLean/R193SymplecticVolume.lean). The [Ho notices](KiwiLean/ThirdParty/HoBrunnMinkowski/NOTICE) and [polar-product sources and notices](vendor/openai-polar-products/SOURCE.md) record both Apache-2.0 ports. The latter is an opt-in local Lake library; neither the dependency versions nor the default build target changed.

From `formalization/`:

```sh
lake build +KiwiLean.R193OptimalFactor
lake env lean --stdin <<'LEAN'
import KiwiLean.R193OptimalFactor
#print axioms KiwiLean.R193ReverseVolumeSupplier.lattice_slice
#print axioms KiwiLean.R193.discreteSlicingLowerBound_real
#print axioms KiwiLean.R193OptimalFactor.optimal_slicing_factor_bounds
LEAN
```

Both endpoints depend only on `propext`, `Classical.choice`, and `Quot.sound`.
