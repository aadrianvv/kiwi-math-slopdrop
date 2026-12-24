# Checked: the complementary-chain sum is a genuine mixed volume

Strict local verification, 23 December 2026 UTC. This closes the finite geometric normalization in the planar convex-position argument. It does **not** by itself prove the global ellipse maximum or its equality case, nor assert a new Alexandrov–Fenchel theorem.

For m sorted interior knots between two fixed endpoints and nonnegative concave ceilings U,V, let K and L be the actual upper and lower height-chain polytopes. Write Q_i for the unit coordinate square in the two matching factors of the genuine Euclidean product and K|S for the natural restricted chain polytope. The proved identity is

`(2m)! · V((K × L)[m], Q₁, …, Qₘ) = m! · Σ_S vol(K|S) vol(L|Sᶜ).`

Here V is the normalized, repeated-difference mixed volume of Lebesgue volume. The product, all coordinate projections, and all lower-dimensional volumes are actual geometric objects. No full-dimensionality, smoothness, or unrelated input law is assumed. The finite identity also covers m = 0.

The one-axis extrusion formula gives the true multivariate box-volume polynomial. Polarizing the coordinate squares enforces disjointness; the m-fold diagonal difference annihilates all lower-degree terms and leaves only complementary subsets. The ordered-subset identification gives the claimed intrinsic chain volumes.

## Kernel receipts

Lean `leanprover/lean4:v4.35.0`, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All files below finished with exit 0 under `lean -j1 -DwarningAsError=true --error=hasSorry`. Each named declaration printed exactly `[propext, Classical.choice, Quot.sound]`. The source and built-object fingerprints distinguish this strict run from earlier drafts. Build artifacts are not needed to replay and are not shipped.

- [`KiwiLean/S0004/OrderedSubset.lean`](../../KiwiLean/S0004/OrderedSubset.lean) — `selectedChain_eq_image`.
  - source `1b7b39595237c983a7ca50d4d4d56de58ce6614956023bd543017700019b4824`
  - strict object `3262610a8db13d3ceb4088c76fe594edf03c20b9e966fcd29997949888f2274e`
- [`KiwiLean/S0004/SubsetVolume.lean`](../../KiwiLean/S0004/SubsetVolume.lean) — `projectionMass_polygonal`.
  - source `1e2136514fab52ca862eea60dd66d35be356674e1534d3995d106b8b236f34f5`
  - strict object `360881e32003acc547131f205f1b60854e1ae15135e3059ebed474025df9f74a` at 01:29:43 UTC
- [`KiwiLean/S0004/ConvexChainBody.lean`](../../KiwiLean/S0004/ConvexChainBody.lean) — `volume_polygonalBody`, `polygonalBody_add`, `polygonalBody_smul_pos`.
  - source `6843d5799f6d72bd575e801549f770372cd6c28a4f667a0c8684f46900e346e0`
  - strict object `77af85510eb3dd920949d07da14296500846c73f44e0a1b2d71bd082a5a61ed6` at 01:29:47 UTC
- [`optional/s0004-ellipse-bridge/S0004BoxAxis.lean`](../../optional/s0004-ellipse-bridge/S0004BoxAxis.lean) — `projectionMass_segment_insert`, `projectionMass_segment_outside`.
  - source `149a1c0c5361cd8ebcf9243021d823a910f65ff825cb524f5612b3c6732ad683`
  - strict object `8416046df53ce2a114d8b3600046fde29696d51343cea69622fa623765068668` at 01:39:48 UTC
- [`optional/s0004-ellipse-bridge/S0004BoxPolynomial.lean`](../../optional/s0004-ellipse-bridge/S0004BoxPolynomial.lean) — `product_box_polynomial`.
  - source `6d7a18eb1826a20a5508bf517b3fef1ee7317773a2edf44494655303fbc0b053`
  - strict object `ee6a3fad00fab85cb13e6ff1cdabf7791222ab709273c6282b5e9a8a9db6c9e0` at 01:40:39 UTC
- [`optional/s0004-ellipse-bridge/S0004DoubleBody.lean`](../../optional/s0004-ellipse-bridge/S0004DoubleBody.lean) — `bodyVolume_doubleBody`, `doubleBody_addBox`.
  - source `dc6c3f0fa5b415bb3df909746ae4b365a674c880dc92164d3c446cbec3d59efd`
  - strict object `670b58997569e9b7172c460a7f9682122b0bb1a25f1b85ad24879080eeaa136b` at 01:41:37 UTC
- [`optional/s0004-ellipse-bridge/S0004SquarePolarization.lean`](../../optional/s0004-ellipse-bridge/S0004SquarePolarization.lean) — `squareDifferences_assignments`, `diagonalDifferences_assignments`.
  - source `a31f6b8f47c827a938602dcda27dad0be2bf84ff8e57f943b966978964916f45`
  - strict object `9e4cfc07a1f3689e64a7b6a55a883984a632b002af7e79fd85b5ed7d3edb22a0` at 01:39:51 UTC
- [`optional/s0004-ellipse-bridge/S0004PolarizedProduct.lean`](../../optional/s0004-ellipse-bridge/S0004PolarizedProduct.lean) — `chain_assignments_as_actual_mixedVolume`, `mixedVolume_polygonal_product`, `mixedVolume_product_squares`.
  - source `10ddb6650c954756f56fc6d7ecdd6136f45448f559bb1ee200cb612fa848e2d9`
  - strict object `d16c561678fa9757813d3ebee02956fb0d01a7fcb06ce007d322602d87cd456e` at 01:41:55 UTC

## Pinned external dependency and replay

The segment-extrusion input is Julius Chandler/XTT’s Apache-2.0 [AFEquality](https://github.com/xttglobal/alexandrov-fenchel-equality/tree/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5) at the displayed commit. Retain the upstream copyright, notices, and license in any local source checkout. This checkpoint does not redistribute the upstream source. The isolated dependency closure consists of exactly four upstream modules; the general AF inequality is not a dependency of this endpoint.

- `AFEquality.Support`, `AFEquality.Geometry`, and `AFEquality.MixedVolume` are unchanged in the 4.35 run.
- In `AFEquality.Extrusion`, the two terminal simplifications of `split_axis` were replaced by explicit unit-coordinate rewrites. This is a proof port, not a change to the statement. In the first branch use `rw [PiLp.single_eq_same, mul_one]`; in the second use `rw [PiLp.single_eq_of_ne (p := 2) (Fin.succAbove_ne i j), mul_zero]`. The checked source hashes are:

- `AFEquality.Support` — `9eebc28e114a7eb9dfd3b2f88314d54c7bd1f10b41274e2de4542288195ecbed`.
- `AFEquality.Geometry` — `12f276d5f57c51d3bdbabf9f35778c0dd8ccd4b3f518bb8bbab78471ff68626b`.
- `AFEquality.MixedVolume` — `3ce1e700e3e1c1327e0a6e89c4d4a0b6f3589a8a56d4977276e6b39360ec66af`.
- `AFEquality.Extrusion` — `e5ededcf6151492381a1bc8c07a3cf7135a64534e7c6a559915a2902ba670742`.

Compile the four XTT modules in that order. In the enclosing Kiwi checkout instantiate the pinned mathlib as usual, expose XTT’s `.olean` root and the optional bridge output directory on `LEAN_PATH`, and compile the following checked sources with the same strict flags. Normal Kiwi prerequisite modules, in topological order:

`KiwiLean.S0004.ClusterVolume → KiwiLean.S0004.GreenDeterminant → KiwiLean.S0004.MinkowskiChains → KiwiLean.S0004.ChainGeometry → KiwiLean.S0004.GreenChains → KiwiLean.S0004.Projection → KiwiLean.S0004.OrderedSubset → KiwiLean.S0004.SubsetVolume → KiwiLean.S0004.ConvexChainBody → KiwiLean.S0004.SquareCoefficient`.

Optional sources (ending in the normalized mixed-volume identity):

`S0004BoxAxis → S0004BoxPolynomial → S0004DoubleBody; S0004SquarePolarization; S0004PolarizedProduct`.

A Lean source (not its Markdown rendering) is included in this branch for every original Kiwi module in the receipt. Ordinary AF and strict marginalization remain separate from this finite geometry check.
