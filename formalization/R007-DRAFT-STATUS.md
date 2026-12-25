# R007 sources in progress: do not use for a Lean badge

This branch preserves work towards the original leading constants for graphical partitions, conjugate domination and two-partition comparability. It is not a proposed merge. Parts of this tree are still being elaborated; no end-to-end verification is claimed.

The strict starting point is [be109525](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/be109525b971ddadbb05359d5741b03a87f80aa3), with its recursive replay receipts under `formalization/audit/r007-gaussian/`. For accepted increments use the separately maintained `dot-lean-r007-numerator-dec25` branch, not this source snapshot.

## Resume in this order

1. Replay `KiwiLean.R007.RandomizedRawMarks`. This extends the two-end soft-wall limit from position stencils to arbitrary supported white-noise records and independent auxiliary randomness. Then check `PositiveRawCapObservables`.
2. Replay `PhysicalIntegerLedger`, `WholeQuadraturePrice`, `WholeThermalPrice`, `CanonicalGibbsCutCensus` and `LogarithmicTransferPrice`. The joint, signed integer estimate is staged in `OriginalGridProbability`; its last query is at m+1 although the discrete gap itself plateaus at m.
3. Replay `WholeSeamBill` and `LogarithmicSeamPrice` for the continuous Gaussian in every cell. Sum the actual, probability-weighted seam cost, rather than union-bounding all times.
4. For fixed caps, the physically marked entrance keeps the same exponential draw at every later temperature. The terminal Gaussian reserve is placed inside the sampler. Replay `FixedSeedGibbsSampler`, `ExactScaledExitCell` and `ActualExitStencilEnergy` before binding the microscopic and macroscopic observations to their actual cut probabilities.
5. The proof still needs the two-stage limit applied to the true retained original event, and the two-area result needs the marked low-array law. The analytical blueprints remain in `R007-ORDINARY-LEADING-COEFFICIENT.md` and `R007-MARKED-LOW-SLOPE-LAW.md`. A successful strict replay of any individual item above is not a full proof of the ranked entry.

Use the project's pinned Lean toolchain and Mathlib. Reject errors, warnings, `sorryAx` and unexpected axioms, and recheck all changed transitive imports. Do not copy stale native artifacts across differing source hashes.
