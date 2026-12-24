# Top 50 Lean work on work-research

The branch retains the earlier research drafts, the reviewed catalog at `62732ccf8`, and all 46 Dot tips in [the snapshot](tips.tsv). The ranking and verification badges are unchanged. The results below are intermediate theorems.

## Advances since integration

Run `bash formalization/replays/check-top50-progress.sh` from the repository root to reproduce these checks. The [script](../../replays/check-top50-progress.sh) also accepts individual IDs such as `R411`. It builds the selected modules, treats warnings and admitted proofs as errors during re-elaboration, and replays the selected declarations with the kernel.

* **7 · Stauffer percolation.** [NarrowStep](../../KiwiLean/R404/NarrowStep.lean) reduces the finite Bernoulli RSW statement to one fixed-threshold estimate for the minority colour. [ThreeProjection](../../KiwiLean/R404/ThreeProjection.lean) proves a deterministic two-scale excursion dichotomy for the three coordinate projections. [TiltedBound](../../KiwiLean/R404/TiltedBound.lean) combines disjoint occurrence with closed crossing barriers. It proves that two projected spans differ by a fixed fraction of the scale with uniformly positive probability under the easy-crossing threshold. Converting this to the required hard rectangle and applying it to the ranked statement remain open.
* **34 · Higher rigidity.** [BasedPencil](../../KiwiLean/P26a/BasedPencil.lean) constructs the pencil in coordinates. [Prolongation](../../KiwiLean/P26a/Prolongation.lean) derives the prolongation identities from low-degree relations and pairings. [GenericDirections](../../KiwiLean/P26a/GenericDirections.lean) supplies the commuting derivatives on the rational function field. [ExtendDirections](../../KiwiLean/P26a/ExtendDirections.lean) transfers them to a splitting field. Realizing the inputs for the ranked simplicial complexes remains open.
* **41 · Karlin.** [FirstTestTheorem](../../KiwiLean/R411/FirstTestTheorem.lean) proves (17) by exhibiting a smooth admissible function for every 1 ≤ k ≤ n−2. For the single filter X, the [energy identity](../../KiwiLean/R411/FilterEnergy.lean) gives E′ = −X² − (X⁽ⁿ⁾)². The second filter satisfies F′ = z(F−X). Completing squares controls both required norms. The [four-knot construction](../../R411-FOUR-KNOT.md) separately covers all 55 indicated low-order pairs. [FractionalTest](../../KiwiLean/R411/FractionalTest.lean) constructs the smooth second test and proves its derivative lower bound. The two uniform norm bounds for this test and the remaining comparisons are still needed.

## Initial snapshot replay

Use the pinned Lean 4.35.0 toolchain. From the repository root, with the project dependencies and Mathlib cache available, run

```sh
bash formalization/replays/check-work-research.sh
```

The [script](../../replays/check-work-research.sh) builds the dependency closure, elaborates the 12 selected modules again with warnings and `sorry` treated as errors, and runs `leanchecker` on those modules. The printed axiom reports cover the named endpoints. A successful focused replay does not certify every imported checkpoint.

| Rank | Source | Progress and remaining step |
| --- | --- | --- |
| 7 · R404 | [NarrowAspectRSW](../../KiwiLean/R404/NarrowAspectRSW.lean) | Reduces the two crossing bounds to one rounded 16∶15 estimate using square overlaps. The narrow estimate and the concrete lattice hypotheses are still required. |
| 12 · R007 | [UniformDurfeeLimit](../../KiwiLean/R007/UniformDurfeeLimit.lean) | Proves the local Gaussian limit and L¹ convergence of the rescaled cell density for the Durfee side of a uniform partition of size n. [Exact conditioning](../../KiwiLean/R007/ExactSizeSideLaw.lean) joins the [profile calculation](../../KiwiLean/R007/ConditionedSideProfile.lean) to the original integer-size law. The [normalizer](../../KiwiLean/R007/NormalizerFormula.lean) now rewrites the integrand once. |
| 12 · R007 | [MovingCapIntegrals](../../KiwiLean/R007/MovingCapIntegrals.lean) | Transfers convergence to moving bounded tests and normalized moving likelihoods under domination. The joint persistence estimates for graphical partitions and dominance remain open. |
| 23 · R033 | [DyadicEndpointTransfer](../../KiwiLean/R033/DyadicEndpointTransfer.lean) | Combines dyadic sign blocks and middle coefficients in a pathwise Kac error bound. Joint sampling and probabilistic error estimates remain. |
| 33 · S0047 | [DirectBand](../../KiwiLean/S0047/DirectBand.lean) | Proves the integer allocation and regularity tests in the eight-column case. The signed representation step remains. |
| 34 · R419 / P26a | [ProjectedScalar](../../KiwiLean/P26a/ProjectedScalar.lean) | Proves the projected derivative identities and scalar action on the moving subspace under the specified prolongation and spectral hypotheses. |
| 41 · R411 | [SplineEnvelope](../../KiwiLean/R411/SplineEnvelope.lean), [HalfLineKernel](../../KiwiLean/R411/HalfLineKernel.lean) | Replays Dot’s low-order spline witnesses, envelope comparisons and finite trigonometric kernel. The general Karlin endpoint remains open. |
| 46 · R418 | [RealResidualAddresses](../../KiwiLean/R418/RealResidualAddresses.lean) | Recovered the 168-module source tree from Dot’s hash-checked archive. Its structural reduction remains separate from the focused replay. |

## Integration details

* [Alternative versions](alternatives.tsv) lists competing blobs by path, with one branch per distinct alternative. Look up its commit in [tips.tsv](tips.tsv) and use `git show COMMIT:PATH` from the repository root to read the original. The table records the merge selection before subsequent proof fixes. All Dot commits remain reachable through merge parents.
* The R398 and R404 refactors follow the record-geometry snapshot when shared code differs. Other lines supply the one-arm, shape and ordinary-state work. The original source for `Dec23GPSNativeFiniteReadout` was absent from the tips. The [two dependent drafts](historical/KiwiLean/R404) are preserved outside the active module tree. Five other R404 sources were recovered from the [native reduction](../dec23/R404-native-prior-reduction.md) and [tail estimates](../dec23/R404-true-core-tail-and-animals.md) using the recorded source digests.
* The finite and Gaussian R007 lines take precedence over overlapping draft versions. Further draft sources remain available. Historical material from completed problems, including R412, is kept [separately](historical). The reviewed source manifests for R412, S0002, S0004, S0006, S0007 and S0012 still match.
* S0047 combines the twist and degree-twelve branches. The [certificate generator](../../optional/s0047-split-square/finite-cyclic-bases/emit-signed-replay.py) reproduced all 40 saved modules byte for byte and supplied the other 246. Full replay also requires the [optional representation theory inputs](../../optional/s0047-split-square/SCOPE.md). Regeneration alone proves no certificate.
* The [R418 archive](../dec23/R418-real-anchors-reduced-cores-c747c1b63bed.md) matched all 17 loose sources and supplied 151 more. Its original replay evidence remains in the archive.
