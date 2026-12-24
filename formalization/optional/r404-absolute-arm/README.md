# The critical one-arm normalization of the R404 size and shape laws

The [joint theorem](KiwiLean/R404/RankedFromCriticalArms.lean) uses the [rank-16 proof](../r398/README.md) to supply a positive one-arm prefactor and power saving on the same triangular-lattice product space for both the cluster-size and shape conclusions. Both optional adapters and the two rank-16 bridge modules passed strict compilation and kernel replay.

The result is **conditional**. `KiwiLean.R404.Triangular.Shape.ranked_from_critical_arms` still takes three mathematical inputs, in addition to the parameter and positivity conditions.

1. `Clock.Sharp` for the one-site alternating four-arm probability in disks.
2. [`Switch.AnnularTests`](../../KiwiLean/R404/SwitchAnnuli.lean) for the balanced four-arm and asymmetric six-arm events. For each event, at some fixed integer ratio L ≥ 2 and all sufficiently large s, the probability of crossing the annulus from s to Ls is at most (2L)⁻ᵉ. The respective exponents are 9/8 and 5/2. The two ratios may differ.
3. `DiskThreshold.Published98` for the GPS trajectory law.

The alternative theorem `ranked_from_static_anchor` replaces item 3 by
[`StaticAnchor`](../../KiwiLean/R404/StaticAnchor.lean). It requires a sequence of
biases on the integer meshes with scaled bias tending to one strictly negative
number, weak convergence of the one-time quad-state laws along that sequence,
and a sequence of dilations of the limiting law with a color-invariant weak
limit. These conditions are explicit assumptions. The two routes give the
same `JointConclusion`.

[Negative dilations](../../KiwiLean/R404/Dec23NegativeAnchorSqueeze.lean) and
[color exchange](../../KiwiLean/R404/Dec23MovingOppositeStates.lean) supply
all nonzero tilts. [ZeroAnchor](../../KiwiLean/R404/ZeroAnchor.lean) passes
color exchange through a second weak limit by choosing a diagonal sequence
of actual meshes. The monotone coupling between opposite tilts then
squeezes every path of scaled bias approaching zero.

[SwitchPrices](../../KiwiLean/R404/SwitchPrices.lean) proves that the two annulus tests follow from the moving-radius part of the older literature input. For four arms starting at a small radius, [four disjoint wires](../../KiwiLean/R404/HexWires.lean) and [local recoloring](../../KiwiLean/R404/SwitchMicro.lean) move the starts to consecutive neighbors. [Color switching](../../KiwiLean/R404/SwitchComparison.lean) then bounds these events by the single-site alternating probability. This removes the separate fixed-radius input.

The [gate lower bound](../../KiwiLean/R404/GateFromCriticalArms.lean) now follows from the critical hypotheses and the one-arm estimate. Block resampling supplies a lower bound for the square crossing derivative, which extends the small-bias bound up to the first failed square.

The [older adapter](KiwiLean/R404/Dec24RankedWithProvedOneArm.lean) retains its original, longer hypothesis list. It is outside this replay.

## Optional reconstruction

From `formalization/`, with the pinned Lean and Mathlib dependencies and the Mathlib cache for R398 and TauCeti installed, run

```bash
bash replays/check-r404-one-arm.sh
```

The [script](../../replays/check-r404-one-arm.sh) prepares [Schoenflies](../r404-schoenflies/README.md), checks the TauCeti source manifest and all 152 source hashes against the [pinned provider](../r400/source-manifest.json), then builds the required targets. The default TauCeti cache is `.lake/kiwi-tau`. Use a fresh empty `TAU_STAGE` for a cold rebuild. Each optional module is compiled with warnings and placeholders treated as errors and replayed with `leanchecker`. The external trees stay out of version control.
