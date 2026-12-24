# The critical one-arm normalization of the R404 size and shape laws

The [joint theorem](KiwiLean/R404/RankedFromCriticalArms.lean) uses the [rank-16 proof](../r398/README.md) to supply a positive one-arm prefactor and power saving on the same triangular-lattice product space for both the cluster-size and shape conclusions. Both optional adapters and the two rank-16 bridge modules passed strict compilation and kernel replay.

The result is **conditional**. The weakest inputs so far suffice for
`KiwiLean.R404.Triangular.Shape.ranked_from_bounded_snapshot`.

1. For all sufficiently large disk radii R, the critical one-site alternating four-arm probability multiplied by R^(5/4) stays between two fixed positive constants. [ClockPowerOrder](../../KiwiLean/R404/ClockPowerOrder.lean) supplies the scale and translation estimates without requiring that this quantity converge.
2. On successive integer meshes, one sequence of one-time quad-state laws converges weakly, with the scaled biases converging to a strictly negative value.

The previous routes are retained. `KiwiLean.R404.Triangular.Shape.ranked_from_critical_arms` still takes two mathematical inputs, in addition to the parameter and positivity conditions.

1. `Clock.Sharp` for the one-site alternating four-arm probability in disks.
2. `DiskThreshold.Published98` for the GPS trajectory law.

The weaker spatial input in `ranked_from_negative_snapshot` replaces
item 2 by a single convergent sequence of one-time quad-state laws on
integer meshes. The sequence of scaled biases must converge to a
strictly negative number. [Guard stability](../../KiwiLean/R404/VariableArmStability.lean)
and the [uniform window](../../KiwiLean/R404/VariableArmWindow.lean) now
supply the self-dual zoom limit from the same critical estimates. The
older [static anchor](../../KiwiLean/R404/StaticAnchor.lean) interface
is also available. All routes have the same `JointConclusion`.

[GuardNet](../../KiwiLean/R404/VariableArmNet.lean) covers interior
tiles by a bounded number of squares and extracts four arms from every
pivotal in them. The [sum over the squares](../../KiwiLean/R404/VariableArmUnion.lean)
uses [Russo's formula](../../KiwiLean/R404/VariableRusso.lean) with fixed
inhomogeneous probabilities off the squares. Together with the
[mismatch bound](../../KiwiLean/R404/VariableArmMismatch.lean), this gives
continuity at zero tilt for each fixed guarded comparison.

[FiveArea](../../KiwiLean/R404/FiveArea.lean) deduces the five-arm area bound from item 1. The proof uses the [two disjoint continuations](../../KiwiLean/R404/FiveTwin.lean) of a horizontal pivotal and the [counting bound](../../KiwiLean/R404/TwinCount.lean) for boxes carrying such pivotals. [SixPower](../../KiwiLean/R404/SixPower.lean) pays for an extra open path using the one-arm bound from rank 16. The resulting six-arm exponent 33/16 is strictly larger than 2, which suffices for the shortcut estimates.

[Negative dilations](../../KiwiLean/R404/Dec23NegativeAnchorSqueeze.lean) and
[color exchange](../../KiwiLean/R404/Dec23MovingOppositeStates.lean) supply
all nonzero tilts. [ZeroAnchor](../../KiwiLean/R404/ZeroAnchor.lean) passes
color exchange through a second weak limit by choosing a diagonal sequence
of actual meshes. The monotone coupling between opposite tilts then
squeezes every path of scaled bias approaching zero.

[FourShells](../../KiwiLean/R404/FourShells.lean) derives a uniform bound K(s/t)^(5/4) for the balanced four-arm event from item 1 alone. [GateSharp](../../KiwiLean/R404/GateSharp.lean) supplies the prescribed critical gates. [ExteriorSharp](../../KiwiLean/R404/ExteriorSharp.lean) and [the fan estimate](../../KiwiLean/R404/RimFanLoss.lean) control the separated paths. The [iteration](../../KiwiLean/R404/ShellIteration.lean) absorbs the losses on both cuts.

[SwitchPrices](../../KiwiLean/R404/SwitchPrices.lean) also recovers the six-arm test from the older moving-radius literature input. For four arms starting at a small radius, [four disjoint wires](../../KiwiLean/R404/HexWires.lean) and [local recoloring](../../KiwiLean/R404/SwitchMicro.lean) move the starts to consecutive neighbors. [Color switching](../../KiwiLean/R404/SwitchComparison.lean) then bounds these events by the single-site alternating probability. This removes the separate fixed-radius input.

The [gate lower bound](../../KiwiLean/R404/GateFromCriticalArms.lean) now follows from the critical hypotheses and the one-arm estimate. Block resampling supplies a lower bound for the square crossing derivative, which extends the small-bias bound up to the first failed square.

The [older adapter](KiwiLean/R404/Dec24RankedWithProvedOneArm.lean) retains its original, longer hypothesis list. It is outside this replay.

## Optional reconstruction

From `formalization/`, with the pinned Lean and Mathlib dependencies and the Mathlib cache for R398 and TauCeti installed, run

```bash
bash replays/check-r404-one-arm.sh
```

The [script](../../replays/check-r404-one-arm.sh) prepares [Schoenflies](../r404-schoenflies/README.md), checks the TauCeti source manifest and all 152 source hashes against the [pinned provider](../r400/source-manifest.json), then builds the required targets. The default TauCeti cache is `.lake/kiwi-tau`. Use a fresh empty `TAU_STAGE` for a cold rebuild. Each optional module is compiled with warnings and placeholders treated as errors and replayed with `leanchecker`. The external trees stay out of version control.
