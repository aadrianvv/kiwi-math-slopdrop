# The critical one-arm normalization of the R404 size and shape laws

The [joint theorem](KiwiLean/R404/RankedFromCriticalArms.lean) uses the [rank-16 proof](../r398/README.md) to supply a positive one-arm prefactor and power saving on the same triangular-lattice product space for both the cluster-size and shape conclusions. Both optional adapters and the two rank-16 bridge modules passed strict compilation and kernel replay.

The joint conclusion is **conditional**. The two-sided estimate for
the critical alternating four-arm probability in disks now follows
from the checked charts in `proved_disk_four_arms`. Thus
`ranked_from_one_limit` requires only weak convergence of the one-time
quad-state laws at scaled tilt −1 along the integer meshes.

An alternative, `ranked_from_open_disks`, reduces the problem to two
critical inputs. The first is a positive limit of the four-arm probability
times R^(5/4). The second is the comparison in
[OpenDiskTests](../../KiwiLean/R404/FillLimit.lean), for arbitrarily small
positive cutoffs. The annuli have positive inner radii in macroscopic
units before either mesh goes to zero. This uses
[disk mixing](../../KiwiLean/R404/MixDiskLimit.lean) and
[simultaneous comparison](../../KiwiLean/R404/MixAnnularScale.lean).

`ranked_from_angular_tests` replaces the four-arm limit by
[stability](../../KiwiLean/R404/AmplitudeCycle.lean) of a family of
[angular tests](../../KiwiLean/R404/AmplitudeApprox.lean) at fixed positive
radii. [AmplitudeLimit](../../KiwiLean/R404/AmplitudeLimit.lean) deduces
the positive limit by comparing lower bounds at successive scales.
Both stability and the open-disk comparisons remain hypotheses.

`ranked_from_square_tests` uses a version of the two comparisons with
prescribed colors on squares. [AmplitudeSquare](../../KiwiLean/R404/AmplitudeSquare.lean)
compares an open square with a closed square on the same exterior
configuration. [FillPaintLimit](../../KiwiLean/R404/FillPaintLimit.lean)
handles simultaneous crossings. Both comparisons remain hypotheses.

`ranked_from_component_tests` replaces the simultaneous comparison
by [CountTests](../../KiwiLean/R404/AmplitudeCounted.lean). Outside the
short conditioning annuli the measured events count components
spanning pairs of rims and test crossings with prescribed colors.

`ranked_from_ring_tests` replaces the short conditioning events with
ordinary alternating arms across annuli. It needs stability of
[the ring experiment](../../KiwiLean/R404/AmplitudeRings.lean)
and [RingTests](../../KiwiLean/R404/AmplitudeAnnularTests.lean) at
arbitrarily small positive cutoffs. Both comparisons remain open.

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

[FourShells](../../KiwiLean/R404/FourShells.lean) derives a uniform bound K(s/t)^(5/4) for the balanced four-arm event from the two-sided four-arm bound alone. [GateSharp](../../KiwiLean/R404/GateSharp.lean) supplies the prescribed critical gates. [ExteriorSharp](../../KiwiLean/R404/ExteriorSharp.lean) and [the fan estimate](../../KiwiLean/R404/RimFanLoss.lean) control the separated paths. The [iteration](../../KiwiLean/R404/ShellIteration.lean) absorbs the losses on both cuts.

[SwitchPrices](../../KiwiLean/R404/SwitchPrices.lean) also recovers the six-arm test from the older moving-radius literature input. For four arms starting at a small radius, [four disjoint wires](../../KiwiLean/R404/HexWires.lean) and [local recoloring](../../KiwiLean/R404/SwitchMicro.lean) move the starts to consecutive neighbors. [Color switching](../../KiwiLean/R404/SwitchComparison.lean) then bounds these events by the single-site alternating probability. This removes the separate fixed-radius input.

The [gate lower bound](../../KiwiLean/R404/GateFromCriticalArms.lean) now follows from the critical hypotheses and the one-arm estimate. Block resampling supplies a lower bound for the square crossing derivative, which extends the small-bias bound up to the first failed square.

The [older adapter](KiwiLean/R404/Dec24RankedWithProvedOneArm.lean) retains its original, longer hypothesis list. It is outside this replay.

## Optional reconstruction

From `formalization/`, with the pinned Lean and Mathlib dependencies and the Mathlib cache for R398 and TauCeti installed, run

```bash
bash replays/check-r404-one-arm.sh
```

The [script](../../replays/check-r404-one-arm.sh) prepares [Schoenflies](../r404-schoenflies/README.md), checks the TauCeti source manifest and all 152 source hashes against the [pinned provider](../r400/source-manifest.json), then builds the required targets. The default TauCeti cache is `.lake/kiwi-tau`. Use a fresh empty `TAU_STAGE` for a cold rebuild. Each optional module is compiled with warnings and placeholders treated as errors and replayed with `leanchecker`. The external trees stay out of version control.
