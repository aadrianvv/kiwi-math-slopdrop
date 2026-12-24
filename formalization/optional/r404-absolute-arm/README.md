# The critical one-arm normalization of the R404 size and shape laws

The [joint theorem](KiwiLean/R404/RankedFromCriticalArms.lean) uses the [rank-16 proof](../r398/README.md) to supply a positive one-arm prefactor and power saving on the same triangular-lattice product space for both the cluster-size and shape conclusions. Both optional adapters and the two rank-16 bridge modules passed strict compilation and kernel replay.

The result is **conditional**. `KiwiLean.R404.Triangular.Shape.ranked_from_critical_arms` still takes three mathematical inputs, in addition to the parameter and positivity conditions.

1. `Clock.Sharp` for the one-site alternating four-arm probability in disks.
2. `ArmMenger.CriticalPaperLimits` for the fixed four-arm and moving four- and six-arm disk estimates.
3. `DiskThreshold.Published98` for the GPS trajectory law.

The [gate lower bound](../../KiwiLean/R404/GateFromCriticalArms.lean) now follows from the critical hypotheses and the one-arm estimate. Block resampling supplies a lower bound for the square crossing derivative, which extends the small-bias bound up to the first failed square.

The [older adapter](KiwiLean/R404/Dec24RankedWithProvedOneArm.lean) retains its original, longer hypothesis list. It is outside this replay.

## Optional reconstruction

From `formalization/`, with the pinned Lean and Mathlib dependencies and the Mathlib cache for R398 and TauCeti installed, run

```bash
bash replays/check-r404-one-arm.sh
```

The [script](../../replays/check-r404-one-arm.sh) prepares [Schoenflies](../r404-schoenflies/README.md), checks the TauCeti source manifest and all 152 source hashes against the [pinned provider](../r400/source-manifest.json), then builds the required targets. The default TauCeti cache is `.lake/kiwi-tau`. Use a fresh empty `TAU_STAGE` for a cold rebuild. Each optional module is compiled with warnings and placeholders treated as errors and replayed with `leanchecker`. The external trees stay out of version control.
