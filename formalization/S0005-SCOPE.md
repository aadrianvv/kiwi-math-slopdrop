# S0005 · Planar Brownian recovery from angular occupation

## Checked statements

[Uniform](KiwiLean/S0005/Uniform.lean) proves the main recovery assertion of
[the planar manuscript](../results/analysis-probability-and-optimization/s0005-brownian-angular-recovery/PROOF.md)
and recovers the compact trace. [Scalar](KiwiLean/S0005/Scalar.lean) proves the general scalar companion. The same Borel decoder works on every Brownian
probability space in a given universe.

* `uniform_recovery` takes the probability measure of directions on the
  unit circle to the full spatial occupation measure on the complex plane.
  The output agrees almost surely with the pushforward of Lebesgue measure
  on [0, 1] by the path. Both spaces of measures have the weak topology.
* `uniform_trace` takes the same input to the image of the entire closed
  time interval as a nonempty compact set with its Vietoris Borel structure.
  This refutes Conjecture 1.3 of Pemantle, Peres, Pitman and Yor (2001).
* [Brownian.recover_scalar](KiwiLean/S0005/Scalar.lean) works in Euclidean
  space of every dimension d ≥ 2 for an arbitrary unit vector e. With
  x = ⟪W,e⟫/‖W‖, a Borel map takes the distribution of x under unit
  time to the joint distribution of (‖W‖², x) almost surely. The
  [Brownian hypotheses](KiwiLean/S0005/AxisProcess.lean) use the
  standard Gaussian law scaled by the square root of the increment
  duration.
* [Brownian.recover_axis](KiwiLean/S0005/ScalarPlane.lean) takes just the
  occupation law of the real coordinate of the unit direction. It recovers
  the joint occupation law of (Re W, |Im W|). This is the coordinate version
  of the [scalar companion](../results/analysis-probability-and-optimization/s0005-brownian-angular-recovery/pemantle-peres-pitman-yor-scalar-angular-occupation.md)
  in the plane with the first axis fixed.

## Endpoint recovery

[UniformEndpoint](KiwiLean/S0005/UniformEndpoint.lean) proves
`uniform_endpoint` and `uniform_terminal_direction`. Borel maps of the
angular law recover the terminal point and its unit direction almost
surely. The proof uses the trace and the starting point. It makes no
claim about recovering chronological order.

Here is why the trace pins down the endpoint. Almost surely the path has
arbitrarily small terminal pieces that meet the rest of the trace at a
single point z. Each piece lies in a fixed-width wedge with vertex z.
A path with the same trace and starting point must enter each piece. If
it ended outside one of them, a portion of the path would have to go
from z back to z inside the wedge. The proof excludes all such returns
simultaneously on a set of full measure.

1. [ConeInitial](KiwiLean/S0005/ConeInitial.lean) strengthens the cut
   construction below by controlling the incoming path in a wedge.
   [ConeTail](KiwiLean/S0005/ConeTail.lean) reverses time to produce
   the small terminal pieces.
2. [CutRecord](KiwiLean/S0005/CutRecord.lean) proves that a prescribed
   negative horizontal level has probability zero of being reached with
   the entire preceding path inside a wedge based at the hit. By Fubini,
   the set of such record levels has length zero almost surely.
3. Split a proposed return at two interior rational times. Looking
   backward and forward from this gap would give a record on each
   side. The [vertical coordinates](KiwiLean/S0005/ConeRecords.lean)
   of records depend Lipschitz continuously on their horizontal levels.
   Thus the [possible differences](KiwiLean/S0005/ConeNull.lean) form
   a planar null set. The independent Gaussian increment across the gap
   almost surely misses this set. [ConeSeparate](KiwiLean/S0005/ConeSeparate.lean)
   takes a countable union over gaps.
4. [ConeForced](KiwiLean/S0005/ConeForced.lean) proves endpoint uniqueness.
   [ConeDecoder](KiwiLean/S0005/ConeDecoder.lean) uses a countable family
   of compact sets of good paths to obtain a Borel map of the trace.
   Uniqueness of the Brownian law on continuous paths then makes the
   decoder independent of the underlying probability space.

## Cut times

* [CutLocalProof](KiwiLean/S0005/CutLocalProof.lean) constructs a
  positive-probability event with a cut whose initial piece stays inside
  a disk and whose terminal point is at least twice as far from zero as
  the disk radius. The construction uses a second moment estimate across
  [nested time intervals](KiwiLean/S0005/CutCounting.lean).
* [CutAnnulus](KiwiLean/S0005/CutAnnulus.lean) estimates the chance of
  avoiding the disk until time one. The estimates use the
  [heat potential](KiwiLean/S0005/CutPotential.lean) and finite observations.
  [CutPolar](KiwiLean/S0005/CutPolar.lean) also proves nonreturn to zero.
* [CutAttempts](KiwiLean/S0005/CutAttempts.lean) uses the single and pair
  estimates at exponentially small times to show that infinitely many
  such events occur with positive probability.
  [CutRecurrence](KiwiLean/S0005/CutRecurrence.lean) upgrades this to
  probability one using [a zero-one law](KiwiLean/S0005/CutGerm.lean).
  [CutInitial](KiwiLean/S0005/CutInitial.lean) gives cuts near zero.
  Time reversal transfers them to the terminal end of the path.

## Hypotheses

[Brownian](KiwiLean/S0005/Scaling.lean) assumes joint measurability, almost
sure continuous paths on [0, 1], start at zero, and increments independent
of the stopped past with the law of a pair of independent standard normals
scaled by the square root of the elapsed time. The probability space is
arbitrary. The proof uses no extra hypothesis about angular regularity,
weighted local times, or observability. [Angular](KiwiLean/S0005/Angular.lean)
sets the direction at zero to 1 and proves that the path spends zero
Lebesgue time there almost surely.

## Method

The Lean proof uses Fourier modes instead of angular local times. Mode
(p,k) represents the time integral of r^(2p) exp(ikθ). The observed
Fourier coefficients supply the modes at p = 0.

1. [HeatMode](KiwiLean/S0005/HeatMode.lean) proves a Gaussian heat identity.
   [Compensated](KiwiLean/S0005/Compensated.lean) uses independent increments
   to pass to conditional tests, and [RawGenerator](KiwiLean/S0005/RawGenerator.lean)
   derives the moment recurrences for the path.
2. [ModeRecovery](KiwiLean/S0005/ModeRecovery.lean) pairs large frequencies
   of opposite signs whose sum is k. Their product recovers the next radial
   level after averaging. [PairAverage](KiwiLean/S0005/PairAverage.lean)
   uses decay of inner products in L² and an almost surely converging
   subsequence to construct a Borel function.
3. [PlaneLaw](KiwiLean/S0005/PlaneLaw.lean) inverts mixed moments on a
   countable union of compact families. [Ranked](KiwiLean/S0005/Ranked.lean)
   gives the spatial result and composes it with the [support map](KiwiLean/S0005/Trace.lean).
   [PathLaw](KiwiLean/S0005/PathLaw.lean) allows the decoders to be shared
   across different Brownian laws.
4. For scalar data, [EvenRecovery](KiwiLean/S0005/EvenRecovery.lean) pairs
   sums of conjugate frequencies. The extra terms escape to high frequencies
   and vanish after normalization. [FoldDecoder](KiwiLean/S0005/FoldDecoder.lean)
   recovers the reflection-symmetric law and projects it to (x, |y|).
5. In arbitrary dimension, [AxisHeat](KiwiLean/S0005/AxisHeat.lean)
   computes the Gaussian heat identity for radial powers multiplied by
   exp(ikx). [AxisCompensated](KiwiLean/S0005/AxisCompensated.lean)
   gives the moment equations. [AxisRecovery](KiwiLean/S0005/AxisRecovery.lean)
   extracts levels weighted by 1−x² from products of large frequencies.
   [AxisUnweight](KiwiLean/S0005/AxisUnweight.lean) uses regularized
   division, justified because the direction spends zero time at either
   pole. [AxisReadout](KiwiLean/S0005/AxisReadout.lean) recovers the
   joint law from the resulting mixed moments.

## Replay

From the repository root, with the pinned Lean and Mathlib versions, run

```bash
bash formalization/replays/check-top50-progress.sh S0005
```

The occupation, trace, endpoint and scalar theorems report only `propext`, `Classical.choice`
and `Quot.sound`.
