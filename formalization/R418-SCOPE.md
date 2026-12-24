# R418 · Both exponential orbital-growth limits

[Theorems A and B](../results/posets-and-topology/r418-cameron-orbital-growth-limits/PROOF.md)
are proved together by [`KiwiLean.R418.cameron_limits`](KiwiLean/R418/CameronLimits.lean).
Let G be a permutation group on any infinite set with finitely many orbits on
injective n-tuples for every n. Write Fₙ for their number and fₙ for the
number of orbits on n-element sets. Then

* (Fₙ / n!)^(1/n) converges in [0, ∞].
* fₙ^(1/n) converges in [1, ∞].

## Statement audit

[TupleOrbits and SetOrbits](KiwiLean/R418/ActualOrbitExtension.lean)
are action quotients on embeddings of `Fin n` and on `Set.powersetCard`,
respectively. [The sequences](KiwiLean/R418/NormalizedOrbitBounds.lean)
use `Nat.card` with division by n! only for tuples.
[The root function](KiwiLean/R418/GrowthLimit.lean) raises each term
to the real power 1/n and takes the limit in the extended nonnegative reals.
The statement permits infinite limits and makes no assertion about ratios
of successive counts. The decidable equality instance can be supplied classically.

The [counterexample reduction](KiwiLean/R418/CounterexampleResidual.lean)
constructs a countable closed action with a stability condition from any
failure of the two conclusions. In that action each
[contact fibre is infinite](KiwiLean/R418/InfiniteContact.lean).
[Strict descent](KiwiLean/R418/NestedFibres.lean) produces a chain
of fibres, which [stability forbids](KiwiLean/R418/ContactOrder.lean).
Countability, stability and closedness are internal to the proof.

## Replay

From the repository root with the pinned Lean and Mathlib dependencies, run

```bash
bash formalization/replays/check-top50-progress.sh R418
```

The [script](replays/check-top50-progress.sh) selects the 164 R418 modules
in the proof, recompiles their sources with warnings and placeholders treated
as errors, then runs the kernel checker. The final theorem reports only
`propext`, `Classical.choice` and `Quot.sound`.
