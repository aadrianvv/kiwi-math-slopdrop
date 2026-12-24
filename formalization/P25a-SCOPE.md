# P25a · Monadic NIP and exponential orbit growth

[OrbitGap](KiwiLean/P25a/OrbitGap.lean) proves both conclusions in
[the ranked statement](../projects/monadic-nip-orbits/EXPONENTIAL.md).
For a countably infinite structure in a countable language, let f(n)
count the automorphism orbits of unordered n-element sets.

* `KiwiLean.P25a.monadicallyNIP_iff_exponential` proves that monadic NIP
  holds exactly when some constant C satisfies f(n) ≤ Cⁿ for every n ≥ 1.
* `KiwiLean.P25a.factorial_gap` shows that failure of monadic NIP gives
  a constant c > 0 such that f(n) ≥ (c n / (log n)²)ⁿ for all sufficiently
  large n.
* `KiwiLean.P25a.orbit_gap` combines the two conclusions.

## Statement audit

The theorem uses the Ryll–Nardzewski formulation of ω-categoricity.
For every n, the group of [actual automorphisms](KiwiLean/P25a/OrbitTypes.lean)
has finitely many orbits on injective n-tuples. Repetitions are handled
by equality patterns. [CountableIso](KiwiLean/P25a/CountableIso.lean)
proves that any two countable models of the complete theory are isomorphic
under this hypothesis. The language can have function symbols. There is
no finite arity bound. Decidable equality can be supplied classically.

[MonadicNIP](KiwiLean/P25a/MonadicNIP.lean) uses first-order formulas
and tests NIP by the absence of shattering of arbitrarily long finite
lists. The definition quantifies over models of the complete theory and
all expansions by finitely many unary predicates. Each formula mentions
only finitely many predicate symbols. [NIPTransfer](KiwiLean/P25a/NIPTransfer.lean)
reduces a failure to a countable elementary substructure in the expanded
language.

[SetOrbits](KiwiLean/R418/ActualOrbitExtension.lean) is the action
quotient on n-element sets. [FormulaCoding](KiwiLean/P25a/FormulaCoding.lean)
and [CodingCriteria](KiwiLean/P25a/CodingCriteria.lean) connect the
model-theoretic hypothesis to the [exponential bound](KiwiLean/P25a/Exponential.lean).
For the converse, [SampleBound](KiwiLean/P25a/SampleBound.lean) and
[AllModels](KiwiLean/P25a/AllModels.lean) rule out shattering under the
splitting property. [PairGap](KiwiLean/P25a/PairGap.lean) counts distinguishable
tuples using a coding square, and [GridScale](KiwiLean/P25a/GridScale.lean)
chooses its side length to obtain the stated logarithmic loss.

## Replay

From the repository root with the pinned Lean and Mathlib dependencies, run

```bash
bash formalization/replays/check-top50-progress.sh R407
```

The [replay](replays/check-top50-progress.sh) builds the modules, checks
each source with warnings and placeholders treated as errors, and runs
the kernel checker. The three conclusions report only `propext`,
`Classical.choice` and `Quot.sound`.
