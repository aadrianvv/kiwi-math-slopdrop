# P25b · Labelled well-quasi-ordering for monadically NIP ages

The [ranked theorem](../projects/monadic-nip-orbits/UNBOUNDED.md)
concerns a countably infinite, ω-categorical, monadically NIP structure
in a countable language. For any well-quasi-order of labels, every
sequence of labelled finite subsets has an earlier and a later member
such that one automorphism sends the earlier set into the later set and
weakly increases every label.

Lean proves [`Labelled.preorder` and `labelled_wqo`](KiwiLean/P25b/Ranked.lean).

## Statement audit

[LabelledAge](KiwiLean/P25b/LabelledAge.lean) defines `Labelled α X` as a
finite subset of α together with a function from that subset to X.
The empty set is included. The label type can have arbitrary cardinality
and the relation need only be reflexive, transitive and well-quasi-ordered.
`Labelled.Embeds` uses a single [structure automorphism](KiwiLean/P25a/OrbitTypes.lean)
for all points. The conclusion uses Mathlib’s `WellQuasiOrdered` in the
increasing-pair formulation.

As in [P25a](P25a-SCOPE.md), ω-categoricity is expressed by finiteness
of the automorphism orbits on injective tuples at every length.
[Monadic NIP](KiwiLean/P25a/MonadicNIP.lean) tests expansions of models
of the complete theory by finitely many unary predicates at a time.
Each formula mentions only finitely many predicates. Function symbols
are allowed and there is no arity bound. Decidable equality on the
underlying set can be supplied classically.

[Initial](KiwiLean/P25b/Initial.lean) constructs trees with finite
palettes of operations and path products acting at all tuple lengths.
[Duplication](KiwiLean/P25b/Duplicate.lean) preserves the joint orbit
of the data. The [path bound](KiwiLean/P25b/LongStrip.lean) supplies
the stopping estimate for each stage. [Capping](KiwiLean/P25b/Capping.lean) applies this estimate to a representation minimizing charge and then size.
[Decoding](KiwiLean/P25b/DecodeRead.lean)
and [tuple readings](KiwiLean/P25b/Slice.lean) turn a comparable pair
of diagrams into one automorphism of the original structure.

The result covers the positive labelled implication. The converse for
unlabelled ages is a separate question.

## Replay

From the repository root with the pinned Lean and Mathlib dependencies, run

```bash
bash formalization/replays/check-top50-progress.sh R408
```

The [script](replays/check-top50-progress.sh) builds the modules, checks
the sources with warnings and placeholders treated as errors, and runs
the kernel checker. The final theorem reports only `propext`,
`Classical.choice` and `Quot.sound`.
