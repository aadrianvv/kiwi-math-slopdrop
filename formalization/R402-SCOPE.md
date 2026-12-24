# R402: unimodality for Artinian Gorenstein Hilbert functions

[Primary theorem](../results/algebra-and-coding/r402-codimension-four-unimodality/PROOF.md).
The final Lean endpoint is [`graded_source_hilbert_unimodal`](KiwiLean/R402/CodimensionFourUnimodality.lean).

It proves weak increase through the midpoint and weak decrease after the midpoint for a finite standard graded Artinian Gorenstein algebra over any characteristic-zero field, with degree-one dimension at most four. This includes four-variable presentations with linear relations. The graded source carries the actual perfect socle pairings and multiplication; the fixed and dominant cut arguments and arbitrary base-field comparison are part of the proof.

No SI or Lefschetz property or positive-characteristic result is asserted.

```sh
lake build +KiwiLean.R402.CodimensionFourUnimodality:olean
lake env lean -DwarningAsError=true --error=hasSorry --stdin <<'LEAN'
import KiwiLean.R402.CodimensionFourUnimodality
#print axioms KiwiLean.R402.CodimensionFourUnimodality.graded_source_hilbert_unimodal
LEAN
```

The endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Intrinsic Artinian statement and positive-dimensional h-vectors

[The intrinsic Artinian entry point](KiwiLean/R402/IntrinsicArtinianCodimensionFour.lean)
starts with the actual nonzero Artinian quotient of the four-variable
polynomial ring by a homogeneous ideal. Self-injectivity supplies the
socle pairing; the theorem does not assume a graded trace or pairing.

[The dimension-numerator entry point](KiwiLean/R402/PositiveDimensionalGorensteinHVector.lean)
also proves the manuscript's positive-dimensional consequence. For a standard
graded characteristic-zero algebra of embedding codimension at most four,
it takes the ordinary Gorenstein condition of finite self-injective dimension
at the maximal localizations. A bound at the irrelevant localization alone,
or a global bound, also suffices. The result is the actual Hilbert-series
numerator at the Krull dimension, with finite support, leading coefficient one,
and both monotonicity halves. The proof constructs regular linear parameters,
obtains the Artinian Gorenstein quotient and its graded trace, and compares
its Hilbert function with the numerator. No Cohen–Macaulay, parameter
sequence, or perfect-pairing premise is supplied.

```sh
lake build +KiwiLean.R402.IntrinsicArtinianCodimensionFour:olean +KiwiLean.R402.PositiveDimensionalGorensteinHVector:olean
lake env lean -DwarningAsError=true --error=hasSorry --stdin <<'LEAN'
import KiwiLean.R402.IntrinsicArtinianCodimensionFour
import KiwiLean.R402.PositiveDimensionalGorensteinHVector
#print axioms KiwiLean.R402.IntrinsicArtinianCodimensionFour.homogeneous_idealQuotient_hilbert_unimodal
#print axioms KiwiLean.R402.PositiveDimensionalGorensteinHVector.hvector_unimodal_of_gorenstein
LEAN
```
