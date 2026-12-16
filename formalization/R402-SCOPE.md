# R402: unimodality for Artinian Gorenstein Hilbert functions

[Primary theorem](../results/algebra-and-coding/r402-codimension-four-unimodality/PROOF.md).
The final Lean endpoint is [`graded_source_hilbert_unimodal`](KiwiLean/R402/CodimensionFourUnimodality.lean).

It proves weak increase through the midpoint and weak decrease after the midpoint for a finite standard graded Artinian Gorenstein algebra over any characteristic-zero field, with degree-one dimension at most four. This includes four-variable presentations with linear relations. The graded source carries the actual perfect socle pairings and multiplication; the fixed and dominant cut arguments and arbitrary base-field comparison are part of the proof.

The separate positive-dimensional h-vector consequence in the manuscript is not covered here. No SI or Lefschetz property or positive-characteristic result is asserted.

```sh
lake build +KiwiLean.R402.CodimensionFourUnimodality:olean
lake env lean -DwarningAsError=true --error=hasSorry --stdin <<'LEAN'
import KiwiLean.R402.CodimensionFourUnimodality
#print axioms KiwiLean.R402.CodimensionFourUnimodality.graded_source_hilbert_unimodal
LEAN
```

The endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`.
