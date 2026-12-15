# R190: the Abraham–Bonnet–Kubiś decomposition

[The Lean entry point](KiwiLean/R190/ABKDecomposition.lean) proves that every well-quasi-ordered preorder admits a countable partition into better-quasi-ordered pieces, under its **original** comparison. There is no bound on the cardinality. It also proves the stronger finite ordinal-coordinate reflection statement from the [manuscript](../results/posets-and-topology/r190-abk-wqo-decomposition/PROOF.md).

The proof constructs the tagged tower of countably directed lower sets, its small continuous closed stages, and finite birth records by cardinal induction. The Galvin finite-prefix argument is checked in Lean, as is the standard barrier shift with strictly increasing least elements. The treatment of general quasi-orders uses antisymmetrization and pulls the colors and coordinates back to the original carrier. No external formalization or additional theorem axiom is imported.

From `formalization/`:

```sh
lake build +KiwiLean.R190.ABKDecomposition
lake env lean --stdin <<'LEAN'
import KiwiLean.R190.ABKDecomposition
#print axioms KiwiLean.R190.shiftPair_iff_min
#print axioms KiwiLean.R190.finite_ordinal_coloring_of_wqo
#print axioms KiwiLean.R190.abk_decomposition
LEAN
```

The endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`.
