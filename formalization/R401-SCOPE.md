# R401: exact Gorenstein two-entry projections

[The Lean entry point](KiwiLean/R401/GorensteinProjectionProved.lean) proves equation (1) of the [manuscript](../results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md). For the original index, socle, and characteristic conditions, it proves that the possible entries are exactly the stated inclusive interval. It includes actual Artinian graded algebra witnesses, an apolar form of the same equivalence, and one algebra attaining all lower endpoints and one attaining all upper endpoints. It supports characteristic zero and characteristic strictly greater than the socle degree, including finite fields.

Ordinary Macaulay growth is supplied by a checked proof, not a hypothesis. The [vendored three-file proof](KiwiLean/ThirdParty/AnthropicMacaulay/SOURCE.md) is adapted from [Anthropic's pinned Lean repository](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2), with its [Apache-2.0 license](KiwiLean/ThirdParty/AnthropicMacaulay/LICENSE) and [notices](KiwiLean/ThirdParty/AnthropicMacaulay/NOTICE) preserved. Kiwi's Lean and Mathlib pins are unchanged.

From `formalization/`, with its existing pinned dependencies:

```sh
lake build +KiwiLean.R401.GorensteinProjectionProved +KiwiLean.R401.FixedCodimension
lake env lean --stdin <<'EOF'
import KiwiLean.R401.FixedCodimension
#print axioms KiwiLean.R401.GorensteinProjectionProved.exact_two_entry_projection
#print axioms KiwiLean.R401.GorensteinProjectionProved.simultaneous_endpoint_algebras
#print axioms KiwiLean.R401.FixedCodimension.leastVector_isLeast
#print axioms KiwiLean.R401.FixedCodimension.shortVector_classification_all_codimensions
EOF
```

The main statements use only `propext`, `Classical.choice`, and `Quot.sound`. [The fixed-codimension entry point](KiwiLean/R401/FixedCodimension.lean) also proves the pointwise least vector for every positive codimension and socle degree at least two, and classifies the complete Hilbert vectors in socle degrees four and five. Those corollaries use only the same three standard axioms. [The adjacent-drop endpoint](KiwiLean/R401/AdjacentDropProved.lean) separately proves the exact minimum in §7, equation (12), and realizes every allowed drop at or above the threshold. [The first strict-drop formula](KiwiLean/R401/FirstDropClosedFormProved.lean) and [the sharp fully descending-half thresholds](KiwiLean/R401/DescendingHalfProved.lean) are also checked in the same characteristic range. The fully descending statement uses socle degree at least four and constructs one actual algebra at every allowed codimension.

[The simultaneous initial drops](KiwiLean/R401/IntermediateFirstDrop.lean) are also realized at the exact first-drop threshold for every admissible intermediate index.


Replay the supplemental endpoints from `formalization/`:

```sh
lake build +KiwiLean.R401.AdjacentDropProved:olean +KiwiLean.R401.FirstDropClosedFormProved:olean +KiwiLean.R401.DescendingHalfProved:olean
lake env lean -DwarningAsError=true --error=hasSorry --stdin <<'LEAN'
import KiwiLean.R401.DescendingHalfProved
#print axioms KiwiLean.R401.AdjacentDropProved.leastCost_isLeast
#print axioms KiwiLean.R401.FirstDropClosedFormProved.permits_first_strict_drop_iff
#print axioms KiwiLean.R401.DescendingHalfProved.descending_half_exists_iff_parity
LEAN
```
