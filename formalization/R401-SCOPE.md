# R401: exact Gorenstein two-entry projections

[The Lean entry point](KiwiLean/R401/GorensteinProjectionProved.lean) proves equation (1) of the [manuscript](../results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md). For the original index, socle, and characteristic conditions, it proves that the possible entries are exactly the stated inclusive interval. It includes actual Artinian graded algebra witnesses, an apolar form of the same equivalence, and one algebra attaining all lower endpoints and one attaining all upper endpoints. It supports characteristic zero and characteristic strictly greater than the socle degree, including finite fields.

Ordinary Macaulay growth is supplied by a checked proof, not a hypothesis. The [vendored three-file proof](KiwiLean/ThirdParty/AnthropicMacaulay/SOURCE.md) is adapted from [Anthropic's pinned Lean repository](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2), with its [Apache-2.0 license](KiwiLean/ThirdParty/AnthropicMacaulay/LICENSE) and [notices](KiwiLean/ThirdParty/AnthropicMacaulay/NOTICE) preserved. Kiwi's Lean and Mathlib pins are unchanged.

From `formalization/`, with its existing pinned dependencies:

```sh
lake build +KiwiLean.R401.GorensteinProjectionProved
lake env lean --stdin <<'EOF'
import KiwiLean.R401.GorensteinProjectionProved
#print axioms KiwiLean.R401.GorensteinProjectionProved.exact_two_entry_projection
#print axioms KiwiLean.R401.GorensteinProjectionProved.simultaneous_endpoint_algebras
EOF
```

The main statements use only `propext`, `Classical.choice`, and `Quot.sound`. The least-vector and degree-four/five applications follow from the main statements and Hilbert symmetry; this entry point does not separately expose those corollaries or the adjacent-drop results of §7.
