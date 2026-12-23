# S0047: a checked clause, not the all-degree witness theorem

[Ranked manuscript](../../../results/algebra-and-coding/s0047-bessenrodt-bowman-split-kronecker-squares/PROOF.md). This checkpoint **does not prove** that an optimal split-square source exists for every degree. It proves the universal final implication in Bessenrodt–Bowman Conjecture 10.3, verifies the physical sign convention, and supplies ingredients for the construction.

- [`universal_of_optimal_exterior`](../../KiwiLean/S0047/ExteriorUniversality.lean): fix any `n ≥ 10` and any self-conjugate Young diagram `α` of size `n`. If its actual exterior square contains every Specht outside `(n)`, `(n−1,1)`, `(n−2,2)`, `(1ⁿ)`, then **the same source** has universal ordinary square. It is not enough to import a theorem supplying an unrelated ordinary-universal source. The proof also gives, for every self-conjugate source, `sign_occurs_exactly_once`: the two actual flip multiplicities of sign sum to one. This does not yet identify which flip sign occurs for the chosen explicit enlarged staircase.
- [`self_conjugate_square_transpose`](../../KiwiLean/S0047/SignTransfer.lean) preserves the **ordinary** square multiplicities under transposing the target. It makes no such assertion about the individual split multiplicities.
- [`signedMultiplicity_sum`](../../KiwiLean/S0047/SignedSpecht.lean) directly ties the positive and negative eigenspaces of `TensorProduct.comm` to the canonical complex polytabloid Spechts. [The crossed trace, signed character and Hom-rank formulas](../../KiwiLean/S0047/FlipCharacter.lean) hold in characteristic zero; this is not yet a certified finite character table for the 55 witness degrees.
- [`pairFlip_mem_cyclic`](../../KiwiLean/S0047/CyclicFlip.lean) proves that exchanging the pair letters preserves the actual staircase cyclic word span in every degree. That exchange is intertwined with the actual Specht tensor flip and sends the chosen generator to a simultaneous position permutation. This is not a double-signed support classification of the cyclic module.
- [`projected_signed_semigroup`](../../KiwiLean/S0047/ProjectedSemigroup.lean) proves closure under multiplication for three-alphabet highest-weight polynomials, with explicit diagonal and upper-unipotent substitutions and nonvanishing after a pair-letter mask. A symmetric mask commutes with the flip. The remaining identification with projected signed Specht multiplicities is not assumed to be established by this polynomial lemma.

## Exact scope and replay

[Source-closure manifest](S0047-PARTIAL-CLOSURE.json): **15 distinct source modules**, 6 Kiwi and 9 OpenAI, with source/object digests, direct imports, strict compiler flags and 13 standard-only axiom reports. No admitted statement file or comparison stub is among the sources. The remaining list of obligations includes the finite signed checks, special-index certificates, signed cyclic induction and uniform enlarged-staircase construction.

The Apache-2.0 [OpenAI Saxl sources](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/Saxl) supply the actual complex Specht, tensor and sign-transposition machinery. See the [upstream license](LICENSE-openai-math) and [full pin, per-file upstream hashes and exact portability edits](SAXL-PORT.json). The recipe enumerates the 38 source files of that upstream **Saxl** directory; only the 9 named in the current strict closure are required for these claims. The very large `UniversalSquare` finite certificates are not imported. Source modifications in this step are explicit import narrowing or restoration of transitive imports on Lean 4.35.0; this is a port, not authorship of the upstream results.

From `formalization/`, after installing the project's pinned Lean and mathlib packages:

```sh
lake env python3 optional/s0047-split-square/replay-partial.py \
  --workdir /tmp/s0047-clean-replay
```

For offline replay, add `--upstream /path/to/openai-math` (the checkout must contain the pinned blob bytes under `lean/`). For source-only checking, add `--status`. The full command rebuilds into a fresh object directory without reusing Kiwi or OpenAI project objects, rejects any warning or `sorry`, and compares the reported axiom lists to the manifest. The bound is on the ranked split claim, not on independent novelty or priority.
