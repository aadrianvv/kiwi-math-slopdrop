# Source and changes

This subtree adapts the ordinary Macaulay proof from
[Anthropic's Fermat's Last Theorem in Lean 4 repository](https://github.com/anthropics/fermats-last-theorem)
at commit `6e837e75355538c7f80bab5b956861e86c4eacc2`. It does not include or depend on the rest of that project.
The original uses Lean 4.33.1; this port uses Kiwi's unchanged Lean 4.35.0
and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Here | Exact upstream path | Original Git blob |
| --- | --- | --- |
| Greedy.lean | [`Definitions/Def_Nat_MacaulayPow.lean`](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_Nat_MacaulayPow.lean) | `fb9836fd4a9cd13612193dd4cb36212dae4d2aef` |
| MultisetShadow.lean | [`P2M/Sol/S_Finsupp_card_le_macaulayPow_card_of_forall_sub_single_mem.lean`](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Finsupp_card_le_macaulayPow_card_of_forall_sub_single_mem.lean) | `3966090dffab289df60794cae38424f55da4e036` |
| MultisetShadow.lean (published theorem type) | [`Theorems/Thm_Finsupp_card_le_macaulayPow_card_of_forall_sub_single_mem.lean`](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_Finsupp_card_le_macaulayPow_card_of_forall_sub_single_mem.lean) | `6a311f05d4ad1bf5653ecbed191f48c819f4653b` |
| Growth.lean (degree piece only) | [`Definitions/Def_AlgebraicGeometry_HilbertFunctor.lean`](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_AlgebraicGeometry_HilbertFunctor.lean) | `bcf7c2175d3eff5ede50f868ee23cf0ed8c32418` |
| Growth.lean | [`P2M/Sol/S_MvPolynomial_finrank_piece_succ_le_macaulayPow.lean`](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_MvPolynomial_finrank_piece_succ_le_macaulayPow.lean) | `989308b00ee92898b404045cf7fa2be85f7ba2fc` |
| Growth.lean (published theorem type) | [`Theorems/Thm_MvPolynomial_finrank_piece_succ_le_macaulayPow.lean`](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_MvPolynomial_finrank_piece_succ_le_macaulayPow.lean) | `05e183bb305ec3ba27c5470fde4482d5e69b7560` |

The port relocates declarations into `KiwiLean.ThirdParty.AnthropicMacaulay`,
uses specific Mathlib imports, and replaces proof-assembly metaprograms with
ordinary namespace scopes and direct declarations. It makes the strict
successor rewrite explicit in the compression proof and updates deprecated
simp lemmas and multivariate coefficient notation. The degree piece is
still the quotient of the homogeneous submodule by the ideal's intersection.
The proof compresses an arbitrary multiset family, then counts the complement
of the leading monomials of a homogeneous ideal. The colex-prefix calculation
alone would not cover arbitrary families. The same field proof elaborates with arbitrary
universe levels; at universe zero its original statements are unchanged up to
the namespace relocations. Unused Hilbert-functor declarations and duplicate
binomial lemmas are omitted.

The pinned upstream [LICENSE](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/LICENSE) (Git blob `6f101c9faa913e222f966b68c5ce9890fe50344f`)
is reproduced verbatim here. The applicable portions of upstream
[NOTICE](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/NOTICE) (Git blob `5411679f5f1878e72d1622a88c54b8fbb3f29282`) appear in our NOTICE.
The pinned [ATTRIBUTION.md](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/ATTRIBUTION.md) (Git blob `ac80b9de81c8132d3bccc57f13463b293a340422`)
does not list any of the six table paths, or the unused `P2M/Util.lean`,
as separately attributed source. That describes the upstream inventory;
it does not assert that the inventory is exhaustive. The unrelated FLT,
Kummer and website notices are not part of this subtree.
