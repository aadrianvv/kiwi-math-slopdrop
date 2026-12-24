# All regular targets, on every ordinary staircase from index eight

The checked endpoint is `KiwiLean.S0047.BaseCert.all_regular_staircases : ∀ m, 8 ≤ m → Cut.CyclicRegularLevel m`. In particular the 89,109 degree-45 regular targets in the staircase-9 base and the 17,956 degree-36 regular targets in the staircase-8 base are **signed witnesses for the actual exchange eigenspaces**, not just valid paths in an abstract decision tree. A total of 107,065 base shapes supply the two antecedents of the large-index induction. The exceptional hooks are not assumed as part of this finite cover, and this result does not assert the nontriangular all-degree theorem.

## Reproduction
From `formalization/`, materialize the deterministic native proof modules with `python3 optional/s0047-split-square/finite-cyclic-bases/emit-signed-replay.py --output KiwiLean/S0047` (see the finite-cyclic-bases README for the underlying shape certificates). Replay the local dependency closure and run Lean on `KiwiLean/S0047/BaseCoverAllRegular.lean`. The two terminal theorems `verified_regular_9` and `all_regular_staircases` printed exactly `[propext, Classical.choice, Quot.sound]` under Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; both passed with warnings and `sorry` as errors. The last join takes 3.22s in the single-compiler native replay.

[Exact source, object and dependency audit: 436 of 436 local modules](all-regular-staircases-exact.tsv), SHA-256 `ef850738f8cacbad0c9c2a2f4686c3dea739c160887274c36d359f08c6b6a56f`.
