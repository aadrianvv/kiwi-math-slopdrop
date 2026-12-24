# Verified signed cover checker and first 250 predecessors

Two formerly separate pieces now meet in Lean, rather than in a work script.

* `CyclicBaseKernel.kernel_of_checked` (theorem namespace `KiwiLean.S0047.BaseCert`) converts a numerical reserve check on a whole row interval into an actual `HasSignedCyclic` witness for either requested sector. `kernelCode` specializes it to literal partition data.
* `checkTree_sound` and `level_of_tree` prove the soundness of the entire reflected cover: given the actual signed-support predecessor propositions for a tree and its reflected geometry, it yields genuine homogeneous symmetric **and** alternating square support at a regular staircase level. Missing predecessor propositions cannot be replaced by Boolean marks in this theorem.
* All 250 signed deck propositions through m=5 are verified: 1 at m=2; 4 at m=3; 27 at m=4; 218 at m=5. Each `bs*` theorem is `CodeSupport` at a specified partition and sign. These are predecessor certificates, **not** 250 new theorems answering the full ranked problem.
* The previous [dual-base geometry receipt](BASE-GEOMETRY-STRICT.md) covers 107,065 distinct regular shapes. This checkpoint does **not** certify their full signed support: levels 6–8 of the signed predecessor deck and the root conjunctions are not credited here. The exceptional hook and the separately ranked enlarged-staircase/all-degree claims are not closed either.

[Exact 160-module combined receipt](signed-kernel-250-exact.tsv), 160/160 dependency-bound, SHA-256 `2d4b7f28b55de665eff8fdbc48483a85329c9cc5ab8986a248cf0b5cb4bc3c7d`. Lean 4.35.0; mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Kernel reductions only (no `native_decide`, no oracle, no new axiom). The signed modules here can be regenerated from the [checked-in producer and exact compressed input](../finite-cyclic-bases/); use the 36-step grouping. Full replay continues separately.
