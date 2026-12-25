# R420: rank-one wall correction

`KiwiLean.R420.Signature.rank_one_of_radical` and `rank_one_of_diagonal` establish that a nonzero rank-one correction of a symmetric form increases rank by one whenever its linear functional is nonzero on an original radical vector. The diagonal version includes polarization. This discharges the rank-increase premise in `InertiaUpdate` when the geometric wall and witness have been constructed. It does not construct that wall or prove the full natural odd primitive sign.

Verified on Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Strict compile (`-DwarningAsError=true --error=hasSorry`), both endpoints print only `propext`, `Classical.choice`, `Quot.sound`; `leanchecker --verbose InertiaRankOne` succeeded on the compiled module in an isolated source path.

* Source commit: `3c87d3aadebef154be97c9219dc7b2bb204e250f`
* Source SHA-256: `56721000c8a4810043fb971053c52b8fd659c82c6d4450ee289ebcbe3a3cc624`
* Native object SHA-256: `5d57b3a7bf16a2651505fab7f0645bf6b8a7c8ad65062783cda758b7568065e6`

No ranking or badge changes.
