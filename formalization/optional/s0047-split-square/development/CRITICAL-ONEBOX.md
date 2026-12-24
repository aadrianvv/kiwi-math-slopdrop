# Critical hook: ordinary restriction and one-box reduction (not an unconditional occurrence)

At a staircase of length (m≥8), `CriticalHook.critical_from_ordinary_and_one_box` proves that **both** actual symmetric- and alternating-square multiplicities are positive for the conjugate hook of arm (m-1), assuming precisely:

1. the ordinary subgroup restriction of the unsquared staircase character, in actual skew Specht multiplicities (`SkewBranchExpansion`);
2. the ordinary-subgroup adjacent-hook identity (`HookPieri`);
3. the genuine skew multiplicity vectors raise by one Young-lattice step when an isolated staircase-corner box is removed (`SkewBoxInduction`).

No hook lower bound, multiplicity gap, sign-representation multiplicity, multiple-box factorization, abstract differential-poset commutator or adjunction is an assumption. The proof establishes the two concrete Young incidence operators on finitely supported nonnegative vectors, the transposed-diagram bilinear pairing, its adjunction, and `D(Uv)=v+U(Dv)`; it proves that every isolated deleted box is restorable. The zero-hook multiplicity is exactly one, by the true flip-sign location. In particular the multiple-box growth used in the unsigned lower bound is derived by induction from the one-box rule.

**Strict receipt:** [complete closure](critical-onebox-exact.tsv), 73/73 exact local modules with dependency-bound source and object checks. SHA-256 `9793cebd755a71ee57358ab2e463cbc1b291e3ed3141b72201d2c00d15751c03`. Lean 4.35.0; mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Both printed endpoints have only `propext`, `Classical.choice`, and `Quot.sound`.

**In progress, not part of this receipt.** The two files in [pending-pieri/](pending-pieri/) attempt (2) from the ordinary irreducible-character Pieri rule via the transported Frobenius characteristic and Schur Pieri. Restore their filenames into `KiwiLean/S0047/` alongside the Tau Ceti sources pinned in `optional/s0047-finite-work/TAUCETI-PORT.json` before testing. These files are not credited as proofs here. None of the three hypotheses is represented by a global axiom; the entire ranked entry is still partial. The [finite-base geometry](BASE-GEOMETRY-STRICT.md) is a separate calculation.
