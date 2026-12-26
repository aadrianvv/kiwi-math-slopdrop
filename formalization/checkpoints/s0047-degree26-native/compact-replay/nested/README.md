# Degree 26: a smaller proof of the same two signed assertions

This is a non-destructive alternative to the original 16 source-character trees and seven large atlas blocks. It retains the [exact upstream source shape, signed trace data and target list](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/901802aa44bd2666f1bb168f94a367f88b36299f/formalization/KiwiLean/S0047/FiniteAtlas26Data.lean). A reproduced file is **not** an accepted theorem. The native receipts accompanying a checkpoint establish only their named roots. The entry and degree remain partial until their exact end theorems pass.

The expensive part of the 287-shape upstream prefix is rechecked rather than trusted. The proposed source proof uses 186 extra local Murnaghan–Nakayama equations to serve all 126 nonzero prefix source values. The target proof adds 197 internal recurrence equations and caches the 119 expensive top-level character reads from the upstream proof. It retains all 280 genuinely nontrivial pairs of inequalities, consuming all 4,483 target character reads. The other 2,149 shapes are handled by the disjoint suffix. Source-correctness, target inequalities and both actual complex Specht multiplicities are distinct conclusions.

**Native milestone.** All **2,309 of 2,309** local recurrence equations in the 16 base buckets have now passed Lean. The resulting theorem `NativeSuffix.fitted_eq` proves that every lookup, not just a sampled lookup, agrees with the direct integer evaluator. The first 128 post-prefix shapes include 127 nontrivial pairs of signed bounds and 300 target character reads. The [module and object receipts](all-2309-cached-equations-native.json) include this slice; it is not being counted twice. Neither these bounds nor the generated sources alone establish all the claimed Specht constituents.

The [portable-to-canonical identity](../../../../KiwiLean/S0047/Finite26DirectAgrees.lean) is also checked; see its [native receipt](portable-equals-canonical-native.json). It identifies the portable integer character evaluator with the genuine Specht character recursion, using pointwise equality of the three small packed tables and the full rim-hook induction. The hardest of the 186 additional source equations passed separately ([receipt](extra-source-pilot-native.json)); it is not evidence that the other 185 have all passed.

Why is a sparse table sufficient? The [general evaluator](../../../../KiwiLean/S0047/FiniteRecursiveEndpointOracle.lean) checks its caches afresh at every recursive descent. Induction on the cycle list proves equality with the direct evaluator everywhere, assuming previously validated base hits and the *local defining equation* for each extra hit. There is no assumption that an entry is known merely because a program printed it. The source norm of 26! then upgrades 610 certified nonzero values to the complete class row: all omitted squares must vanish. The signed target inequalities use the true row on the retained classes and a Cauchy–Schwarz bound on their complement.

To reproduce, use the [parent instructions](../README.md) to prepare the optional OAI and TauCeti sources, and the formalization at Work commit `901802aa44bd2666f1bb168f94a367f88b36299f`. With this directory as `$N`, supply a fresh workspace:

```sh
python3 -B "$N/reconstruct_nested26.py" --formalization "$F" \
  --workspace "$W" --saxl "$SAXL" --tau "$TAU"
python3 -B "$N/check_nested26.py" --formalization "$F" \
  --overlay "$W/generated" --saxl "$SAXL" --tau "$TAU" \
  --objects "$W/native" --target Finite26RecursiveTargetOptimal
```

The first command checks source hashes without invoking Lean. The second runs native Lean 4.35.0 with warnings and `sorry` as errors and checks the resulting axiom list. Add `--fresh-kernel` for Lean's additional declaration checker. Useful intermediate roots are `Finite26RecursiveSourceComplete` (the 287 numeric prefix-source predicates), `Finite26RecursiveSourcePhysical` (the actual character at every permutation of 26 symbols), and `Finite26RecursiveSourceFirst128` (both genuine multiplicities on the applicable 127 targets in positions 288–415). The full end target checks ordinary universality, both signs wherever required, and the correct four exceptions. It concerns this one degree only.
