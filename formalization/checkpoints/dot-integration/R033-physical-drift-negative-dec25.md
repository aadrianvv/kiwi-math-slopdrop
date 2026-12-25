# R033 positive-drift near-edge and shifted tail under two negative channels

Direct native strict Lean replay, 2026-12-25 UTC. Pinned Lean 4.35.0/mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. All three sources compile with warnings as errors, using existing dependency objects. These checkpoints are not a full R033 proof or a fresh replay of all transitive imports.

For the true original iid degree-n law, positive drift controls the entire near-edge positive-argument interval in both orientations conditional only on the two actual negative-argument Gaussian walls. Separate shifted compact-tail and original conditioned-coefficient expectation estimates are kernel checked.

### PhysicalDriftRowPosterior

```
4ff3dc8d277f052ba85a9b0f86a995fee957992039c80cc94b8b4ad00c02bc1d  KiwiLean/R033/PhysicalDriftRowPosterior.lean
c3306056c65872b170435ee04c74c13f89714d452ccd187bc28acc29aafdb24c  .lake/build/lib/lean/KiwiLean/R033/PhysicalDriftRowPosterior.olean
'KiwiLean.R033.physical_one_sign_positive_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### PhysicalDriftFullNegative

```
58d3585cc018c26cd9e66d94a2b408189d257918888093e6afbdc62528942c54  KiwiLean/R033/PhysicalDriftFullNegative.lean
7b2a66598824a1cfdcb3e232be1227145271fac070f1a8749a261811c3b1dc1f  .lake/build/lib/lean/KiwiLean/R033/PhysicalDriftFullNegative.olean
'KiwiLean.R033.genuine_whole_positive_under_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### PhysicalShiftedTail

```
c1bacef8570353340880c42c94b78bba87a00e16389f9f35923eafa024d2d420  KiwiLean/R033/PhysicalShiftedTail.lean
b1c0a81e40dc248bfd16f4199ae79046d4135dfcf09b0450001b872e491a122c  .lake/build/lib/lean/KiwiLean/R033/PhysicalShiftedTail.olean
'KiwiLean.R033.negative_original_compact_truncation' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R033.shifted_compact_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
```

