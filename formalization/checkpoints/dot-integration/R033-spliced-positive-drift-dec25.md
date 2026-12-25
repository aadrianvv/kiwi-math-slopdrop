# R033 fresh-word positive drift throughout the near-edge interval

Direct native strict Lean replay, 2026-12-25 UTC. Pinned Lean 4.35.0/mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Both sources compiled with warnings as errors using existing dependency objects, not a fresh DAG replay. This checkpoint is deterministic and is not the full R033 probability theorem.

The full original centered polynomial with auxiliary positive drift and controlled old end-word maxima forces strict positive evaluation after both actual prefix substitutions. The two orientations use the same coefficient word.

### PhysicalResampledDriftSubtract

```
2a1e1f94439913f12eca8af3a1d65a60877e24b56f2eb5cc95e1892876825717  KiwiLean/R033/PhysicalResampledDriftSubtract.lean
b8cff337f382554355dc53c7615fd4d4a4ffa6352941f9ab814dbd56ba875e9c  .lake/build/lib/lean/KiwiLean/R033/PhysicalResampledDriftSubtract.olean
'KiwiLean.R033.subtract_centered_end_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R033.fresh_positive_after_auxiliary_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### PhysicalResampledDriftPositive

```
f06eecacc99c9db7779760726910582ba66371930f83ef10acd2872abea30ebd  KiwiLean/R033/PhysicalResampledDriftPositive.lean
c2fac4cd0ece93e071a88ad16196731e9aebe7b46ce14702a5aa147d27098dde  .lake/build/lib/lean/KiwiLean/R033/PhysicalResampledDriftPositive.olean
'KiwiLean.R033.spliced_whole_positive_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

