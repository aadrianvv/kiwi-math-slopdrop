# R033 fresh positive-drift word, alternating middle and signed row posterior

Direct native strict Lean replay, 2026-12-25 UTC. Pinned Lean 4.35.0/mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Sources compiled with warnings as errors using existing dependency objects, not a fresh DAG replay. These are intermediate results, not a whole R033 closure.

Uniform fraction of geometric mass for fresh prefix and untouched positive mean; exact nonnegative alternating middle, bounded old even alternating prefix; signed raw row posterior under only negative reference wall.

### PhysicalNegativeSignedRows

```
59b0436024e5772cc7a382d48c67da9095aa630b53f2f84a5edfd79a14c82b3b  KiwiLean/R033/PhysicalNegativeSignedRows.lean
eeeabe858c9a8492c63a0a09265a35ef580ce29848e4b30b05a160c6e047a1e9  .lake/build/lib/lean/KiwiLean/R033/PhysicalNegativeSignedRows.olean
'KiwiLean.R033.physical_negative_channel_signed_row_posterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### PhysicalResampledDriftMass

```
aa4e537317eca82d831ca38134fdc6a9f6548fef2b8871221d1f699ad1b0596f  KiwiLean/R033/PhysicalResampledDriftMass.lean
0c0ebcdf8c35e31458d6d194188cc62ed7eff07c826d94951b53923ee7f9a404  .lake/build/lib/lean/KiwiLean/R033/PhysicalResampledDriftMass.olean
'KiwiLean.R033.fresh_positive_drift_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### PhysicalResampledDriftAlternating

```
4af9e7e0d1091e626af540aaef109cce0f8b322c8cbd7e5fb5771960e1b8fb31  KiwiLean/R033/PhysicalResampledDriftAlternating.lean
187076620dba24d58f31a10059981103fce93515f6cb8ae87c832d6ced4a304e  .lake/build/lib/lean/KiwiLean/R033/PhysicalResampledDriftAlternating.olean
'KiwiLean.R033.untouched_drift_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R033.old_alternating_prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

