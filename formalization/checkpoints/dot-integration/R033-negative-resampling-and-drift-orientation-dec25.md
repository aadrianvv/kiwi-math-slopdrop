# R033 actual negative-wall resampling price and sign orientation

Direct native strict Lean replay, 2026-12-25 UTC. Pinned Lean 4.35.0/mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Five sources compiled with warnings as errors using existing dependency objects, not a fresh DAG replay. They give vanishing conditional exceptions for actual two-end resampling under only negative walls, a genuine signed-drift continuum bound on the same raw iid sample for either orientation, and the shifted negative-argument splice advances. These are not a whole ranked proof.

### PhysicalNegativeResamplePrice

```
8b4b16cf12342f785b89833d2aaccfe4b0666eb4a14dd4a67d65b64a87fb7848  KiwiLean/R033/PhysicalNegativeResamplePrice.lean
137dfd079d51371d92d9093ca3195b4ab396018702438f2ad9ee79aa686fc666  .lake/build/lib/lean/KiwiLean/R033/PhysicalNegativeResamplePrice.olean
'KiwiLean.R033.physical_negative_resample_price' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### PhysicalNegativeResampleExceptional

```
1ab86c6c02661a064d6e1e16a36baab8d06f61e1750ec07534ca63c82511f46c  KiwiLean/R033/PhysicalNegativeResampleExceptional.lean
a14f04f54fcbd863f05f1e2d88898029119ff289e6ce77a715e2e6a89b1cb935  .lake/build/lib/lean/KiwiLean/R033/PhysicalNegativeResampleExceptional.olean
'KiwiLean.R033.actual_negative_resample_exception' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### PhysicalDriftWholeSignRelative

```
9e8cf7cbac31ab31157f7f07fb406575147208afc48264cae1da36a1d29d47fd  KiwiLean/R033/PhysicalDriftWholeSignRelative.lean
bfcd4e40476c7034f04f164bfcc40eaae99e90956b4cc8cd698b25eabdd50a3a  .lake/build/lib/lean/KiwiLean/R033/PhysicalDriftWholeSignRelative.olean
'KiwiLean.R033.whole_signed_drift_relative_from_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### PhysicalDriftFullSignedNegative

```
2daec0de5f5481cda8dccbb08f216093edf4772149963c961923d0bf1617666e  KiwiLean/R033/PhysicalDriftFullSignedNegative.lean
ba1e0724c494bcc53b246e6daf642594c7d8b6cc47a4dafb0b903e2f235a82ba  .lake/build/lib/lean/KiwiLean/R033/PhysicalDriftFullSignedNegative.olean
'KiwiLean.R033.physical_whole_signed_drift_under_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R033.genuine_whole_signed_drift_under_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### PhysicalShiftedNegativeAdvance

```
a1cd4488dc6dd9448858800fef747950020828b6f8c98ba151e65adfd4d53597  KiwiLean/R033/PhysicalShiftedNegativeAdvance.lean
74c670a71a413c1042c384456e0d84688aad51203ab0c77d5c1d57a3c4a0ed65  .lake/build/lib/lean/KiwiLean/R033/PhysicalShiftedNegativeAdvance.olean
'KiwiLean.R033.shifted_negative_prefix_advance' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R033.shifted_negative_small_replacement' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R033.raw_negative_shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
```

