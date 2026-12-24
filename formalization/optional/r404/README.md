# R404: critical one-arm normalization

[CriticalDiskPurity.lean](KiwiLean/R404/CriticalDiskPurity.lean) supplies the critical input of [the finite-disk Russo argument](../../KiwiLean/R404/TriangularEuclideanArmRusso.lean) using the [sharp one-arm theorem](../r398/KiwiLean/R398/SharpOneArm.lean). The event starts at the **unconditioned** origin and reaches Euclidean distance at least `r`. Stopping at the first exit, in the band `[r,r+1)`, preserves the probability. Conditioning on the origin being open at site probability one half would double it. Neither the graph-ball prefactor nor the either-color diameter constant is used.

[CriticalMicroscopicArm.lean](KiwiLean/R404/CriticalMicroscopicArm.lean) proves that for any fixed positive radius `b`, a critical source converging to the disk center after rescaling gives the absolute limit `c * b^(-5/48)` for the one-arm probability multiplied by `R^(5/48)`. This allows any `o(R)` error in lattice units. It then discharges the critical input to [(4) and (6)](../../../results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/PROOF.md). The near-critical pivotal growth bound, ordinary circuit and arm-ratio bounds, and the macroscopic joint-test limit remain explicit inputs to (6). This does **not** prove the final cluster profile.

## Pinned optional replay

Follow the [R398 setup and replay](../r398/README.md) in a fresh checkout. It includes the pinned TauCeti dependency, source hashes and license attribution. Keep `TAU_STAGE` set and stay in `formalization/`, then run:

```bash
lake env python3 optional/r404/check-critical.py
```

[The delta manifest](critical-manifest.json) pins the R398 manifest, 39 further ordinary R404 modules, and both optional proof files here. [The audit](audit.lean) restates the finite and infinite tests with the independent half-site law and checks the axioms. No change to the default build or toolchain is required.
