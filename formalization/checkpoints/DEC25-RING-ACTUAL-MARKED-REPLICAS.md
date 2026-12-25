# Physical replicas really retain the original shape, marks and scale

For any fixed finite simply connected source board V with its normalized chart D, pick t arbitrarily near 1 from below. At every sufficiently fine real rescaling c, fill the bounded complementary components of the whole-hex shadow of c D(closedBall(0,t)). Its conformal radius divided by c r(V) tends to t. Given a prescribed positive error, one choice of t and a single mesh threshold work simultaneously for all angles a and all normalized target charts J: there is a literal exposed target corner X within that angular error of a under J, AND c^-1 X lies within that physical error of the original D(direction a). The proof uses fixed smooth core exhaustion, exact transition derivative, mean-square boundary error and a positive-aperture phase selection; it does not assert all corresponding prime ends converge uniformly. Independently, true exposed edge contacts of two disjoint connected components occupy at most two ordered rim packets in common. Hence from finite opposite cluster families A,B at most 2 |A| |B| packets have both colors. These are native geometry and same-sample combinatorics. No coupling of the marked & conditioned events on different meshes, no independent joint probability assumption, and no full rank badge.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingReplicaPhaseMap | `c749e2c78344ad6cdc5760193e3d482ea252ea6c1ff30dff6293669948e546e1` | `f419670d636ca4aea6b200e3105705afb16098e47ee70889e64dcb7736256cf4` |
| RingReplicaArcSelect | `f4d27be481234fbd7b240140aa768dc4b9bae254c22a27d888fdd914bc03a93e` | `2f8b4002998530b59c910a2b64103ea9d6479e3708509c519ef5dd4cee2b499a` |
| RingReplicaTrueCorner | `7e4faa2202631286b6faf06cfe34a7c87db58afa0ea5c7689d2e4eb76e10d9b3` | `f99bb74e962e593bf00f3f94b33b633152e7f4d0144b6da4765c8c26b2b688f1` |
| RingPhaseBudget | `d02eed8569f1d3e5e18b61987b4c181a49fdcb9fa6ce97983d42d804f8c063cf` | `809d1d8f153396532034b731eabb2caa2aaaf6f7806fba183cb76d5bcd94e3f2` |
| RingReplicaScaleLimit | `5799583ef1709c12bb120c71cf21e5e490a7b26789adc2986408b9795c56a701` | `21c8dd0ea600a64d253c9ad8489d67d4e17f52fe7b7af9b9b0321b8fd464c491` |
| RingReplicaMarkedCore | `3c251c45212fd423be52d024e7009a267dc4b3ed0e45fefd92ca3fee39dd6ba5` | `8904c91dc68a02221912e8a720c447660e679fbe2e68540a1588a2ed74f83f7e` |
| RingReplicaMarkedBoundary | `dd0aad09579a5c1356b1a635ba30e60d7be824c4a6f32e01907c23160d6e069f` | `24189e56f10350a99c02a18e9061dedd57add078b291346b717e7f13df0a054b` |
| RingRimClusterPackets | `7d00124260f092c7c18e91d169ec7b3e15640b05b01a1eaeeaa1bb0334fc7bbe` | `678512619bc499037a492a42a634246a3a212a4c48e0ee51612a6e0edb31c5ce` |
| RingRimClusterCount | `9ce0915696f5188a516c2de3e37a3e56df2825668fd68e69b69b5e185b892d50` | `b93dc93e6828671ac445e008de86e3f055aae0e293f9fe1715d27d19ff03d2cd` |
