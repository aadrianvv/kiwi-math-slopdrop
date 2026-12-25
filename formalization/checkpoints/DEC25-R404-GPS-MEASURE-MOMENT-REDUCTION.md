# GPS local measure moments from a literal discrete arm count

The actual GPS marked measure of any subset, including all of the sample space, is bounded samplewise by the square arm atom normalization times the number of literal local four-arm clusters. Every finite positive integer moment inherits this bound, with no law-convergence or measurability assumptions on the subset. The cutoff radius is fixed as an explicit fraction of the mesh scale. In particular, the second moment in the earlier GPS weak+L² theorem now requires only the indicated deterministic growth bound for the actual unweighted alternating-arm count. The finite-indicator square identity here retains all ordered pairs, including the diagonal; a native ordered-pair estimate is not asserted by this reduction. This is progress toward discharging the GPS discrete pivotal second-moment prior, not a proof of the scaling limit.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingPivotLocalArm | `d4e582d9f37a6b96cea079344268fb4a0d3bf5148c960ebf078a9a7a97bdcd72` | `e4f0964bc99de2a90b8519607f4ba9027a8643d466b4d411fc5d8356ff08b771` |
| RingLocalRootCount | `a79bd4a21cb5c98e2588b601dc15d77b8366df71003ed009943e8f50419e27e7` | `286f2ee103aa4e1cd31828fa5e8db2088b875cecb8ca3cecb71970790c5365cc` |
| RingPivotAllWindows | `10d60d77cdf0ce0c5b1fea7e58408e17a96a53bccaca9ee620787a06417f453e` | `737ee449a8fb59c1f4db4abf223b3a3d5e47123212964e2c22c8f5d5c3c26813` |
| RingMaskSecondMoment | `c08de1715ed03ab2ed8fb08e874079b142d4fb3d340ca07a2d217c81953b1842` | `059e454a9b3ce30f5d6c340bdffecdc532fd2201a71415824a6ef5aac6c03e44` |
