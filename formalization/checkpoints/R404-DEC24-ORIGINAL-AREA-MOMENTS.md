# R404: critical GPS area, original near-diagonal and rare-event bounds

Partial, branch-only formalisation. No new rank-7 badge.

* From the exact square normalization supplied by R398, the literal iid lattice occupation in the original Garban–Pete–Schramm critical area law satisfies the normalized near-diagonal second-moment bound of order δ^(43/24). The two sites need not belong to one open cluster. This is the near-diagonal term, not the full L² approximation or the original §5.1 scaling-limit theorem.
* A common wired circuit, followed by one independent resampling of the interior that preserves both conditional marginals, couples the occupation of any prescribed collection of sites in the block. The error carries the probability of actual short arms for those sites. For the weighted expected block mass it retains the microscopic 1-arm factor; an unweighted total-variation bound does not suffice as the mesh tends to zero.
* Independently presented critical limits for individual annuli must agree on their first marginal with any same-label critical/signed record limit. No second choice of coupling is assumed.
* Repaired the old area-scale source's linear-combination sign and strict linter error. The earlier sqrt or chart changes do not enter this fix.

Sources: [Garban–Pete–Schramm §5.1](https://arxiv.org/pdf/1008.1378#page=70); the existing R398 one-arm construction in this repository. Far-pair decorrelation, the complete ordinary area input and final near-critical comparison are not certified by this checkpoint.

## Native records

Lean 4.35.0; Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Warnings as errors; hasSorry as error. Source and direct-input-bound object SHA-256:

|Module|Source|Object|
|---|---|---|
|Dec23AreaScaleChange.lean|`bc57bbc0755a7eaa00e1a4d773f9f194549525ac0cc7acb0e309235e19756cfc`|`da1f83e6b4e4d5a4afc71638d57abe0baa89e1f45f51d7f2ee0a70bcb1d0da76`|
|Dec23SparsePhysicalDeck.lean|`170211f8cd4208d711fdc4e9245dab858d0a221bf6dc206a7a0bc02a7a5a3a2b`|`47994eccf7a083cb908344e399300e0ff0191fc56b7977bbd60bbb7bad62fc2e`|
|Dec24GPSIndependentSources.lean|`d09fe81ff5ecbe6f6c78cded2ef4e6a243e0286dd5adc450b12e449c7f2b628b`|`a8a1e2dc160fabea39565a90f385fcab5f6d80fd5cf65ab8c08c6beee6a1fb92`|
|Dec24GPSAllArmLengths.lean|`f056c512b287fe28c79bb530d8baf9023e3231966ea105032d656a13e19301e5`|`35466eeb4b41e2d62b75b7c2aeb4a16399427065f16efc8c1f9cb275a7bb8f61`|
|Dec24GPSL2Diagonal.lean|`e6eeee9feddd2954b798a845dc3c296e43055bd495fc8118b3d6d7dafb1c94f5`|`61094ffeb56edb4c48cd2ee5274ce1343ba80d76207b543b4d9cd8747cbc5ce4`|
|Dec24GPSRelativeOccupation.lean|`a5346d7c1521e2b81c28f555f035af2ab82e1dea26f0cf8bb13166e0ecd7ef66`|`cf62a1eb9ec47dc98576da5bb9b8309c7c073ba927de8dcb7705d68a91437a41`|
|Dec24GPSRelativeBlockMean.lean|`2e044bcc69b7fe76e825f2fb1f468d2bdad13afa64355fb59168b439c1da0cd5`|`e1e4de43bde12d4ed4f887c661c54265f8b058fe45f4b3c008f87fb666064dec`|

'KiwiLean.R404.Triangular.RecordCross.raw_cluster_weight_eq_cck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RecordCross.calibrated_cell_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.RecordCross.core_area_scale_limit' depends on axioms: [propext, Classical.choice, Quot.sound]

'KiwiLean.R404.Triangular.RecordCross.remote_radius_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.RecordCross.sparse_uses_only_regular_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

'KiwiLean.R404.Triangular.RecordCross.independent_source_marginals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

'KiwiLean.R404.Triangular.AreaAmplitude.critical_axial_majorant_from_gps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

'KiwiLean.R404.Triangular.RecordCross.original_gps_diagonal_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

'KiwiLean.R404.GPSOccupation.relative_multisite_occupation' depends on axioms: [propext, Classical.choice, Quot.sound]

'KiwiLean.R404.GPSOccupation.conditional_block_mean_price' depends on axioms: [propext, Classical.choice, Quot.sound]
