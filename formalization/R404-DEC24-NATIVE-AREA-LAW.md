# R404: read the actual weak state-and-finite-area law

This is a formalization checkpoint for rank 7, **not** a proof of the full entry.

[Garban–Pete–Schramm, Theorem 5.1](https://arxiv.org/pdf/1008.1378#page=68) supplies a joint critical configuration and finite area law for a fixed annulus. Its observable is a finite measure with its ordinary weak topology. Its total area can vanish; normalizing the raw measure alone is not continuous at zero. The related [Theorem 6.7](https://arxiv.org/pdf/1008.1378#page=85) supplies conformal covariance. These theorems are cited inputs, not asserted as kernel-checked by this change.

## Strictly checked

* `Dec24GPSFiniteAreaMetric.finite_area_compatible_metric` (namespace `KiwiLean.R404.UnmarkedArea`) metrizes the native weak finite-measure topology on a nonempty second-countable metric space by recording the total mass and normalized law **after adding one fixed anchor probability**. Cancellation in bounded continuous test integrals recovers the original topology even at zero.
* `Dec24GPSNativeAreaCell.published_state_area_cell` takes the literal Borel law on state × weak finite measures to the joint state and mass of a fixed Borel continuity cell. No auxiliary metric realization or separate measurable-projections assumption. The proof also gives evaluation measurability on all Borel sets via countable approximations of closed sets.
* `Dec24GPSNativeAtomicLaw.original_state_and_atomic_area_measurable` gives the original random state and finite weighted atomic sample in that product Borel sigma-field from the measurable inclusion event for each candidate site. `observed_cell_from_original_annulus` reads the observable on the same microscopic labels and the same limiting state, without replacing them by an independent copy. Coupled with the previously checked rotational off-centre criterion, no extra boundary-null input is needed for admissible clipped cells.

All public declarations above have only `[propext, Classical.choice, Quot.sound]`. Lean 4.35.0; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; strict warnings and no sorry. Replay `KiwiLean.R404.Dec24GPSNativeAtomicLaw` (six local modules in its closure).

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| Dec24GPSFiniteAreaMetric | 8b2193c6eb22aca9cbb494d8b3cd2430adf97eac6d78b4864bbbd1092cf7685a | 25af9da80256e9ac3d170b4f01bc4bff68b3d824a20f43c80c8dd6a712fa5af1 |
| Dec24GPSNativeAreaCell | e697561f104e7f8316acb692dddf6937371d4ff41405fa7fcb8120ca9d9c2e34 | 6d2d963bd7400cf9d0c7e8dac2e14b53d3498d89460be5a70ae2118c0b0ecfd5 |
| Dec24GPSNativeAtomicLaw | 2e690cdc99859488deda6d955399fff369788c2e4419f76ce56da9336ac064f9 | 25cce579a6443b65ecc5b651f443fdb6045e4d53d7f95dd482c52651ef123f4d |

The sealed source patches under `formalization/wip/R404-DEC24-*.patch` are recovery material for the subsequent signed stencil assembly. A patch applying cleanly is not a Lean replay; it does not certify those integrations or change the ranked badge.
