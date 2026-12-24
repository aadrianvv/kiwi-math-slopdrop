# R404: actual Cartesian tile lower and direct Nolin exterior

Strict native replay on 23 December 2026: 159 local source/object pairs, all 159 with exact direct dependency receipts. Closure receipt SHA256 `12b4497afc50d8f4ed8ba1b8c7e80d5c24016a956ac24e2611c196175b98aab3`.

- `KiwiLean.R404.Triangular.Yao.critical_cartesian_tile_lower` is the true fixed-inner Cartesian boundary-tile alternating lower from the disk limit, using exact six unit-square radial marks. It does **not** identify this boundary-tile convention with a site-center-only annulus event.
- `KiwiLean.R404.Triangular.Nolin.exterior_from_nolin_product_and_easy_decay` derives `OffCriticalCrossingDecay` from the disk four-arm normalization and published Nolin (2008), Proposition 32 (upper half of Eq. 7.13 at the first positive integer square failure, with n₀(4)=0 as explicitly defined in §4.1) and Remark 38 (Eq. 7.23, aspect ratio two). The explicit hypotheses concern the native axial rhombus throughout; no Yao Cartesian shape identification is required.
- `exterior_from_upper_product_and_four` (corrected strict replay) is an alternative using published RSW rather than the direct Eq. 7.23 tail.

All audited endpoint declarations report only `[propext, Classical.choice, Quot.sound]`. These are scoped conditional bridges from published percolation inputs, not a full verification of R404 or a new proof of those prior theorems.
