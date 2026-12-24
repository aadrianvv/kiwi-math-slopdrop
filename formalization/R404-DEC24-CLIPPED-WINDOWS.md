# R404 · common spacing and root/outer area fields

Strict companions of [the rotational frontier argument](R404-DEC24-AREA-ROTATIONS.md).

* `exists_deck_spacing` chooses **one** grid spacing in any prescribed open interval so that every integer grid centre misses both boundaries for any countable catalogue of fixed nonzero window half-widths in any countable list of fixed directions. This keeps both macroscopic apertures unchanged. For centres `h(2i+1, 2j+1)`, each nonzero direction-coordinate at unit spacing excludes at most two values of `h` per width; a zero coordinate excludes none.
* `clipped_deck_cell_frontier` uses the actual four physical normals: two Cartesian directions for the small half-open square and two triangular axial directions for the closed macroscopic window. The linear map to axial coordinates is `(x-y/√3, 2y/√3)`. The supporting lines of the fine square always miss its own centre; the common-spacing lemma deals with the macro-window sides. This is **physical** rotational covariance, not rotational invariance of the axial sup norm.
* `calibrated_two_window_fields` uses the separate state-and-scalar graph laws for each raw coordinate on its original dependent sample. From those and convergence of the deterministic normalization sequence, it recovers the critical state and the whole pair of root and outer fields jointly, with their actual limiting multiplier (not silently set to one).

Native Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, standard three axioms only. Source and object SHA-256:

| Module | Source | Object |
| --- | --- | --- |
| Dec24GPSCommonSpacing | `a9a25634cd4958714457afd52290202f73f89326489e7d334154f46871e74970` | `4267dbd741a7c592d9a5ea14c9e749f996bb3b0143cd761b11802fd6e235e41d` |
| Dec24GPSClippedCellGeometry | `5f27af909c5c7fd52cd31af5644e3fa88ca02f13affdd8bc62ef4069b0ca6be5` | `fb8b6b4bd32d00c1bfc9f4b5d0fd4c4a9b9a782b5bbbd5629e0dd0a892f80330` |
| Dec24GPSCalibratedFields | `748633a83d5ecc194b797ed004162ad4b59afe49f8d30d232671a5322d00aff8` | `cf92dbb31e3f291221a6c1557cb8fac54c624ae88dec6edd8f0714fab19769af` |

These statements remain components of the signed occupation argument, not a proof of the ranked theorem. They neither postulate joint convergence of all the annular area fields nor supply the external single-annulus GPS law itself.
