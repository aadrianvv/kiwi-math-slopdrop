# R007 shared probability dependencies

The exact R033 sources imported by the R007 geometric-law, triangular-array and left-stable coupling proofs are reused unchanged from R033 commit `fa469443099353f243e637fe7c6c4423ac0e7471`. Their Git blob identities are preserved on this isolated working branch so `LeftStableChunk` does not require checking out a different branch. R007 supplies the paired standard-Borel disintegration in the reverse direction. Both branches use the project's pinned Lean/Mathlib environment. This synchronization does not add a verification badge to either result.

The two subsequent finite-vector/maximal modules, `GroupVectors` and `GroupResidualMax`, reuse the identical strict blobs from the R033 source at [fe43d7d4](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/fe43d7d4c642038f8821b55837ef4d262881c5d9). The existing R404 Fourier helpers and P4a scalar-concentration helper were independently matched to the tracked sources on this branch.

The varying-row L² stitch also uses Kiwi R033's [PairedRows](KiwiLean/R033/PairedRows.lean) and its dependencies (all 23 transitive Kiwi modules byte-checked against immutable [b643c123](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/b643c123606450a30b777bbeceeb09b1248d4c0a)). The adapter allows the coupled full row law to vary between physical Boltzmann chunks.
