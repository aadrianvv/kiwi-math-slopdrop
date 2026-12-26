# Independent S0009 replay, 26 December 2026

Imported proof source from the work-lean handoff (5b48474608f90cdcacc73cd3c8ca74150e56d6aa), without rewriting its proof statements. Each of the 124 source blobs was authenticated against immutable Git, then cold-compiled on pinned Lean 4.35/mathlib with `-DwarningAsError=true --error=hasSorry`. Exact source and compiled-object receipts were checked. The joint endpoint `KiwiLean.S0009.FavouriteSites` passed. The two exact ranked theorems and walk existence use only `[propext, Classical.choice, Quot.sound]`.

The Brownian statement is the sharp order with exponent 3, not an exact multiplicative asymptotic constant. The random-walk integral test holds across all maximizing selections.

The initial standalone replay was deferred. A separate run of
`leanchecker --fresh --verbose KiwiLean.S0009.FavouriteSites` completed
successfully on the same 124 sources. The [fresh kernel audit](../audits/S0009-FINAL-CONE.json)
records the replayed objects and an independent strict rebuild. All 124 Git
blob IDs and SHA-256 source hashes agree with the [native replay](s0009-independent-replay-2026-12-26.json).
