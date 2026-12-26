# Independent S0009 replay, 26 December 2026

Imported proof source from the work-lean handoff (5b48474608f90cdcacc73cd3c8ca74150e56d6aa), without rewriting its proof statements. Each of the 124 source blobs was authenticated against immutable Git, then cold-compiled on pinned Lean 4.35/mathlib with `-DwarningAsError=true --error=hasSorry`. Exact source and compiled-object receipts were checked. The joint endpoint `KiwiLean.S0009.FavouriteSites` passed. The two exact ranked theorems and walk existence use only `[propext, Classical.choice, Quot.sound]`.

The Brownian statement is the sharp order with exponent 3, not an exact multiplicative asymptotic constant. The random-walk integral test holds across all maximizing selections.

An additional standalone `leanchecker --fresh` replay was queued independently, then deliberately deferred after approximately eight minutes without an output to avoid blocking all ongoing formalization lanes. No result from that supplemental check is claimed in this audit; the complete strict native Lean source replay had already succeeded. The badge is based on the completed strict source-level kernel replay of every proof module and both exact endpoints.
