# Degree 39 numerical coverage replay, 26 December

`source-overlay-deg39-coverage.tar.gz` SHA-256 `8b5e9349a518043b9529054cd34273080e1b01a120e26608a2839e0c2f7dc6b9`. Extract only into a separate source overlay; this does not change canonical sources. Base upstream source is work-lean handoff 901802aa. The archive includes earlier optional pure-leaf extraction and the exact list/certificate partitions used in this run.

All 11 original degree-39 block endpoints and `KiwiLean.S0047.FiniteCore.ThirtyNine.covered : Covered` replayed with warning-as-error and sorry rejection on Lean 4.35.0, Mathlib 56a00585. The latter used 337 reachable modules including external imports and has only propext, Classical.choice, Quot.sound. The receipt contains 340 exact local source/object records for this numerical branch, excluding live degree 41/43 numeric certificates. Long original finite lists were split using the native `scan_take_drop` identity, not replaced by different witnesses.

This closes the complete numerical coverage condition of `FiniteThirtyNine.degree_39_optimal`; it does not assert the Specht representation-theoretic soundness or its prior degree dependencies have been replayed on this overlay. No new degree or ranked-entry badge is claimed.
