# Actual nested disk geometry for the single GPS static source

`one_native_anchor_from_actual_annulus` uses the real fixed negative GPS snapshot and a fixed-annulus critical measure weak limit/second moment alongside DGLZ's positive sharp A4(1,R) prefactor, now on explicitly nested true finite mesh domains. No square/round comparability input, prescribed value of the amplitude, J1 or expected-area limit is assumed. The deterministic rim convention has the unit hexagon as the inner hole and uniformly bounded lattice mismatch to circles; the cited theorem is https://arxiv.org/pdf/2205.15901#page=8. This is a literature-dependent source adapter, not an unconditional rank closure.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingCanonicalDiskRim | `cb36d1b12f2c3968c1912e4964ddd44ac3c7d3da6985eb09f04ccb27574261b1` | `36cccf736ba0f9e5afbfff9fb39b8e8c2d1ab81041f70aa7416cf68b41e5eda0` |
| RingGPSRoundGeometryDischarged | `dc4e7c4cfe7ca796a53a5820a1f908d66d442514042e5557e14fdd2dbd1c9a05` | `0638992f14b242c3e9cf94b635df08f558144fda931252b4003edf1248887c4f` |
| RingGPSActualAnnulusAnchor | `f588cacc0d4c12aabd294d049b7dfbfc9aed30b665c05c4f4b8d33de716e980d` | `716f429d73938c68bca5e36db3019a0acdb63abcf18a2969bcf64e495503717c` |
