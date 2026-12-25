# A true mixed-colour cap and its spare arm on arbitrary boards

A four-bank physical Hex alternative, and two lattice connectors drawn along convex sets in the *chart*, rather than presumed physical normal rays. Wiring the far layer only gives a genuine sharp central-bank arm or a disjoint spare continuation of the original near arm, on the very same configuration (`rough_painted_gate`). The central seed may lie strictly away from the boundary. The proof uses the actual finite-site disjoint-witness definition; neither the long and short arms nor different colors are treated as independent. The abstract gate spells out its two separating-port conditions. The affine supporting coordinate is adaptive to the domain and has the explicit chord^2/2 lower bound needed to construct the far port. The final ring comparison is not yet asserted.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingRoughCapFork | `ab868e2ab4b32dbfe0d8853447b8a27db3b741b748a7387394dbd14ac2e17563` | `3e1b03bfb3bccb9d365d94e631336e83a6d316c5810bb338a719c037e1357af5` |
| RingRoughCapConnector | `0162353628a7a578ce8c511758a406e422527173c8eac44f859930265a198afd` | `2606061793be4bf00983b2f0780b1f2784535f5c5f6a8818ef700b5c93a76c0b` |
| RingRoughPaintedGate | `242917cb7d35fa22fb8e451b2557f4cc1221262e5938ac0a3067db51636f2710` | `57cd3411c48b6d0f9a83cc7c1333c95367ee25458cf146da40b3a3396b151f19` |
| RingRoughTileHex | `bf0f341d97ddf14759b220a8e1c63118c0a26940c3c578cc2c78e978420f98a7` | `91e00d7011753184d4ac57718ec5bd9a9f935039696dcbb562de00bcb80807f1` |
| RingRoughSupportCoord | `bfd021c47909e6e67b6858079b584e520474d2a4259916464e9c10ceaf2fc5c1` | `f06a5fbe4a11e9596a63c32f41b002c7328b755612eeb7b7861508009317bb1a` |
