# Opposite-color BK charges on the original iid critical board

Witnesses for opposite-color spare connections are charged using the actual finite Bernoulli BK inequalities, not a product assumption for two conflicting arm readings. The deterministic two-color logic splits into anchored or disjoint spare witnesses; the scalar absorption remains distinct from constructing all native rough-domain witnesses.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingSignedSpareBasic | `1755656a73d08e29de63d9dbb148a0f61e46df42a806695b1000bf771c386f56` | `72c193c91dc64e434a1ad5b924a10675ff22d6d53781e876b1aff4026673334f` |
| RingSignedSparePair | `bb8ae524f99d1aa8623c407565c42aafa386b5727707515ef649a17dee8a8071` | `34a1b9010245040b5f34f7a5bc250e117c901ffca1c845192d70c731401a717a` |
| RingSignedSpareBK | `437b4d193493d64ccb2ee1d49d7289cdff7bece6912b8dfef993074f3a0001ca` | `87d4586e8936d05f0e66bc663429ea57dc6d68ef2e03fcad33bbc0f1f5f4966a` |
| RingSignedGateOr | `d353acdb01f6b8c6a5ac3163bcb2ece5bf96e0632d0e8f330adc617431e9bb5e` | `5e3c65fb0d11fda870c3516783188ca0b89be52b078b08436af5f101c659e70b` |
| RingQuarterAbsorb | `00f3af5fad76baa9958362c538f355da52cedb3384f1e6d18c551614e3179e05` | `5ff6b29724d9e76268647fd086596bf12f7790b451a32c98ccff2c0646f8576a` |
