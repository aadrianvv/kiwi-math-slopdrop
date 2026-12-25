# Actual single-hexagon digital disk: Euclidean frontier and graph rim

Every ray meets the genuine frontier of the Euclidean hexagon union between radii r−2 and r, so its symmetric Hausdorff distance to ∂B(0,r) is ≤2 for all r>2. The exposed honeycomb edges have one simple cycle containing exactly all exposed vertices, with no supplied root. The prior disk convention at r=1 is exactly the central hexagon. This is native geometry for the discrete approximations in §2.2 of https://arxiv.org/pdf/2205.15901#page=8; the four-arm asymptotic itself is not derived here.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingRoundedDigitalCircle | `357123f2629c7076bdd2ae2ce2763890f74357db13f4a5873cf599be91f34d94` | `54ca2e1b9733f486b75d2b148e40a49f4e461d4581f03dc0edfee1f09a643b62` |
| RingRoundedHausdorff | `d90ab77dfff17e2bf06944d20ff229dfcdef99d541330ce4c2f14604c852b8fa` | `120d978d726366afee1764b847285d116912363c21846130f41b1dbea49d7cd0` |
| RingRoundedRimCycle | `52127ee998180cedd23c8f92aa4250f9c7b5c0e0ce22435eeb1a0d0f61ebafca` | `50f9dbd14a4368ccb526edde158d5516d3894a5e15b37c142ea90b4600f0e8a5` |
