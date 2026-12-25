# Native linear geometry, mixed Bernoulli prices, and a scale-uniform packet budget

These are original finite-lattice lemmas for the remaining rough-boundary comparison, not a proof of the ranked theorem. A charted site at distance r from any marked prime end has an **actual** route to an exposed tile that stays at distance at least r minus one tile error; it does not lose r². The endpoint is chosen by supporting the chord in its own direction. An exposed edge in a buffered cap lies on the true angular bank. In the actual triangular graph, missing a bank forces two opposite-color arms via the native outer-cycle separator, provided the displayed near/far connectors and geometry hold. Two short vertex-disjoint same-color connections plus a possibly intersecting long one admit disjoint long/short witnesses preserving the long endpoint. Genuine mixed BK therefore bounds the short-spare error by the **long** mixed price times a short ordinary arm. The packet sum for colored overlaps costs at most four times the overlap-color count. An existing critical ring gap gives one scale ratio for all fixed child widths, and the dyadic two-child induction keeps a width-independent budget at every fixed level without interchanging with the mesh limit. These ingredients still need their actual common-window, terminal-fault, and cross-mesh comparison assembly. The boundary three-arm strategy is informed by the regular-domain argument in OpenAI, [A pivotal amplitude for Voronoi percolation from Cardy's formula](https://github.com/openai/math/tree/main/preprints/A-Pivotal-Amplitude-for-Voronoi-Percolation-from-Cardys-Formula-October-5-2026), §2.2; we do **not** assume their regular-rim estimate on arbitrary rough boards.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingAdaptiveFarSupport | `2f23b8be4d1883b75dfd0c3928fa5330a2b1f1cf09430598e5d006998933702b` | `865b8a967d6af5d96fd4bbe09a50bf53ea880e211eb315645877db2002d5b79c` |
| RingLinearFarConnector | `ac18b1d97cdea28312417f20c00f1c701d9b0717c3fe919f9b4c3e4edb24b0b1` | `ef1f833d7588884754e66fb08adc63d3a51a418dc87f7d47631b3e712a86e602` |
| RingInteriorChordPacket | `7fbd2ae3ae465c89a29bf9d122351143e1fd877cc48bb4eb7ccd496144c750a2` | `6bd8dcea3e7e4019ea65aa032d842de659cda9f2b168c434f7e552481566f36f` |
| RingGeneralRimConnector | `1e1311e95f2a34325ff2b6b72e6e1b6c73912bdd40fe62d2441fa3997cd61497` | `4861f9188d6a720fc45e164cdc1a7ed5a2909205b3c3cf6103164b864ea9a83d` |
| RingLocalWallTwoArms | `43ffc1203ee6ef72b1f06a4972bcb259aca70ea86344e7916d7283ced1320796` | `e2c43f5fd5fd96f8187a35d29a45af424a3da9aa44fe990a8a3cf0ebd2d3cf6b` |
| RingLongShortArms | `d3b3c0a3760d0a18e6370fb2727c9013ec5b1ea03085c984ecb046d6aac0681c` | `cf1536ad1dc39aa203ffe0ad97127df6f5e65f372790b5eedb1ddc2f40cf6934` |
| RingLongShortPrice | `6016adce8cfa1a9ff009a863f4a993ab11eb12258883cd39e72cb53dc80cea8f` | `65966e21062887dab8e6a927ca20a11a0edd7cade127454f4b7d50b8b766e614` |
| RingNearMissRecurrence | `9d72666bfee72929dc35451b9ceae1100c4c38721bd543fb36a7c7f9c26590aa` | `a8efde1a83189567f3d9d04b9d454b2284b94c2d906a514a28b41f5f610fa269` |
| RingScaleUniformSpare | `d81bfdbe02776f83a9c50c703033fdf0fb9f1b8e5a5d9d8b21776d0867ad6d19` | `36ebec2161c4a244ee44ed761c009b706ab572bf26b42ab58f260d54d5429e71` |
| RingColoredRimPackets | `852d9dd152cf784a9d6a3771458cfd423da075afda76d4010ef03f75a0222fb2` | `c3066942c6de57a81feeff203f0a3f28a64f6b0643eba4c451eb7b5b8b9cd9eb` |
| RingDyadicPacketBudget | `d218e44c137496f3795ec753c754f053dca0eb5fcee121f4c605f965dd64260b` | `e0701c5253caa3248193ba734156a53bf5d71e2969e0e604f44caa313cc9603b` |
