# Two wired colors are exactly four ordinary whole-board connections

The native `round_wires_are_four_contacts` identifies the two opposite wired crossings with four ordinary one-color contacts to the core's shoulder, retaining cyclic outer mark order. No punctured domain, independence, separate disjointness or inner endpoint ordering is assumed. The proof uses the actual marked triangular domain, finite Hex alternative (including touching tiles), corner/cap control and a first-visit prefix of the path. Separate `whole_panel_bounded` localizes all four witnesses via elementary full-plane box-arm decay, not a diameter bound on the region itself. This checkpoint distinguishes these verified deterministic and measure bounds from the later join to the exact switched probability and from the still-open uniform two-mesh conformal comparison.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingFourArcPatch | `69df2190bdcd7a4905f1b4d93b90b09d2aff5bb7e3de0d3eb3f3d906b7c7bed5` | `3cf7b3e8f0613fb23688401ed9553b072e78c6953442cbbd9d4eeaebe4fadb6a` |
| RingFourArcCircle | `0d319314dc97b2df40d608c1b86f4c4bbb49d7c9a07f408ce336910e15fe2922` | `5aa87b4634b429a21fe5964a713cf6443517d24f7b0837c2409507b6487a5fb7` |
| RingPhysicalHexAlternative | `567184578b76969c2171db5258d4d2566882140a93f1c3a2cb1bfe01ae7bb202` | `bbac0ebf43edce0079dca9a03425b51f6c3907d04aa420d1539566ea92bfb20e` |
| RingColorContinuumWalk | `8a82683242836eaf5dc0101f53121f4be557f3c7bd1a4cc1a495bae5ffd3ef4a` | `5c6db633251872c979bd18baea45108e3834409162595a3247c8171c3a365ed3` |
| RingMarkedMosaic | `3c3d9bbb1189845a5221a397759b980d88e30c9cb5d4484e8c9a7559d66500c7` | `365ed91b06b4327485686e79f5e3dd72e8243454d5b4a1ca274afe20a74a1ca6` |
| RingClosedArcSeparation | `18ff83288ae0cc337914e041b13c74653ca92b6e27a243bcf73d971dabd8f6fd` | `36989601ec399ad9af61d93e756d301b91dfef2ce986fcc761f5a7c8f1341742` |
| RingLostArcContact | `f61720874dcec8b1ed0f41ce9802c9d4912d0fd24c005834b29160c240971712` | `dd15878e7beba87e4d31f00396e14ac533bb3b5e73dddc3019f887ef7331c3b7` |
| RingClosedBankTiles | `92e60c01185be001c8cbf52a7317cd6de84a71e545441b2575d033bc232b354f` | `02b12a22e86bf9ea6ead3824dfdb697d50a1520d5c08d30dd785b0e45458a270` |
| RingPaintedEndpointCharge | `6158c577210c2c1d5cbedd6d0f9337d609df9ea85749dbba9c3447d2e2414fa9` | `33a31dc4b55d2ef67f7d46c8f716a10b58db54c92f539b9acce97ae11681be8a` |
| RingPaintedArcTrim | `fd5e1c1aac1cda1084b6226e621090b7cb648f38f269eca795eec57fc82b77de` | `6b02b8d754ad4044acdb1d0783bd7c84d5add7edec6414e977cf651383fe52d5` |
| RingWiredLocalization | `a6d564fe11c70be5bd681425184772001c6ca7473bcd2da9067f1a87ff745ef3` | `65b26142922bbe871fdda5a43c03dc076bbbf97fc817942e34ad7cc009a53b9f` |
| RingDoubleWireLocal | `439b14334be4365934b41b055800424d1b31cdf7ed1a3fa2debd6ab21c0f2797` | `08d4c3e4419e8a3a62b7fcc5a07c7118f13a7ae4ad17e0ca441d0f307e103970` |
| RingFourPlainContacts | `0f4138bce95e4159fc24e3860b64f4a66d2c62d5fd38ab16a9f363a5861230bd` | `0f52414383d6e2e6b6794ec13d5210101b1ce93051364ab3ce2964e3bf89690f` |
| RingActualPlainArms | `5e9a50b577b07df8b2505dba2a3a2522ee0a65dd2e77399ec09563d2586c3c2c` | `dd8a83e52efbb462e47a943f74716edf0209175ead96b92f9b49f8aafe4eea08` |
| RingTruncatedContacts | `95a0028cc267db55d4be403e07cfe64ed31066afdbfad61be936c7475ab6003d` | `15f1356010ef027746183b8d4d01abe63c481c733783e8129413a075a2bec76a` |
| RingBoundedProbability | `3cdc8defaf942f0ebaba516aef030e5ad5e6ff2a21b5c19dd2fb6509fa7200e3` | `5da3bad6053382aab16fcc32f730efdc8a22135eed3f5feaa94c330351d6cc2a` |
| RingArmFlipPrice | `ae3c62a6331e1d4c7d53c0c44f0d896214671708fbf33a40c0137334c5eb8426` | `99ef5c25e70dbb6649d6082db1462ee1ab25a47666d1532583479c1228187f0e` |
| RingTwoFourPrices | `534fce6dd5aeb10749c5d7de0a1b2c1fec0dcdc9cf043d6b8554fdaf12dba1d0` | `98477d7cbf3cfb88bc08e692256a4ad1a46780e1d1aa3e512c88c48f9f68d834` |
| RingEightTipPrice | `bf628fcbd0ce1b92175fab21e089679ab6c3eaad20867596579812f1d0a12a03` | `4bdd8a5a272c280f7d00666f93dd91c1f1476def6232584f3b1ee2c508e643e4` |
| RingDualMeshWindows | `3949f0f9faf1515daa85fdeeee10f6eaad8c101df6116642acebe1e6f521a523` | `67e1d447e7913e9e59b0cbfba678e5fd4c06a830c455345bae7cde7bb36f1ce9` |
