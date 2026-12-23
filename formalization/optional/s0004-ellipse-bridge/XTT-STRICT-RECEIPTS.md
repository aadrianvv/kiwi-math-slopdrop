# S0004: strict receipts for the pinned external Alexandrov–Fenchel port

These are source, object and compiler-output fingerprints for the verified subset of the [45-file isolated 4.35 port](XTT-4.35-PORT.md). All original sources and the required attribution are pinned there; no third-party theorem is claimed as new. The source checks include the deterministic 4.35 changes recorded by that recipe. Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; strict command per module was `lean -j1 -DwarningAsError=true --error=hasSorry -o <out> <source>`. The six inherited rows are identical copies of source/object pairs with exit-0 receipts from the earlier isolated strict run. All other rows are freshly recompiled: source, object, log and hashes of direct imports and their objects were independently matched before inclusion. An empty successful compiler log is expected for ordinary upstream sources without print commands. Only the named import-and-print query outputs below are **axiom** traces. This is not a claim that the Kiwi ellipse theorem is strict.


**45 of 45 isolated upstream modules have strict artifacts in this snapshot.** The ordinary-AF theorem uses 44 of them; the other is Blaschke compactness for the later global equality argument.

|Module|Check|Strict exit|Strict log SHA-256|
|---|---|---:|---|
| `AFEquality.Support` | inherited identical | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.Geometry` | inherited identical | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.MixedVolume` | inherited identical | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.Extrusion` | 01:29:08 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.Continuity` | inherited identical | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.BlaschkeSelection` | 02:00:17 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.Statements` | inherited identical | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.MeasureUniqueness` | inherited identical | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.Approximation` | 01:24:09 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.PolytopeFormula` | 01:27:13 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.SimpleSupportFan` | 01:33:17 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.Auxiliary` | 01:38:11 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.SupportDetermination` | 01:42:15 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.SupportPerturbation` | 01:42:38 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.SupportLinear` | 01:43:00 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.PolytopalDifferences` | 01:39:40 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.Translations` | 01:39:06 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.CenteredTests` | 01:39:48 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.FixedPencil` | 01:41:06 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.LineMeasure` | 01:41:10 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.FacetInduction` | 01:41:17 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.FacetChart` | 01:41:31 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.FacetWeightsAll` | 01:41:36 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.FacetNormals` | 01:43:05 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.FacetReindexing` | 01:43:15 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.EqualityCriterion` | 01:39:28 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.Degenerate` | 01:43:22 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.PolytopalInequality` | 01:43:54 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.SignedFacetMatrix` | 01:44:21 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.FacetMatrixRows` | 01:56:46 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.FacetInterior` | 01:56:53 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.RadialApproximation` | 01:57:01 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.Sufficiency` | 01:57:07 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.PolytopeReduction` | 01:57:14 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.PolytopalFacetChart` | 01:58:03 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.FacetVariation` | 02:00:09 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.UpperAreaComparison` | 02:00:35 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.StrictMixedMonotonicity` | 02:00:41 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.PositiveFacetMatrix` | 02:01:04 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.TightPresentation` | 02:01:17 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.SimpleFacetChart` | 02:01:26 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.FacetConnectivity` | 02:01:37 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.SimpleChartInequality` | 02:01:47 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.PlanarInequality` | 01:33:56 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `AFEquality.OrdinaryInequality` | 02:02:01 UTC, 23 Dec 2026 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |

## Exact input and object fingerprints

These hashes identify local objects; object bytes from another installation or path need not be identical. Direct-import fingerprints can be reconstructed by selecting the rows of each module’s direct imports in the [dependency table](XTT-4.35-PORT.md).

- `AFEquality.Support`
  - Source SHA-256: `9eebc28e114a7eb9dfd3b2f88314d54c7bd1f10b41274e2de4542288195ecbed`
  - Object SHA-256: `be82a2e31bd869589826119aad4bbb051b250cd7c158e43cc08d6cd21caf5646`
- `AFEquality.Geometry`
  - Source SHA-256: `12f276d5f57c51d3bdbabf9f35778c0dd8ccd4b3f518bb8bbab78471ff68626b`
  - Object SHA-256: `2ac28cf57480169ad1dcc96a0c6f5bfcfe5bf524414520dba52a69bbcfbac6d4`
- `AFEquality.MixedVolume`
  - Source SHA-256: `3ce1e700e3e1c1327e0a6e89c4d4a0b6f3589a8a56d4977276e6b39360ec66af`
  - Object SHA-256: `c4d047feef3f3574040855f74e752f335a1594b07803c92b286419a74034fcd0`
- `AFEquality.Extrusion`
  - Source SHA-256: `e5ededcf6151492381a1bc8c07a3cf7135a64534e7c6a559915a2902ba670742`
  - Object SHA-256: `cadbde620acb23a03cc99a4d9ea872befb34bb59f997d2d773082bdbb4772269`
- `AFEquality.Continuity`
  - Source SHA-256: `92b48ccf691265213c1b4321ecafe06014bee9568e27255f00b1b457d77d715e`
  - Object SHA-256: `953c11bb60e35c6f702f8814a613ae724d03c2b8c4853248f8368a0254b0817a`
- `AFEquality.BlaschkeSelection`
  - Source SHA-256: `44a0d3d40967655cff0fa03e46b6ac5ab97d41f180c2cb3487d4adf9e87f536a`
  - Object SHA-256: `8e23f5939feb8aabc338ac51e38c532f651e5c82c989f7cb02aefbfd22d15749`
- `AFEquality.Statements`
  - Source SHA-256: `5ed7e090d6749332125c88c993b5daf0563768b9ac016202cbd13d59c9b7fa51`
  - Object SHA-256: `50b09f6bf38575f908de73c9ec25768e9307478c93956c97c6eaff1bb9b72f10`
- `AFEquality.MeasureUniqueness`
  - Source SHA-256: `3463cbdda97f852a93626b1193233c483c2cf625e5e1b294ec8215bebb0bf09a`
  - Object SHA-256: `fd20a383af345d47377c347dd471ee8a5137879f1a37111e8d6cc40e7fd68b74`
- `AFEquality.Approximation`
  - Source SHA-256: `e26dbeb906bab9a6f2df61c20ec9f15a1db2334a8bd013da2dbc18b92ec5a61e`
  - Object SHA-256: `729ae50b081c7be3a5fcdeb992dfd4b7562cb562eeac5142f7d04265dc0243c4`
- `AFEquality.PolytopeFormula`
  - Source SHA-256: `86ad59904c1584e021a2669a647714040004ff192c562d0c21066901e94610ab`
  - Object SHA-256: `03d3f667a1ada3c21027863a1ff2ed0c29838c280783a8f736b1ae18bdaa60ee`
- `AFEquality.SimpleSupportFan`
  - Source SHA-256: `cb76efff61939939a2e2a9daf2052050a7dd18ff1960e7f4fa09e42c2b651824`
  - Object SHA-256: `e85fd63ba479c347fa99c864c37ce50f6543a0cc89d2deafdb5d56896511933d`
- `AFEquality.Auxiliary`
  - Source SHA-256: `c42f6739f473fca527751dabc957fb0e750b7b4bc8ea492f741ae63e90d105f0`
  - Object SHA-256: `f3636f37a79c6b504d37da5bbc1fe178e93d127e8363f4c43bb0b1ddf9b41d09`
- `AFEquality.SupportDetermination`
  - Source SHA-256: `15a51f51c2f8c5f5feddd68bde52fd7eebc930e6fa4c3475917ec7c26aa710f9`
  - Object SHA-256: `1417bfa503fd0878d6b0319e8850c148c61a42a6f89a501327141b51a40d13b6`
- `AFEquality.SupportPerturbation`
  - Source SHA-256: `694db64f44093eb59bc759dbe39e47b0f42c28a0a91986b6932859d12d3a49fb`
  - Object SHA-256: `ae99111879230b5610476083b5c317fec141afc273985f4a63bb0136b2d4afe8`
- `AFEquality.SupportLinear`
  - Source SHA-256: `500ea8f59f05647ccf67b1fafa9cc696400e5c30c087d1149518edb527a74bf2`
  - Object SHA-256: `470393329cd2e92daf77fac6b26c1c694ededf8a76af0ca900a932114984b6e1`
- `AFEquality.PolytopalDifferences`
  - Source SHA-256: `ab933cf73f84fed8196d2cae71d524374f650ed150f77aa0d84f98ab6422ad57`
  - Object SHA-256: `c7853a664e21ae24a0bc7d21181854bd4ec0718895fd8c34e3e8daa5998ab8f7`
- `AFEquality.Translations`
  - Source SHA-256: `e950e962a6c5cd6af948d542634b7f1d7ee7e1152e06bf21b0758fadae279e84`
  - Object SHA-256: `c1cd1723326210bc49105594bb68d700a79fcb97021622f4c6b6973ce60c7bff`
- `AFEquality.CenteredTests`
  - Source SHA-256: `b855835354f0fe363fb97037aea23494cd58d62d146ba6bee1f875866edc4673`
  - Object SHA-256: `fff90041b9527e00f025c14ff033c85e892f53538526bfdfa2f4428882dc67b3`
- `AFEquality.FixedPencil`
  - Source SHA-256: `e5560df271b9a68d607b287a99ea9f2c76c36a658beb265606e134b38e7c0a93`
  - Object SHA-256: `16088c91079057d559bfae0aff78bda904c8122c69d05e5430d34bd4c8028fec`
- `AFEquality.LineMeasure`
  - Source SHA-256: `c2d42a4973e45549de08cba4d5aeaa6d11c95566bf9692126f1d173f7638d76a`
  - Object SHA-256: `d305973cb2d25a5e916d36de643ec20a143d1a5a0606b51a2522e2c04d459fea`
- `AFEquality.FacetInduction`
  - Source SHA-256: `50bb221eaa965452a14770866620f41ec954b23ad672d94b20fa7cb88249b424`
  - Object SHA-256: `c9ec2a4ea97c12186d260cc9239a54088cd91d084c9d899748755ec582a2d940`
- `AFEquality.FacetChart`
  - Source SHA-256: `5ff7e23b876feea6b83e1eb1eb2a0694bcdd26e28493526504e259d7cb69b32f`
  - Object SHA-256: `40b4e7f32dfe7a5c2924468c57cba0fafc0e3bd3d7ef888a69f98fd03208a266`
- `AFEquality.FacetWeightsAll`
  - Source SHA-256: `1773e086da156a9cb91580a39f4a88eaf7dfbebfdcdb47acf62fb811306988dd`
  - Object SHA-256: `811d88f541684c4eb8a6b76edc944ee2ca627cb0a6c250aa4db22153b0b111ff`
- `AFEquality.FacetNormals`
  - Source SHA-256: `47e1f89dd6940cce0b1a6aa752189969c90cc77ddd8c630b3f59183ab8b6fda7`
  - Object SHA-256: `955bbb89e27d3e8923f4a6392a80556ede7ac62cdfe787caa5ed4570007dfe24`
- `AFEquality.FacetReindexing`
  - Source SHA-256: `434da76450e354bdd324d11daeff5de104c920c04eb6f56feb0dc9bbc2f1aa93`
  - Object SHA-256: `856cc7c6673e4a9b009491b24204395c74fbe67b76706118bc3a09b20a1ad024`
- `AFEquality.EqualityCriterion`
  - Source SHA-256: `93188f3d04078676ce6f4d2690ed6e1f0afbbeeeeabb393647ef69ba5838f167`
  - Object SHA-256: `0af1b27deea28b3cd5d379f03a5ea3c0612df6dde9a7358aa70301d6bd765281`
- `AFEquality.Degenerate`
  - Source SHA-256: `83372684d6af30121b2288f56960727926c6eafb9dc631e00c1ac1d801c2036a`
  - Object SHA-256: `16ab0c70fc048976f2f35856e3977390da04b66247aa6f41d82ff5a57e4dd3ad`
- `AFEquality.PolytopalInequality`
  - Source SHA-256: `18f3e886cc694ef966a6aee04e242b402d5b8602e246f49d068a2495861cd619`
  - Object SHA-256: `a38b779b862b7ee2af934c9b48e3919242ce7a002dacba49b2299a4c62b26480`
- `AFEquality.SignedFacetMatrix`
  - Source SHA-256: `5dbc38653ab37e62a12e67f92c1b6beaee85eb1186a2f6a67ec01e0068aa352a`
  - Object SHA-256: `ca6dcd116f1829198c3f1ec704002195744b73e42619d6aa09c4ef0ee76801b6`
- `AFEquality.FacetMatrixRows`
  - Source SHA-256: `679f590e9792ffd384761d95ab4acca1c5fe66d7108389e3a1297925dd7e577c`
  - Object SHA-256: `c8e4c1ea41135b81ba8a796d1e161fb3ff88b3416fee5af2f7032ead54300b3d`
- `AFEquality.FacetInterior`
  - Source SHA-256: `1fb6e699af46fb4068f9547b052a606e3f13a93edc8788645cdf97fbcc4c7276`
  - Object SHA-256: `96ca60aae2e9bdeee04a3cba1bb1ce696967ebd6c1824433207a6938377f16b5`
- `AFEquality.RadialApproximation`
  - Source SHA-256: `68cc834d81cd3de1270fb9d8211120b348398d2fee51ec7ce1acea053092e832`
  - Object SHA-256: `ca4db813d4606b996c9dcafaf11aaa95691462a73d3fc66933e1ab66a34977fd`
- `AFEquality.Sufficiency`
  - Source SHA-256: `a0109a694499cff865cec53544d208751da17b69d8dc65d1f03c031ffa84159d`
  - Object SHA-256: `596d33d98481d86af2fe4bd1e0c2ad7a5d83498df75f6e004035b6efd58aeb3b`
- `AFEquality.PolytopeReduction`
  - Source SHA-256: `cdf7d330823d106ee7fe323632a496ace1f41965a3a35edd02076dd07a168006`
  - Object SHA-256: `6ef43057192864053077c83b0df38851171ba89d06aa56d18d470c3c835d0460`
- `AFEquality.PolytopalFacetChart`
  - Source SHA-256: `d0b152011c4308593499876f51dc8d88633398e50584dc6c49fc693a14ff84b4`
  - Object SHA-256: `afa82962ca5d56537c4f18d4d42180c2757a449624c891229ebe07d08ebc6f92`
- `AFEquality.FacetVariation`
  - Source SHA-256: `97a4de82988a5c3ff8fee37c1ba9d78a4865b4f70cebaecd34c6b1461cda830f`
  - Object SHA-256: `07ac3596cd49c81dec0b37b26006e5d1acfeb083393d489573f058067997ed96`
- `AFEquality.UpperAreaComparison`
  - Source SHA-256: `f642d52ce81ca3f1dce6ae8dccffd05ab34277a3915a386bbd46922d2b5b6b47`
  - Object SHA-256: `9814cc63edb7b561d73414d8fa745cece4cbaad97f94fb636802e23b23cd0479`
- `AFEquality.StrictMixedMonotonicity`
  - Source SHA-256: `7044cead27f13b18c39e1e0037b107d6e3358409502a012b0b27290bf0b378d8`
  - Object SHA-256: `5fa6ef40e2bf8e859895860bcdee10a8f40460b0333beb80e09eab1c0ef8fe8a`
- `AFEquality.PositiveFacetMatrix`
  - Source SHA-256: `a4993d6c27bd2572b59c88e7960a681af7e3601e36b218901174ff17b8101283`
  - Object SHA-256: `fe7adc2d6f837b968ff8950abe014175229834f8036f0b38f891228cb5555a0d`
- `AFEquality.TightPresentation`
  - Source SHA-256: `b7d5ac01aa4502c99d4d8f3eef0b29e47fd02659821082511a17ee45fce48442`
  - Object SHA-256: `64ea900a65b61a87eba5f4d4d57119857151a9c46ebd8d3ac6acbf94c1a1e75c`
- `AFEquality.SimpleFacetChart`
  - Source SHA-256: `875995a04eb11b19f5bf8a6665a0353595450d294c7f5374b9ad2ac50b53443b`
  - Object SHA-256: `9d7efe2f8ff0283caf29c1e7a9aff6d4015ceccdba5c39182d1f39a20d3d3ebc`
- `AFEquality.FacetConnectivity`
  - Source SHA-256: `546114d915f8a0fe8ecc03f68c1b746891e6162b33f411fabcc909352188ce83`
  - Object SHA-256: `30b83d53f8383a91222ebbd5e6adec145fd00b79ae810f84b781383e867d9f26`
- `AFEquality.SimpleChartInequality`
  - Source SHA-256: `34b42aaa777a9e6b7305a9d06d5def3b36cfb31dbf9d918d201d797415d0f99d`
  - Object SHA-256: `8b8a67b0926180ecb61b1fe462b6174641a341908c6e5fa27b84d51ea05109a0`
- `AFEquality.PlanarInequality`
  - Source SHA-256: `2785dec4b607be8995a839ae2161c6643298e34a38727318206cbad8ab3786b0`
  - Object SHA-256: `daf499847b02db05d481310884fc99074d095c491160d87e7105e23eed7876fe`
- `AFEquality.OrdinaryInequality`
  - Source SHA-256: `727f1cb2fc4c05861d7d0cbd82a0b2bf07b2f31794cc149da2e08181cb70be23`
  - Object SHA-256: `ec2fb1ae062073077e1e8369ae5a6f8140daca0a1bba83fd31ea5547153337f0`

## `PlanarAudit`: strict exit 0

Query `6953e8473f7c5a3bad3ece1ffe1d97ae8c5c6b8083fb120504c0160559cfb924`; original output `0d84b615d811e99becde4713a01fd0bd5117c0b32782a4309a69aac93d2ce947`.

```lean
import AFEquality.PlanarInequality
#print axioms AFEquality.Planar.alexandrov_fenchel
#print axioms AFEquality.Extrusion.mixedVolume_axisSegment
#print axioms AFEquality.Extrusion.alexandrov_fenchel_segment_three
```

```text
'AFEquality.Planar.alexandrov_fenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.Extrusion.mixedVolume_axisSegment' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.Extrusion.alexandrov_fenchel_segment_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `FacetAreaAudit`: strict exit 0

Query `9cbf143e7172ad0498a7631cbf90ba1cba6b25ba0adff4fe09614abf620d65c4`; original output `9ec8bd65e16ddf4e35f508cc2c69210045922f21f72a7e7957eef5ab37d60e25`.

```lean
import AFEquality.FacetInduction
import AFEquality.EqualityCriterion

/-! Independent strict mixed-area existence and mixed-volume identities audit. -/
#print axioms AFEquality.existsUnique_mixedAreaMeasure
#print axioms AFEquality.mixedAreaMeasure_represents
#print axioms AFEquality.mixedVolume_mono_of_area
#print axioms AFEquality.afVolume_perturb
```

```text
'AFEquality.existsUnique_mixedAreaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.mixedAreaMeasure_represents' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.mixedVolume_mono_of_area' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.afVolume_perturb' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `AFEndpointAudit`: strict exit 0

Query `7880f6b748425098f04d1010e709a824812a380dfa4334ec4dfed3fa7cc371cd`; original output `e186207f16364a92b3c3eb39661339b7ebd0e331805670092c38803474970c85`.

```lean
import AFEquality.OrdinaryInequality
import AFEquality.EqualityCriterion
import AFEquality.Extrusion

/-! Independent end-of-port audit, not part of the upstream source. -/
#print axioms AFEquality.alexandrov_fenchel
#print axioms AFEquality.mixedAreaMeasure_represents
#print axioms AFEquality.mixedVolume_mono_of_area
#print axioms AFEquality.afVolume_perturb
#print axioms AFEquality.Extrusion.mixedVolume_axisSegment
```

```text
'AFEquality.alexandrov_fenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.mixedAreaMeasure_represents' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.mixedVolume_mono_of_area' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.afVolume_perturb' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.Extrusion.mixedVolume_axisSegment' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `SelectionAudit`: strict exit 0

Query `468acf7379c15b0863168afd53680893b11420c3276a7bd5e4868ed9bc936fc4`; original output `83b6d0bf579d0acdc3b31ec13f306f1a4f68c9c991fc240c950e28ebd1307f46`.

```lean
import AFEquality.BlaschkeSelection
#print axioms AFEquality.isCompact_bodies_subset
#print axioms AFEquality.isClosed_bodies_containing
```

```text
'AFEquality.isCompact_bodies_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.isClosed_bodies_containing' depends on axioms: [propext, Classical.choice, Quot.sound]
```
