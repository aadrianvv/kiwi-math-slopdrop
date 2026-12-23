# S0004: individually strict Kiwi bridge receipts

This ledger covers the narrow Kiwi bridge modules with a strict exit and a source hash in their own compiler receipt. It is not the whole mathematical chain and not an ellipse verification badge. The independent [iid kernel audit](../s0004-ellipse-iid/S0004-IID-SOURCE-DRAFT.md) records the ordered-sample, orientation and disintegration modules; the [XTT port](XTT-4.35-PORT.md) records the external AF dependencies. All rows here used Lean 4.35.0, single-file `-j1 -DwarningAsError=true --error=hasSorry`. For each row the source SHA in the exit-0 receipt matched the exact present source and a nonempty object was present. A printout for one named theorem is not a trace for every declaration in its file.

|Module|Strictly covered step|UTC time, 23 Dec 2026|Source SHA prefix|Object SHA prefix|
|---|---|---|---|---|
|`SubsetVolume`|Exact Lebesgue volume of the actual selected chain as coordinate projection.|01:29:43|`1e2136514fab52`|`360881e32003ac`|
|`ConvexChainBody`|The chain is a genuine convex body, with its Euclidean volume, positive dilation and Minkowski addition.|01:29:47|`6843d5799f6d72`|`77af85510eb3dd`|
|`AFInterpolation`|Scalar interpolation of an adjacent-AF row; this is not the geometric AF inequality.|01:29:54|`8ce68b51f4822d`|`55e048bc26a5f2`|
|`SelectedCluster`|Convergence of the actual averaged complementary selected-chain sum at coalescing physical knots.|01:33:24|`6caf6d57db46b4`|`e2756c4a77a711`|
|`S0004FibreData`|The shared physical endpoint plane and actual selected-assignment mass.|01:30:01|`9c77f4c32180da`|`3d4d99fda56fb7`|
|`S0004PhysicalCeilings`|Integrability of the common-endpoint physical rectangle assignment integral, before any AF comparison.|01:30:40|`4f4dad7dfab894`|`5e14ed4c8c07e5`|
|`S0004BoxAxis`|Actual one-coordinate projection/extrusion formula on projected bodies.|01:39:48|`149a1c0c5361cd`|`8416046df53ce2`|
|`S0004BoxPolynomial`|Repeated genuine coordinate-box volume expansion.|01:40:39|`6d7a18eb1826a2`|`ee6a3fad00fab8`|
|`S0004DoubleBody`|The Euclidean product embedding, Cartesian volume and added coordinate squares.|01:41:37|`dc6c3f0fa5b415`|`670b58997569e9`|
|`S0004SquarePolarization`|Combinatorial square and diagonal finite-difference extraction with exact factorial.|01:39:51|`a31f6b8f47c827`|`9e4cfc07a1f368`|
|`S0004PolarizedProduct`|Actual normalized mixed volume equals the physical complementary projection/chain assignment sum.|01:41:55|`10ddb6650c9547`|`d16c561678fa97`|

## Full evidence fingerprints

`SubsetVolume`

- Source SHA-256 `1e2136514fab52ca862eea60dd66d35be356674e1534d3995d106b8b236f34f5`
- Object SHA-256 `360881e32003acc547131f205f1b60854e1ae15135e3059ebed474025df9f74a`
- Original strict compiler receipt SHA-256 `003a08fa6297849ce1ad8d5aefca72f16681dd69e2f5b948bb4a3e1057253423`
- Named axiom audit: `KiwiLean.S0004.projectionMass_polygonal`; each printed only the standard axioms.

`ConvexChainBody`

- Source SHA-256 `6843d5799f6d72bd575e801549f770372cd6c28a4f667a0c8684f46900e346e0`
- Object SHA-256 `77af85510eb3dd920949d07da14296500846c73f44e0a1b2d71bd082a5a61ed6`
- Original strict compiler receipt SHA-256 `52fb5ad6cfbc744049d1ad96b36ca98a8682d79a9158d00aab93219758112c74`
- Named axiom audit: `KiwiLean.S0004.volume_polygonalBody`, `KiwiLean.S0004.polygonalBody_add`, `KiwiLean.S0004.polygonalBody_smul_pos`; each printed only the standard axioms.

`AFInterpolation`

- Source SHA-256 `8ce68b51f4822d0caeef6e1cd500806a4bd33aad6a96f808fce07ad045a07b7e`
- Object SHA-256 `55e048bc26a5f2a3c4b20507f0af4ef8d4fb93d56e64fd86c6a10ffb876e85ac`
- Original strict compiler receipt SHA-256 `21cb89ae30a13edb86fdd77dcaf8829c4dedc26354485d7353ea2f728ddddcc0`
- Named axiom audit: `KiwiLean.S0004.logConcave_geometric_bound`, `KiwiLean.S0004.adjacent_AF_interpolation`; each printed only the standard axioms.

`SelectedCluster`

- Source SHA-256 `6caf6d57db46b4beb62753850f29be04364eb57d5d74b8e6f9d0a8b164cd886d`
- Object SHA-256 `e2756c4a77a711c8ddfb1beecd457686e73fd6d80f01eaa34644273de81738f5`
- Original strict compiler receipt SHA-256 `fda6978d256492dda3af8358f0961b5449c6c289bd64ab038970542aea6a2e93`
- Named axiom audit: `KiwiLean.S0004.tendsto_averagedCluster`; each printed only the standard axioms.

`S0004FibreData`

- Source SHA-256 `9c77f4c32180dab599a7026b8841a74f6c2140c2df98cb257e34a7a9c514a464`
- Object SHA-256 `3d4d99fda56fb7bc3b8bec5a155b62365f223855f7704aa2752f5ff4cf37f68f`
- Original strict compiler receipt SHA-256 `818149cb648aa2a72b694d651c0ece6a14119f265451433b8b0b510c80222278`
- Named axiom audit: No explicit axiom query in this source; the claim here is strict compilation only.

`S0004PhysicalCeilings`

- Source SHA-256 `4f4dad7dfab894fd951c45dc2f7c9e592461806159978b84aced4f318c85a91e`
- Object SHA-256 `5e14ed4c8c07e55b6e65abd3a59d6c8e5e9ceb1bdeb9aa8ab25321dfaf44bea7`
- Original strict compiler receipt SHA-256 `b817aeffb8f3584fe7678600017f86751764ef58c78cfaf86e33dae8e73d9f6c`
- Named axiom audit: `KiwiLean.S0004.rectAssignment_integrable`; each printed only the standard axioms.

`S0004BoxAxis`

- Source SHA-256 `149a1c0c5361cd8ebcf9243021d823a910f65ff825cb524f5612b3c6732ad683`
- Object SHA-256 `8416046df53ce2a114d8b3600046fde29696d51343cea69622fa623765068668`
- Original strict compiler receipt SHA-256 `fee1ac3023b33a48749118a3628c98fc04766a2ee4878bddb22e4d9f472c5a0f`
- Named axiom audit: `KiwiLean.S0004.projectionMass_segment_insert`, `KiwiLean.S0004.projectionMass_segment_outside`; each printed only the standard axioms.

`S0004BoxPolynomial`

- Source SHA-256 `6d7a18eb1826a20a5508bf517b3fef1ee7317773a2edf44494655303fbc0b053`
- Object SHA-256 `ee6a3fad00fab85cb13e6ff1cdabf7791222ab709273c6282b5e9a8a9db6c9e0`
- Original strict compiler receipt SHA-256 `69b09e0257334e2316505ad94b2a840470cf5ab4090f0872e8a3e798c067db07`
- Named axiom audit: `KiwiLean.S0004.product_box_polynomial`; each printed only the standard axioms.

`S0004DoubleBody`

- Source SHA-256 `dc6c3f0fa5b415bb3df909746ae4b365a674c880dc92164d3c446cbec3d59efd`
- Object SHA-256 `670b58997569e9b7172c460a7f9682122b0bb1a25f1b85ad24879080eeaa136b`
- Original strict compiler receipt SHA-256 `9b332b7c5375cc5ae7e85eb95c4a6696e22b92e9843a852bc9e542ec445c251f`
- Named axiom audit: `KiwiLean.S0004.bodyVolume_doubleBody`, `KiwiLean.S0004.doubleBody_addBox`; each printed only the standard axioms.

`S0004SquarePolarization`

- Source SHA-256 `a31f6b8f47c827a938602dcda27dad0be2bf84ff8e57f943b966978964916f45`
- Object SHA-256 `9e4cfc07a1f3689e64a7b6a55a883984a632b002af7e79fd85b5ed7d3edb22a0`
- Original strict compiler receipt SHA-256 `b5b6a379f500020a081977c4b43fbdbc06f92b8e44636c7da0fd3a7d3d51ac55`
- Named axiom audit: `KiwiLean.S0004.squareDifferences_assignments`, `KiwiLean.S0004.diagonalDifferences_assignments`; each printed only the standard axioms.

`S0004PolarizedProduct`

- Source SHA-256 `10ddb6650c954756f56fc6d7ecdd6136f45448f559bb1ee200cb612fa848e2d9`
- Object SHA-256 `d16c561678fa9757813d3ebee02956fb0d01a7fcb06ce007d322602d87cd456e`
- Original strict compiler receipt SHA-256 `df119bd1ec3ed9b4c968ebcfb2f8038d45fb75b8043d36aa916c6f8485be4f54`
- Named axiom audit: `KiwiLean.S0004.chain_assignments_as_actual_mixedVolume`, `KiwiLean.S0004.mixedVolume_polygonal_product`, `KiwiLean.S0004.mixedVolume_product_squares`; each printed only the standard axioms.

Unless a successful separate final audit is shown, neither the finite physical AF inequality nor `Global.planar_ellipse_convex_position` is established by this ledger.
