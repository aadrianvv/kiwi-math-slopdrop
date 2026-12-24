# R404: open-annulus cells and conditional occupation comparisons

The critical cluster-area observation in [Garban–Pete–Schramm, §§4.1 and 5.1](https://arxiv.org/pdf/1008.1378#page=68) uses centres in the **open** bounded complementary component, not a closed disk. `Dec24GPSOpenFaceInside.open_annulus_reads_actual_fixed_cell` proves that on the particular clipped half-open deck cells, the literal strict and closed choices have exactly the same mass for each configuration: the physical margin places every contributing centre strictly inside the open component. It does **not** identify the full finite measures. `Dec24GPSFixedFootprint.fixedGpsTile_frontier_ordinary` identifies the actual clipped frontier as compact and Lebesgue-null. Together with the previous first-moment result, this avoids a covariance or boundary-mass hypothesis for the finite cells.

`Dec24GPSWiredPatternCoupling.whole_pattern_total_variation` compares the conditional laws on every measurable event of the **entire** wired occupation pattern of a block in two finite triangular domains. A successful shared circuit followed by the same iid interior refresh makes all these bits equal at once. There is no sum over block sites: discrepancy is bounded by the probability of one failed circuit. This is a consequence of the rank-16 circuit machinery, not a claim that independently chosen outermost interfaces coincide. `annular_failure_polynomial` supplies the exact elementary geometric-to-power conversion with finite scale rounding. The area L² approximation, the full limiting profile, and any whole-row Lean check remain outside this checkpoint.

Also repaired the previous all-at-once Voronoi proof (same statements) by importing its two individually checked pieces, restoring the fixed Cartesian deck and the literal critical GPS weights downstream. No changes to rankings or `main`.

## Fresh native receipts

Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; strict warnings, no sorry. SHA-256 digests are shown to make the exact inputs and native objects distinguishable.
    
| Module | Source | Native object |
|---|---|---|
| TriangularShortcutVoronoiNeighbor.lean | `4f5e28c186a14252e61dfd826514d4c92e5da615f3d59ab77ed35f65882b6787` | `b80a0335d4a5104c5cca38000e4d7e8d19502a4a08af50657c2d7fca89347843` |
| Dec23FixedCartesianDeck.lean | `1b7b12b76ace95f33e6189e68b901a3597da6de18546ce19a86c6cc0ac524593` | `487c3275d9e2132863a832a675cd1e890ba025dd21f6041843a3ac736bbc4c4c` |
| Dec23FixedGPSAreaCells.lean | `5571c813e8b98f410e4e42488e37118671258458b7351260c4f497142025d93a` | `37076b388ab82276163f928cff30ce21aa96fe17715ee59a009894a9289224d4` |
| Dec24GPSCommonMarginal.lean | `e27e1330799d50d327daaac569cc177aae47ca994c53cd03b2f4b0b1e48e92ea` | `4af51fe7606f2ea51dff573a341b3957c9a757113f7b2f7f7f1645f13d0419c7` |
| Dec24GPSOpenFaceInside.lean | `3dc9a58098e894c21b17c8b5bdad659c39febf0f7b4f8df51000274eec51c054` | `b7661f05b9936c1912f0fc15d9bfbe2c01b39a6e46bd766fb2d52705642fd5ff` |
| Dec24GPSFixedFootprint.lean | `e84f02b84c02c5de83222a9c20cefb63d4bf0ce5fce2d187c5854f6cc0688ea9` | `0377f86fe035bfa8b6718e992539b078adbee5f6d7a7ee96a4cd0bc6b2be570f` |
| Dec24GPSWiredPatternCoupling.lean | `c95380b0c4091a9de888e602901d115a058460a857ea23a4fb4eda83c0d1810d` | `f859a2521adf0378f8698abba15e302d9cae8dbd03263233f241191c8a732b24` |
| Dec24GPSAnnularQuantifier.lean | `f917628b864faaede2dc7da1c143f1b587982aaa2828add01f3c8536434a3dfa` | `8937b30ec237a97033cc53e5f3859c3c146e807ad0e2fa1ff6932fe8ca1dec19` |
