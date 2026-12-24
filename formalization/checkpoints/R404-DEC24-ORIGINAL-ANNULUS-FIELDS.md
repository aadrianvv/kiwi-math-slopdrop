# R404: from the true open annular measures to the critical weights

The single-annulus input is exactly the original GPS (Garban–Pete–Schramm, arXiv:1008.1378v5, §§2.2, 4.1, 5.2) joint convergence of the critical crossing state and the area measure: centres strictly inside the open inner Jordan curve, with the connected cluster reaching the outer circle. The closed- versus open-inner discrepancy was eliminated pathwise for each actual cell of the two decks; on the limiting measure the compact cell frontier has zero mass almost surely by a first-moment proof. No boundary-continuity and no independent-coupling premise have been inserted. The state and both weighted fields can now be assembled from the individual laws, with a different measurable limiting area graph at each original deck centre. This is the opt-in source-layer development for rank #7, not a fully Lean-certified rank.

On the deterministic area-construction route, the single-site occupation comparison is proved against the whole reference domain conditional only on reaching the inner disk, retaining the remote Borel record and a fresh short-arm factor. For the genuine (not wired) planar circle hit there is a pathwise sandwich by the two concentric wired regions whose radii differ by four lattice units, and a physically defined exterior record for remote hits. An independently priced absence of all separating open shields is controlled by a geometric power from critical annular RSW. This does not yet prove the GPS area theorem: in particular the far-pair summed second-moment/block error and its limiting relation to crossing records remain. The full signed cluster-size profile also needs further inputs.


## Native validation
Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; the native strict runner used `-DwarningAsError=true --error=hasSorry`. The table records source and matching compiled object SHA-256, with dependencies checked by the runner.

| Module | Source | Compiled proof object |
|---|---|---|
| Dec24ActualGPSWeightFields.lean | d4e53127fe86f72a533f04082fbe14c69905f9d59fd21c116ed28443a29c06c4 | 7be6d527a3d2e7a8aa12ed996f86909b620a319ade8a946fdb251fda4ea7750e |
| Dec24GPSOpenFiniteWeights.lean | bd3bce2ccf3c40305ef3b17d6e89120c1b29378b853d4fa02d909740396f2503 | 1d15e11e8ad48630df5f68511e5b012a1e6b9791a80c4ec5afef3a60b3802a19 |
| Dec24GPSRemoteSitePrice.lean | ce067715af08d25b008affe034849ff3514012babf1f26cac2295adadde3afed | 832c9ff9a11be19bc5f3db6c12d32bb6a060bb179caaddf561a8febaeb3002d4 |
| Dec24GPSRemoteReference.lean | cb9f4d916c58e64f00d941229ea257e42f205fc88000e913f0e03bf0d730337d | 558e58d7b85cef2271acabbdfac7c8035a52111cb9e17c28160c6b44f9493648 |
| Dec24GPSActualWiredSandwich.lean | 4d7a03782bd0e5477acf19b55109114f56bbf410be065ce41b13d042d923ff7d | 308e4c85a9bd8dd99b6dfeb62ffd9f41df28dc9844e140a5a63dac3f2b7e27d9 |
| Dec24GPSActualOuterRecord.lean | 9150838a1355479faa7534e006fe4fef23b82299de551c25dd05a3a4c913b464 | 15ad4a514589ad7cf60e09761298f973903ff265777884439bf53e38bceda8d7 |
| Dec24GPSSeparatedShields.lean | b3053a357d043181d75c9b082cc6e6e7e2bf40f8f825478bdb8cb7cfc95fcce5 | fa099d4f57316e5ffed0eea729ba2d3b8f8e31c23a4f82cf44890789283e0cf5 |
