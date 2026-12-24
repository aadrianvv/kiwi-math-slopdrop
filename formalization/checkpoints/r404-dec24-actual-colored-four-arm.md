## R404: actual multicolour four-arm upper price and critical block marginals (partial)

`OrdinaryArms.four_box_covered` extracts one of finitely many cyclic landing-edge words from every two-open/two-closed pivotal box. `OrdinaryArms.four_word_power` trims each word to disjoint, coloured paths between the actual inner and outer hexagonal coasts: this uses DGLZ’s unrestricted polychromatic P4 upper bound (arXiv:2205.15901, equation (1.6)), not a false identification of nonalternating words with alternating A4. The encoded source estimate is explicit. Separately, `AreaProbe.true_marginal_weight` and `arm_coarse_product` put reference block coefficients back on the actual critical marginal and retain the rare-event factor. The unchanged circle/landing-order supplier sources are included so the checkout is independently replayable (union of 210 local imports). This does not yet verify the full #7 claim.

## Native validation
Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; the native strict runner used `-DwarningAsError=true --error=hasSorry`. The table records source and matching compiled object SHA-256, with dependencies checked by the runner.

| Module | Source | Compiled proof object |
|---|---|---|
| Dec24OrdinaryRoundArms.lean | 3ecb29d2e6fa040497bafee98fa8a628eb248b726e58204711a206eb7f479e46 | e86e864fae9d0f68abe6da44ea1edfba2359e612c67657d6e14bc503d022d6f6 |
| Dec24SortedAxialPaths.lean | 63b529dc1eef19e8bc00b9d506dc4d3ab9dd0de203e6d416800576461f12e26c | 685b458819ad32067bb5afefbbc89ed409636184987b57074637235d6b0e2431 |
| Dec24GPSFourBoxWords.lean | 44e78fbc864516f3acb3dc35d87932db6ac87b5c83055b6c790cc6080444116c | 56840d27b73b5010f96994ffe684a6991ff8540da6eae01b3972c77ecdd165e8 |
| Dec24PhysicalDiskCircles.lean | b22af94277f8f92362cead6a7de488d451b5776c9338eedea96fe51aaab1f31e | 423f253076ab1dc9d2585e66fd69452fbc72e528e2df9b4713fe3ded8d15050b |
| Dec24DiskBoundaryCoasts.lean | 865571701b33617d751d49af516911a20c7c7860239e6d10451482437c3ef31d | 8fc35ae2834edf5a22b2756f483d414a37627a38c8a172b8d712bed5eae7e257 |
| Dec24GPSFourCircleTransfer.lean | 9675f51c2bb8b179dda89f382ed067992c7c541702c3b5f1e0d395e8a1235d1c | fa87e1faeae98a30a53c411ee0750f1346cc6e9202c90f1c77b8a711249a41a9 |
| Dec24GPSActualMeanMatching.lean | 91fb74f2e71e88c72dc38e862e73a107134d0b43539572e1c0210bda438f4c1a | 340eb26b2cd8bdc2acf76c2c481e5fb6b62e6d90ce48fc22f0baa76c43e8140f |
