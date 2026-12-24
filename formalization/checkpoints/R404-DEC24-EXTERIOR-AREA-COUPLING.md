# From the conditioned circuit coupling to a remote-block mass estimate

On the original Bernoulli lattice, after fixing any positive-probability record of the exterior and conditioning each of two domains' wired sets to reach the central disk, the expected occupied mass on a smaller block differs by at most
`q^m × P(critical open arm to 49ℓ) × (sum of deterministic site weights)`.
For multiple specified sites the error contains the probability of *all* corresponding fresh arms instead. This is obtained by resampling the common interior once after the coupled circuit searches; it does not pretend the conditioned sites are independent. The unweighted entire block configuration also has one total-variation bound uniform over all its events. The coupling uses the stated RSW and planar geometry inputs. The general finite conditioning lemma averages positive-mass exterior records without a factor for the number of records.

Separately, a direct path detour proves that a distant observation of an actual GPS hexagonal cluster hitting the physical circle cannot see an enclosing open circuit's interior; the circuit need not itself hit that circle. These are parts of the far-box argument, not yet the far-box estimate for two physical circles, a proof of the whole GPS area theorem, or a full R404 verification. The physical observation-field adapter now checks both original finite-site weights exactly. The reservoir-frame estimate is deterministic and holds for every positive mesh.

## Native validation
Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; the native strict runner used `-DwarningAsError=true --error=hasSorry`. The table records source and matching compiled object SHA-256, with dependencies checked by the runner.

| Module | Source | Compiled proof object |
|---|---|---|
| Dec24GPSActualReservoirFrame.lean | 625d6559cefb8df873225a91d8be8ae77ceb622d0290f9b96f4600ddbc0e46ac | 29e081f93fd7ce967b0175ff3979b17611dc487e8f078caa072415716ab9c69f |
| Dec23FixedSignedDataset.lean | 202ea6effa7622b44a485345457cab5d879b269a90bd6e8c9a064fdd134d5913 | f49fe0e7664cb63ddd8ff9a7e4448865e822cd7d0f243be9b5be380d90c20af6 |
| Dec24PhysicalCriticalWeights.lean | 36dc6c4161a93cdda2ffa23cc85b2f2857ee14762a91d2f95743a75ec6ba5e3f | 6297ee162c148cff5eee8c18250725639e3f3760ceb21f05b8cc7e65b218b4e9 |
| Dec24GPSPlanarChart.lean | 92df8bbf29981f625d310e90d0011fe01053394d773378fe383b0319ebc4165d | ef692c12161cd0ccf91ceb227a41878c56a2759a00a93f06016528cb6b06a45c |
| Dec24GPSNamedCell.lean | 0e1019cf8d2a1c388bcaae459de1a21ec8df1dbd715175031fd128c30dfebbbf | 9108dacc001eb25b69e40fbbe3be2450f938884c0a034b4db91b3c2b1b8bc099 |
| Dec24GPSBlockOccupationMixing.lean | 9211ab7f10c7a0cae3a33f71a412ea93ed1a9937a3b050d710442f83a57040d0 | 1f40d3c74d8912b6da74e18df23f2a78ad7ee9a07ddd43a11e67cc18441db3dc |
| Dec24GPSExteriorConditional.lean | 32b7e2157776b3f6f1ea4391434c7479acc0825a61966c93dd243facbb261a35 | 3d68e6cef425ee25a185edfefdc67cf4ca34da6194317bcfd4c47ba489683bb6 |
| Dec24GPSRelativeOccupation.lean | 7af54f13eee6eaedcf45ee7de258aa67d7a1b6266e14d0e454e30be225406609 | d5fe4472579d75b3ea6adeccca81f07c5ee0e1f641471cc01a6ace55efe54bcc |
| Dec24GPSExteriorRefresh.lean | dede06e06f13a8382fab7c122a28d045913e83269ba5659ed4e4df83c92a1fc4 | 630106eabc72fdee7bb3e9f6effd5c23b84aa4621193d8d9cf9e0c4f84ee8c8f |
| Dec24GPSRelativeBlockMean.lean | 2e044bcc69b7fe76e825f2fb1f468d2bdad13afa64355fb59168b439c1da0cd5 | e1e4de43bde12d4ed4f887c661c54265f8b058fe45f4b3c008f87fb666064dec |
| Dec24GPSExteriorBlockMass.lean | c4fcf93c8be402182a3cbabaa5aa9d3d094257b9139c67509ddb39704ec26439 | c73bc601239707cff570230e131cd335598d1d0fe9ab80bfc92c67ab4fda4236 |
| Dec24GPSRemoteEvents.lean | 84204840874444bfffef5aecf9806137e32a1ac6ad9d63bd8ac74815c7d59e6b | 8d67cbe2f95bb1ad426f023ad07931781585da2b2565b70828cbb218d07de7f8 |
| Dec24GPSRemoteCircuitShield.lean | af0964d7536d1fe24ed7c182382c37e65d5f938917bf5d46fdf49e78adafbca5 | dd16ae51fda535788ee00b77f48e1fd3e0397ae7c3477c385981f07fab84cc51 |
| Dec24GPSActualCircleShield.lean | 65df2f47ce740f321095347051db99e071838b92a19c1bc18ec76dcc34837579 | ed129a85748954ba6604a2239179b072254caae15bb677863d6856d6158d47cf |
