# Top-50 continuation on work-lean
## 26 December pause for Dot

The last replayed checkpoint is `532b4fb5b`. [Pending modules](dec26-pending.txt) lists 371 additional files in dependency order with local build objects. Rerun strict checks and kernel replay before counting them. The replay script still covers the earlier checkpoint. The [draft patch](dec26-drafts.patch) contains 19 interrupted sources without current build objects. Apply it from the repository root in a clean checkout with `git apply formalization/checkpoints/dot-integration/dec26-drafts.patch`. Skip that step if the untracked originals are present.

* **#7 R404** has 128 pending modules. See `DriveBlockAtlas`, `DriveInsetResult`, `DriveExchangeAdaptive` and `DriveOutsideArms`. The open steps include unrestricted mixed one-cell reads and four-arm bounds under adversarial recoloring. Three Drive drafts are in the patch.
* **#15 S0003** has 37 pending modules. The Newtonian ball formula and two-ball increment passed replay. The 12 Newton drafts target `Newton.offset_capacity` for `Newton.FirstOrder`. The geometric killed-process representation and tail window integration remain open. Dot’s separate work through `0ac7f8e30` is unmerged. In a test copy only, the finite-set `covered` in Representatives and GridGumbel was renamed to `sampleCovered` to avoid a collision with Coverage.
* **#33 S0047** has 206 pending modules. FiniteVerifiedRanges covers 43 of 55 finite degrees. The remaining degrees are 26, 27 and the even numbers from 46 through 64. The patch contains four interrupted checks for 27, 46, 50 and 52.
* **#42 S0009** passed fresh replay of all 124 files. The audit is on main at `69279361e`.

## Earlier handoff

The 25 December integration includes Dot’s `3314bc867` and the natural-coordinate proof published on main at `738c7e7c3`. Both entries tied at #34 are complete. Prioritize #7, #12, #23 and #33. The record below describes their earlier state.

* **#7**. The compatible sources from `06ad100fa` and four further modules from `984f4647b` use the existing disk declarations. The last module is [Dec25CorridorOpenArmPrices](../../KiwiLean/R404/Dec25CorridorOpenArmPrices.lean). All ten recovered modules now pass strict compilation and kernel replay against the shared imports. The event names `Rim.radial` and `Rim.rings` must stay qualified. The alternative disk and R398 strip file splits on the side branches are compilation aids. Keep a single declaration owner.
* **#12**. The [Gaussian draft](../../R007-DRAFT-STATUS.md) adds 35 source files from `08a7b1023`. Files already fixed in dot-lean take precedence over earlier draft versions. All 35 recovered R007 sources now pass strict Lean checks and kernel replay, with repairs documented below. The two actual lower-floor and narrow-classifier files on the earlier root draft were superseded in dot-lean.
* **#23 and #33**. The Kac and split-square branches through `d2c12c3ee`, `6ee5cc08f` and `3c3b63644` are already represented in dot-lean.

## Branch audit

The [25 December snapshot](dec25-tips.tsv) records all 54 live `dot*` heads. Compared with [the earlier snapshot](tips.tsv), 42 hashes match, four moved and eight names are new. No Mistral or DeepSeek heads were selected.

The first two flags record equality with the old tip and ancestry of `e720ab048`. For each tip, the last four columns count Lean files added or modified since its merge base with `514ca2d7a`, then partition them by comparison to `e720ab048`. A different blob includes edits such as corrected imports and later proofs. The 13 absent paths are eight alternative R398 files from `a9ef51c86` and five alternative disk core files from `984f4647b`. Those branches split existing declarations to speed compilation.

## New intermediate theorems

Run `bash formalization/replays/check-dec25-progress.sh R404 R007 R033 S0047` from the repository root. Each argument can also be run separately. S0047 checks the reconstructed Saxl and TauCeti sources against their pinned hashes. For offline replay set `SAXL_SRC` and `TAUCETI_SRC` to their source directories. The TauCeti reconstruction needs `--include-lr`.

* **#7**. [Local attachment](../../KiwiLean/R404/RingRoughAttachment.lean) controls both colours simultaneously over incoming paths and boundary marks.
* **#12**. [Paired exit transfer](../../KiwiLean/R007/OrdinaryExitPairTransfer.lean) handles two observations on moving meshes.
* **#23**. [Suffix prices](../../KiwiLean/R033/SuffixPriceUnique.lean) suffice for uniqueness of two invariant sequence laws along cofinally many cuts. [Common boxes](../../KiwiLean/R033/CommonPrefixBox.lean) give the required minorant.
* **#33**. [Direct](../../KiwiLean/S0047/EnlargedTwelveResidualDirect.lean) and [twisted](../../KiwiLean/S0047/EnlargedTwelveResidualTwisted.lean) allocations handle the twelve residual profiles for the bounded case.

## Second proof checkpoint

* **#7**. [Interior determination](../../KiwiLean/R404/RingRoughInteriorPrice.lean) works simultaneously for the deep repaintings. [Conditional price](../../KiwiLean/R404/RingRoughConditionalPrice.lean) separates the outer-shell error from deep probes.
* **#12**. [Integer minimum](../../KiwiLean/R007/OrdinaryExitMinimum.lean) and [permanent sign replacement](../../KiwiLean/R007/OrdinaryPermanentExitMinimum.lean) compare late decisions under the permanent sampler. Several retained draft dependencies needed corrections. The endpoint distribution and the final partition constants are still open.
* **#23**. [ReverseContinuumBox](../../KiwiLean/R033/ReverseContinuumBox.lean) proves a uniform overlap bound on the entire reversed half-line by Gaussian positive association. [ReverseCuts](../../KiwiLean/R033/ReverseCuts.lean) deduces uniqueness from invariance and cofinal physical cuts with likely good suffixes. Establishing these hypotheses for the candidate limits remains necessary.
* **#33**. [Integral packing](../../KiwiLean/S0047/EnlargedTwelveResidualPacking.lean) supplies the matrix or layout in the residual range. [Optimality](../../KiwiLean/S0047/EnlargedTwelveResidualOptimal.lean) still requires the reduction and transfer interfaces.

## Third proof checkpoint

* **#7**. The [compact comparison](../../KiwiLean/R404/RingRoughCompactSharp.lean) reduces stability to comparisons in chart disks. Domain charts and the comparison hypothesis remain inputs.
* **#12**. [One fixed exit mark](../../KiwiLean/R007/OrdinaryIntegerExitCap.lean) approximates all late integer comparisons, with an arbitrary dependent entrance test.
* **#23**. [Finite tests](../../KiwiLean/R033/ReverseTests.lean) exhaust the half-line. The [weak-limit estimate](../../KiwiLean/R033/ReverseLikely.lean) controls bad tails given finite-window costs.
* **#33**. The [index-12 classifier](../../KiwiLean/S0047/EnlargedTwelveHighClassifier.lean) bypasses the exceptional-pair table. [Thin columns](../../KiwiLean/S0047/EnlargedTwelveFreeColumns.lean) supplies the direct Hall cuts.

## Fourth proof checkpoint

* **#7**. The [fixed-panel reduction](../../KiwiLean/R404/RingRoughFixedSharp.lean) separates physical replication from the remaining comparison of positive probes.
* **#12**. [Reading the entrance](../../KiwiLean/R007/OrdinaryEntranceCapRead.lean) and [rounding](../../KiwiLean/R007/OrdinaryEntranceRounding.lean) control a fixed initial interval of the original sampler.
* **#23**. [SignedReverseTests](../../KiwiLean/R033/SignedReverseTests.lean) bounds the conditional probability of a failed finite test by the sum of the cut-height cost and the radial tightening cost. Both signs share the same conditioning event.
* **#33**. [High placements](../../KiwiLean/S0047/EnlargedTwelveHighPlacements.lean) and [optimality under support hypotheses](../../KiwiLean/S0047/EnlargedTwelveHighOptimal.lean) remove the index-12 classification assumption. Physical support and the high-nonhook reduction still need to be discharged.

## Fifth proof checkpoint

The replay list now covers the entire 35-file R007 recovery and the ten corridor files. For the partition drafts this includes fixing the scope of gap definitions, making countable index types inferable, restoring the measurable section identities and resolving strict lint failures. The original source-stage notes describe the earlier draft state.

* **#7**. [Countable panels](../../KiwiLean/R404/RingRoughCountable.lean) reduces the two remaining inputs for this approach to domain charts and joint probability limits for a countable test family.
* **#12**. [Permanent upper bound](../../KiwiLean/R007/OrdinaryPermanentOuter.lean) gives a geometric tail beyond a raised wall. [Joint integer caps](../../KiwiLean/R007/OrdinaryJointIntegerCaps.lean) retains both ends. [Positive observables](../../KiwiLean/R007/PositiveRawCapObservables.lean) covers shared external randomness.
* **#23**. [Physical path laws](../../KiwiLean/R033/PhysicalPathObservation.lean) realize the shifted low-frequency path on the original probability space conditioned on both signs. [Weak limits](../../KiwiLean/R033/SignedReverseLimit.lean) have good suffixes. [Uniqueness](../../KiwiLean/R033/ReverseLimitCut.lean) still requires invariance, the prefix representation and the corresponding weak limits at cofinal cuts.
* **#33**. [Row chains](../../KiwiLean/S0047/EnlargedTwelveRowChain.lean) construct Littlewood–Richardson tableaux for the index-12 case. The [index-10 bound](../../KiwiLean/S0047/EnlargedTenWideWaste.lean) controls waste at the end of the packing.

## Sixth proof checkpoint

* **#7**. [Coupled observations](../../KiwiLean/R404/RingRoughCoupledSharp.lean) reduce the sharp profile to chart data and countable joint probability limits.
* **#12**. [Ordinary Gibbs equivalents](../../KiwiLean/R007/OrdinaryGibbsEquivalent.lean) give one positive constant per limiting heat ratio in (0, 1] for every permitted sequence of thresholds. [Removing the wall](../../KiwiLean/R007/OrdinaryWallLimit.lean) controls the approximation uniformly. The [positivity argument](../../KiwiLean/R007/OrdinaryWallPositive.lean) uses the lower bound for the unshifted event.
* **#33**. [Wide tableaux](../../KiwiLean/S0047/EnlargedTenWideActual.lean) and [flexible reserves](../../KiwiLean/S0047/EnlargedTenFlexibleReserve.lean) cover further index-ten cases.

## Seventh proof checkpoint

* **#12**. [GraphicalLeadingConstants](../../KiwiLean/R007/GraphicalLeadingConstants.lean) proves the **two single-partition equivalents** in [the companion](../../../results/enumerative-combinatorics/r007-graphical-partitions-and-dominance/equivalent.md). The theorem `graphical_and_conjugate_equivalents` takes no hypotheses. Graphicality along even sizes and conjugate dominance along all sizes both have leading term C n^(−θ/2) with the same C > 0. The independent two-partition equivalent and its ratio to graphicality squared remain open.
* **#7**. [Plate coupling](../../KiwiLean/R404/RingRoughPlateCoupling.lean) uses an exact average over finitely many centre colours.
* **#33**. [High maps](../../KiwiLean/S0047/EnlargedTwelveHighMaps.lean) supplies the surjections for the index-twelve high cases. [Signed transfer](../../KiwiLean/S0047/EnlargedMarkedRegularTransfer.lean) uses the regular cyclic level and a band constituent.

## Eighth proof checkpoint

* **#12**. [Almost everywhere convergence](../../KiwiLean/R007/ExactRankedAE.lean) of the scaled double area prices to a kernel nonzero on a set of positive measure suffices for all five limits. The polynomial bound and the integrable majorant are now separate theorems.
* **#7**. [Plate tests](../../KiwiLean/R404/RingRoughPlateTests.lean) use deterministic guard patterns and single-centre component counts.
* **#33**. [Index ten](../../KiwiLean/S0047/EnlargedTenSecondCorner.lean) includes the second corner. The contraction manifest now also reconstructs the RepeatedColumns fragment needed for band detection. The 51 pinned OpenAI source modules were reconstructed and hash checked.

## Ninth proof checkpoint

* **#12**. [SharpComparisonOrder](../../KiwiLean/R007/SharpComparisonOrder.lean) proves matching upper and lower bounds by positive constants times n^(−θ) for comparability, and by positive constants for the ratio to graphicality squared at even sizes. The theorem `graphical_limits_and_comparison_order` takes no hypotheses. The proof combines a [compact late limit](../../KiwiLean/R007/ExactUniformLatePrice.lean) with two independent copies of a [low box](../../KiwiLean/R007/ExactStationaryLowBox.lean) of full order. Only almost everywhere Cauchy convergence of the local double prices is needed in `ranked_of_side_cauchy`. The [weighted measure](../../KiwiLean/R007/ExactWeightedNonzero.lean) has nonzero mass in any weak limit.
* **#7**. The [gate criterion](../../KiwiLean/R404/RingRoughGateSnapshot.lean) now uses individual deterministic painted path events in place of component counts.
* **#33**. [Signed band](../../KiwiLean/S0047/EnlargedTenSignedBand.lean) and [marked transfer](../../KiwiLean/S0047/EnlargedTwelveMarkedSigned.lean) connect the physical representations to the row cases. The new contraction pins extend RepeatedColumns and include WordContents. All 52 source modules reconstructed against the upstream pin.

## Tenth proof checkpoint

* **#12**. [One weak limit](../../KiwiLean/R007/ExactRankedQuarterLimit.lean) for the weighted quarter-cut law suffices for all five limits. The three coordinates in [the orthant test](../../KiwiLean/R007/ExactQuarterOrthant.lean) are the tolerance, sum of the two centered areas and their difference. Take the first area minus the second, since the slope event is evaluated on the swapped pair. [Outer](../../KiwiLean/R007/OrdinarySlopeMarkedOuter.lean) and [middle](../../KiwiLean/R007/OrdinaryRetainedApproximation.lean) estimates work with arbitrary additional observations and bounded slopes on the √M scale. The [entrance approximation](../../KiwiLean/R007/OrdinaryIntegerEntranceCap.lean) tolerates thresholds growing as √M. Convergence of the whole three-coordinate law is still open.
* **#7**. The [angular estimate](../../KiwiLean/R404/RingRoughNetStable.lean) uses unpainted path tests. [Shell observations](../../KiwiLean/R404/RingRoughBareSnapshot.lean) retain only the padded guard.
* **#33**. [High cases](../../KiwiLean/S0047/EnlargedShortSignedHigh.lean) reduce to levels 8 and 9 and the short arm seeds. The [index-ten reduction](../../KiwiLean/S0047/EnlargedTenResidualSigned.lean) isolates the narrower cases.

## Eleventh proof checkpoint

* **#12**. [Weak convergence from orthants](../../KiwiLean/R007/ExactWeakOrthants.lean) reduces the five limits to mass and tightness bounds for the damped measure, plus convergence of ordinary orthant masses. This works even with atoms on the faces. The [layer integral](../../KiwiLean/R007/ExactQuarterLayerLimit.lean) handles the damping.
* **#7**. The [raster comparison](../../KiwiLean/R404/RingRoughRasterSnapshot.lean) now uses unpainted path events throughout, plus a centred face-arm witness and a marginal upper bound.
* **#33**. [Index ten through radius nine](../../KiwiLean/S0047/EnlargedTenThroughNine.lean) establishes both signed multiplicities for the high nonhook cases in this range. [Index twelve](../../KiwiLean/S0047/EnlargedTwelveHighActual.lean) now uses the certified short-arm seeds and requires regular levels 8 and 9.

The next 24 modules prove convergence for every fixed upper orthant in #12,
bound the damped mass and negative slope tail, and control the retained
area sum. In #7, Rim.road_bracket gives the radial price bounds using
two-terminal paths. In #33, EnlargedShortOptimal gives the unconditional
index-12 optimum and the index-10 optimum through radius nine.

## Partition equivalents

[PartitionConstants](../../KiwiLean/R007/PartitionConstants.lean) proves
the full #12 statement, including the ordered probability and both ratios.
The proof of tightness combines the negative slope estimate with truncation
of the area sum and the last contrast. See [R007 scope](../../R007-SCOPE.md)
for the replay covering 1,158 local modules. Only that dependency list
and release records belong on main. Keep the research branch separate.

For #7, [RouteSnapshot](../../KiwiLean/R404/RingRoughRouteSnapshot.lean)
reduces the conditioning limit to domain charts and two couplings for
ordinary paths. For #23, the reverse pulse estimate controls the modulus
of continuity. For #33, [DepthThreeComplete](../../KiwiLean/S0047/EnlargedTenDepthThreeComplete.lean)
reduces the outstanding index-10 cases to the second depth. These three
ranked statements remain open.

The next checkpoint has 363 distinct replay targets. For #23,
[ReverseJointLimit](../../KiwiLean/R033/ReverseJointLimit.lean) gives one
subsequence for the entire history. The cumulative paths tend to zero
at the remote end, which identifies each suffix from the row differences.
[ReverseFreshBoundary](../../KiwiLean/R033/ReverseFreshBoundary.lean)
proves that the compact proposal tests have null boundary. For #7,
[AtlasSnapshot](../../KiwiLean/R404/RingRoughAtlasSnapshot.lean) reduces
the angular tests to axial path observations. For #33,
[LastProfiles](../../KiwiLean/S0047/EnlargedTenLastProfiles.lean)
extends the index-10 proof through radius 15.

## Dyadic convergence and large split squares

* **#33**. [The large-size theorem](../../KiwiLean/S0047/EnlargedAllOptimal.lean) gives an optimal split source in every degree at least 65. [Degree 15](../../KiwiLean/S0047/FiniteAtlas15.lean) is also checked. The remaining finite degrees and the separate staircase statement still matter for the ranking.
* **#23**. [Dyadic convergence](../../KiwiLean/R033/DyadicSymmetricConvergence.lean) identifies the joint conditional limit of both reversed sign histories. The next step is to remove the restriction on the endpoints.
* **#7**. [Mesh transfer](../../KiwiLean/R404/RingRoughMeshTransfer.lean) reduces the approximation argument to integer path probabilities. The convergence of those probabilities remains open.

## Real cutoffs and bounded changes of measure

* **#23**. [WindowHistoryConvergence](../../KiwiLean/R033/WindowHistoryConvergence.lean) removes the restriction on the lower cutoff. Bounded changes of measure that eventually preserve each fixed prefix update have the same limit. [PhysicalTerminalConvergence](../../KiwiLean/R033/PhysicalTerminalConvergence.lean) transfers convergence to the four original Gaussian paths under the symmetric wall.
* **#7**. [BankSnapshot](../../KiwiLean/R404/RingRoughBankSnapshot.lean) reduces the angular tests to rectangle events. [BankClean](../../KiwiLean/R404/RingRoughBankClean.lean) allows simultaneous choices of levels avoiding any given countable set.
* **#33**. Degrees [16](../../KiwiLean/S0047/FiniteAtlas16.lean) and [17](../../KiwiLean/S0047/FiniteAtlas17.lean) now have optimal split sources.

## Signed terminal paths and separated rectangles

* **#23**. [SignedLaplaceFour](../../KiwiLean/R033/SignedLaplaceFour.lean) gives convergence of all four terminal transforms including negative frequencies. [SignedLaplaceLimitContact](../../KiwiLean/R033/SignedLaplaceLimitContact.lean) rules out compact contact with any continuous threshold. [WindowMarkedMixing](../../KiwiLean/R033/WindowMarkedMixing.lean) handles extra selections on low frequencies.
* **#7**. [WallSnapshot](../../KiwiLean/R404/RingRoughWallSnapshot.lean) reduces the angular convergence problem to separated rectangular terminals in a domain with a square removed. These path probabilities remain to be proved.

## Split-square checks through degree 19

For #33 the full [degree 18](../../KiwiLean/S0047/FiniteAtlas18.lean) and [degree 19](../../KiwiLean/S0047/FiniteAtlas19.lean) character checks have passed strict compilation and kernel replay. [FiniteSourceNorm](../../KiwiLean/S0047/FiniteSourceNorm.lean) justifies omitting zero entries from the source character certificate.

## Graphical partitions published and terminal mixing checked

R007 is on main at 3bf9da300. All 1,040 new modules passed the isolated strict build against the 118 unchanged project dependencies. The endpoint passed fresh kernel replay. The release includes the full 1,158-module manifest and hash audit.

For R033, physical_terminal_mixing permits arbitrary measurable decisions on the first k blocks in both orientations. It proves asymptotic factorization for the four actual compact polynomial tests. InitialPrefixMark covers finite coefficient events with atoms. SignedTerminalFloor gives a lower bound for the signed limiting test. For R404, the rail induction now supplies access and leaf observations. All new modules in this checkpoint passed strict compilation and kernel replay.

## Joint limit on one subsequence

The R033 theorem polynomial_endpoint_cluster provides a single subsequence and a single initial law for every measurable pair of finite coefficient tests and every compact terminal interval. The terminal law is invariant and has no contact. This does not yet identify a unique initial law. PhysicalTerminalFloor and the first splicing bounds address positivity. For R404, the rail snapshot now reduces to joint leaf prices and a stable quadrant pattern. The new files passed strict checks and kernel replay.

## Actual compact Kac tests

R033 four_disk_approx replaces both actual small-disk polynomial tests at once by one common Borel cylinder for all sufficiently large degrees, even with an atom at zero. The proof combines a geometric tail, a reflected iid anti-contact bound on compact annuli, and control of the punctured interval at zero. The new physical_compact_cluster gives simultaneous convergence along a single subsequence for every compact cutoff at both ends. PhysicalSpliceLower reduces positivity to the outer annulus. R404 now removes diagonal pinches in the rail snapshot. All additions passed strict checks and kernel replay.

## Interior error and conditional convergence

PhysicalInteriorBound covers the middle annulus at every exponent γ > 3. NegativeLimitInitial reduces convergence for the actual negative-degree event to one-order finite coefficient probabilities and the interior estimate. CenteredLowerInterior supplies the lower comparison using the uniform terminal floor. In R404, the elbow argument reduces the snapshot to a moving Cartesian box. All additions passed strict checks and kernel replay.

## Centered lower exponent

For arbitrary iid centered, variance-one coefficients with a logarithmic second moment of order γ > 3, iid_centered_lower proves a lower bound of n^(-(4β+ε)) along even degrees for every positive ε. Here β is the persistence rate of the stationary sech process. CenteredStationaryLower compares to the actual fourth power of stationary survival with no prefactor assumption. The value 3/16 is still open in Lean. In R404 the two angular reductions now use literal rectangular tests. All new targets passed strict checks and kernel replay.

## Two-sided centered comparison

R033 centered_stationary_upper and centered_stationary_lower now give matching constant-factor upper and lower comparisons to the fourth power of stationary sech survival for strict negativity with full degree. The upper proof adds an independent Gaussian field above the cutoff and compensates it using the finite-window barrier bound. PhysicalEscapeBound controls samples missed by the softened reference wall. UniversalCenteredLower supplies a direct n^(-1-ε) bound for no roots on arbitrary iid spaces. All new targets passed strict checks and kernel replay.

## Universal centered exponent

The [centered iid exponent](../../R033-CENTERED-EXPONENT.md) is now checked for all centered variance-one laws satisfying the ranked moment hypothesis, including distributions with an atom at zero. The result remains partial. The [R404 rational snapshot](../../KiwiLean/R404/RingRoughRationalSnapshot.lean) reduces the angular input to scalar probabilities for a countable class of fixed rectangular tests. The chart and joint convergence requirements remain. All new targets passed strict checks and kernel replay.

## Split squares through degree 21

The degree 20 and 21 certificates and the three-row and four-row reductions passed strict compilation and kernel replay. The general construction covers degrees at least 65. The finite interval still needs further certificates, particularly for taller shapes. The replay script checks the additional finite reductions against the reconstructed external dependencies.

## Prefix convergence and fixed-grid tests

* **#23**. [InitialReduction](../../KiwiLean/R033/InitialReduction.lean) reduces convergence of all finite initial marks to an overlap bound and an approximation after replacing a prefix. [ForwardInitialOverlap](../../KiwiLean/R033/ForwardInitialOverlap.lean) supplies the overlap. [CenteredReferenceRatio](../../KiwiLean/R033/CenteredReferenceRatio.lean) shows how the mark limits yield a strictly positive relative prefactor.
* **#7**. The [raster construction](../../KiwiLean/R404/RingRoughPaintMaster.lean) controls contacts for the moving shell tests.
* **#33**. The [donor argument](../../KiwiLean/S0047/FiniteDonorShift.lean) restores ordinary packets on opposite sides using a smaller solved degree. The finite cases remain open.

## Centered relative asymptotic and segment tests

* **#23**. [The centered no-root probability](../../R033-CENTERED-EXPONENT.md) divided by the fourth power of stationary survival tends to a strictly positive constant. The proof covers arbitrary iid realizations, both signs and leading zeros. The absolute stationary equivalent and nonzero-mean case remain open.
* **#7**. [The segment criterion](../../KiwiLean/R404/RingRoughExactResult.lean) reduces the snapshot and sharp disk prefactor to domain charts and joint probabilities of ordinary path tests along exact integer dilations. These convergence inputs remain open.

## Single-sign conditioning and the degree-22 check

* **#23**. [Single-sign mark limits](../../KiwiLean/R033/SecondMarkLimits.lean) follow by adjoining an independent experiment. The extra survival probability cancels, retaining even the marks dependent on the unused noise. The [escape bound](../../KiwiLean/R033/SecondEscapeBound.lean) controls the part outside the softened window in the presence of drift.
* **#7**. The [average probability criterion](../../KiwiLean/R404/RingRoughMeanResult.lean) allows Cesàro averages in the joint segment tests. The proof still requires convergence of those averages and domain charts.
* **#33**. [Degree 22](../../KiwiLean/S0047/FiniteAtlas22.lean) passed strict checks and kernel replay with its seven certificate blocks.

## Domain charts and both mean cases for Kac polynomials

* **#7**. The [interior map](../../KiwiLean/R404/TileInterior.lean) and [boundary charts](../../KiwiLean/R404/TileCharts.lean) discharge the geometric hypothesis. The [profile](../../KiwiLean/R404/TileProfile.lean) and [shape companion](../../KiwiLean/R404/TileShape.lean) now require only the averaged critical crossing estimates. These include joint events.
* **#23**. [Nonzero mean survival](../../KiwiLean/R033/IIDNonzeroSurvival.lean) gives a positive limiting ratio against the square of stationary survival. The [combined theorem](../../KiwiLean/R033/IIDPrefactor.lean) gives the two ranked powers assuming the absolute stationary equivalent. [Doubling](../../KiwiLean/R033/SechDoubling.lean) reduces the prefactor at an existing rate to convergence of a positive joining ratio. That convergence and identification of the rate remain open.

## Positive leading constants and a single universal exponent

* **#23**. The [stationary equivalent](../../KiwiLean/R033/SechAbsoluteEquivalent.lean) is unconditional. The [iid equivalent](../../KiwiLean/R033/IIDUniversalEquivalent.lean) proves positive leading constants for both means at powers four and two times one universal rate in the interval from 1/8 to 1/4. The [remaining rate argument](R033-RATE.md) targets 3/16. See the [proof guide](../../R033-CENTERED-EXPONENT.md) for precise hypotheses.
* **#7**. The [generic panel criterion](../../KiwiLean/R404/RingRoughFreeMean.lean) separates terminal coordinates from the domain walls and from one another. The joint crossing estimates still need proof.

## Fourier integrals and slit crossings

* **#23**. [Logarithmic integration](../../KiwiLean/R033/SechTraceIntegral.lean) gives $3π/8$ on the positive half-line. The [cosine transform](../../KiwiLean/R033/SechCosine.lean) follows from the complex beta integral in logistic coordinates. The [discrete jump weights](../../KiwiLean/R033/JumpKernel.lean) sum to one. The [scalar decomposition](../../KiwiLean/R033/SechScalarSplit.lean) and [Gaussian column differentiation](../../KiwiLean/R033/GaussianColumnDerivative.lean) address the sign moments separately. The relation between the finite determinant and the rate remains open.
* **#7**. The [connected panel equivalence](../../KiwiLean/R404/RingRoughFreeEquivalent.lean) uses exact factorization on disjoint components. The [joint law for slits](../../KiwiLean/R404/QuadLaw.lean) gives a special case using the common lowest crossing. The general joint crossing input is still required.

## Finite Gaussian identity and the shrinking-mesh integral

* **#23**. The [Pfaffian calculation](../../KiwiLean/R033/SechGridDet.lean) gives the finite determinant exactly. Separately, [the normalized logarithmic integral](../../KiwiLean/R033/JumpLogRate.lean) tends to 3/16. The [walk determinant expansion](../../KiwiLean/R033/JumpLogTrace.lean) and [interior differences](../../KiwiLean/R033/SignGridRows.lean) provide intermediate steps. Connecting these results requires the boundary correction, trace estimates and grid-to-continuum comparison.
* **#7**. The [dilation criterion](../../KiwiLean/R404/QuadDilation.lean) and [slit patterns](../../KiwiLean/R404/QuadPhysical.lean) address the geometric conditions on the common lowest crossing. The unrestricted joint estimates remain open.

## Two more split-square degrees

* **#33**. [Radius optimality](../../KiwiLean/S0047/FiniteRadiusOptimal.lean) proves degrees 57 and 59 unconditionally. The [donor chain](../../KiwiLean/S0047/FiniteDonorChain.lean) and [reachability argument](../../KiwiLean/S0047/FiniteDonorReach.lean) permit repeated transfers instead of a single transposition.

## Degree 23 and the remaining tall diagrams

* **#33**. [The degree-23 atlas](../../KiwiLean/S0047/FiniteAtlas23.lean) certifies the next finite case. [The four-row exclusion](../../KiwiLean/S0047/FiniteThirdTall.lean) reduces the remaining finite verification to diagrams of height at least six and at most the degree minus four.

## Ranked Kac theorem and marked quadrilaterals

* **#23**. [The full theorem](../../KiwiLean/R033/KacLeadingConstant.lean) gives one positive constant per iid law. The powers are $3/4$ at zero mean and $3/8$ otherwise. [The finite-grid proof](R033-RATE.md) evaluates the stationary rate at $3/16$. The final theorem and [stationary equivalent](../../KiwiLean/R033/SechExactRate.lean) report only the three standard axioms. The targeted kernel replay passed. Release requires the separate rebuild and fresh replay of the full import closure.
* **#7**. The [prefix construction](../../KiwiLean/R404/QuadPrefix.lean) extends the geometric estimates for slit quadrilaterals. General crossing prices remain open.

## Three rays · ordered product and phase rigidity

**#36**. [Genus-zero factorization](../../KiwiLean/R406/FactorProduct.lean) enumerates positive roots with multiplicity under minimal exponential type. [Order below one](../../KiwiLean/R406/FactorOrder.lean) suffices. For each partial product the quotient stays bounded on a circle of twice the radius of the next zero. A logarithm of the quotient on the smaller disk controls the remainder and proves reciprocal summability.

For the exceptional-angle functional equation, [phase quantization](../../KiwiLean/R406/FactorQuantized.lean) forces the negative value at zero, simple roots and exact odd multiples of π in order. The [counting estimate](../../KiwiLean/R406/CountAverage.lean) controls the error by $5/7$. [Ordered uniqueness](../../KiwiLean/R406/OrderedUniqueness.lean) and [product dilation](../../KiwiLean/R406/ProductDilation.lean) give uniqueness up to a change of scale. These steps assume the pentagonal equation and growth control. The original classification of angles remains open. Run `bash formalization/replays/check-dec25-progress.sh R406` at the repository root.

## Near-full rhombus crossings and pentagonal uniqueness

* **#7**. [Square prices](../../KiwiLean/R404/QuadSquarePrices.lean) gives convergence for every signed pattern on a common rhombus with near-full opposite boundary runs. The tolerance on the two heights is uniform in the width. Arbitrary joint prices remain open.
* **#36**. [PositivePentagon.unique](../../KiwiLean/R406/PentagonUnique.lean) proves uniqueness up to positive dilation assuming the pentagonal equation, infinitely many positive zeros, no other zeros and minimal exponential type. [Quotient growth](../../KiwiLean/R406/FactorGrowth.lean) uses repeated reflection in a disk. Every reflection of an inner-half zero doubles the central modulus and preserves the boundary modulus. The [first](../../KiwiLean/R406/FactorFirst.lean) and [second](../../KiwiLean/R406/FactorSecond.lean) continuants extend through their apparent poles. [Sector estimates](../../KiwiLean/R406/SecondSector.lean) still require angular growth inputs.

## Split squares · degree 24 and six-row paths

**#33**. [Degree 24](../../KiwiLean/S0047/FiniteOff24.lean) and [the range through 24](../../KiwiLean/S0047/FiniteOffPrefix.lean) extend the finite checks. The [six-row classifier](../../KiwiLean/S0047/FiniteSixClassifier.lean) and [path certificates through degree 40](../../KiwiLean/S0047/FiniteSixPaths40.lean) handle a separate part of the remaining shapes. Both batches passed kernel replay. The full finite interval remains open.

## Vertical probes and folded factorization

* **#7**. [The equivalence](../../KiwiLean/R404/RingRoughBarResult.lean) reduces averaged prices to connected panels with distinct walls and distinct terminal levels. All probes can be vertical with a common length and any prescribed fixed clearance ratio. It remains to prove the joint law in that setting.
* **#36**. [Folding the two rays](../../KiwiLean/R406/FactorTwoRays.lean) preserves order and handles odd multiplicity at zero. [Sector exclusion](../../KiwiLean/R406/FactorAlternatives.lean) derives the angle and pentagonal equation from the order bound and the two indicator estimates. Those analytic hypotheses and the angle range outside the open gap remain to be addressed.

## R404 driver increments on physical domains

The DriveLocal through DriveWindow modules prove the compensated characteristic
function estimate for bounded predictable frequencies, the independent Gaussian
completion and joint convergence criterion, and a deterministic bound for clock
spent in a time window. DriveDomain specializes the estimates to physical domains.
The Gaussian completion fills unused clock and is not a statement of convergence
for the physical curve. The crossing identification remains open.

## R406 scaling limits, Schottky estimates and R404 clock control

For R406, ScalingTheorem derives the real and complex indicators used in
FactorAlternatives from the folded factorization. SchottkySharp proves a disk
estimate for a holomorphic map omitting zero and one. SchottkyCentral uses its
sharp multiplicative factor to bound the logarithmic modulus on the negative
axis at every exponent above the sector order. Global order and the full
angle classification are separate steps.

For R404, the next driver modules include joint finite-dimensional estimates,
maximal bounds, a modulus in probability on compact clock intervals, and
removal of auxiliary clock padding. These estimates concern the driver.
Identifying the corresponding curve and joint crossings remains open.

## R406 open-gap classification and R404 chart transitions

ThreeRays.exceptional proves that a ray configuration strictly between 60 and
90 degrees has angle 72 degrees and satisfies the pentagon equation.
ThreeRays.unique and ThreeRays.origin give positive-dilation uniqueness and
the exact origin value in this class. These use only the two infinite value
sets, their prescribed rays and differentiability. SchottkyFinite derives
finite order and OrderTransfer upgrades the central bound to the sharp global
order. This checkpoint does not yet exclude the larger angles or give
the required existence constructions.

DriveLaw gives the joint completed driver law with a modulus for the stopped
driver. DriveCharts and DriveRound track actual chart transitions.
DriveCompare compares with the radial Loewner solution on compact subdisks.
Further geometric work is required to identify the joint crossing events.

## R406 full necessity and R404 percolation cores

ThreeRays.necessity and ThreeRays.classification now cover every angle between
zero and pi, using only the two infinite value sets, their ray constraints and
entireness. RightAngle excludes the endpoint through a linear approximation of
the product tails, sector enlargement and reflection. The Broad modules and
WideContradiction exclude obtuse angles using a quadratic barrier in a thin
rectangle. Combined with the preceding checkpoint, this gives necessity,
rigidity and the exact exceptional-angle identities. Existence is still open.

DriveTheorem gives a joint increment limit, control of the stopped driver and
deterministic convergence of its chart for convergent stopped samples.
DrivePercolation transfers kernel convergence to the actual percolation
components with vanishing exceptional probabilities. Identifying terminal
times in law and the joint crossing events remains open.

## Finite degrees, stopped drivers and spectral construction

S0047 now covers degrees 10 through 25 and 28, 30, 32, 34, 36, 38, 42, 45, 47, 51, 55, 57, 59, 61 and 63, as well as the existing large-degree range. The finite gap is still open. R404 adds angular balance and stopped occupancy estimates. R406 solves the infinite quantization equations by finite subsolutions and a limit, and derives the acute-angle examples from spectral data. These are intermediate results on work-lean.

## S0047 update through degrees 40 and 49

The finite proofs now cover 33 of the 55 degrees from 10 through 64. This checkpoint includes the certificates for 32 and 34 listed above, unconditional proofs for 40 and 49, the 21-cell seed and a general diagonal contraction for two marked columns. The remaining small degrees are still being checked.

## R033 publication and R404 stopped paths

[The iid Kac theorem](../../R033-SCOPE.md) has been published on main. R404 now proves convergence for bounded uniformly continuous tests of the joint terminal discount and stopped driver. [DriveDomainMean](../../KiwiLean/R404/DriveDomainMean.lean) transfers convergence to bounded kernel-continuous tests of the percolation component along controlled chart plans. The joint critical crossing problem remains open.

## Universal percolation component tests and Shi–Tóth trials

R404 now proves uniform convergence for bounded kernel-continuous tests across normalized Riemann maps, physical domains and rotations in [DriveCoreUniversal](../../KiwiLean/R404/DriveCoreUniversal.lean). S0009 adds a weighted second moment argument, stability under finite changes and [the divergent test under one-window probability estimates](../../KiwiLean/S0009/WitnessTrials.lean). The probability estimates are still hypotheses at this checkpoint.

## R406 three-ray theorem

[ThreeRayTheorem](../../KiwiLean/R406/ThreeRayTheorem.lean) proves the attainable angles, transcendence, and rigidity and origin formula at the exceptional angle. All 239 modules passed strict compilation and the endpoint passed a fresh kernel replay. The sector criterion and the separate counting refinement are outside this ranked statement.

## Degree 53, probe regularity and random-walk estimates

[FiniteFiftyThree](../../KiwiLean/S0047/FiniteFiftyThree.lean) closes degree 53, taking the finite range to 34 of 55. [DriveProbeRegular](../../KiwiLean/R404/DriveProbeRegular.lean) continues the passage to probe events. S0009 now has the exact two-site return probabilities and convergence and divergence reductions. The sharp single-window bounds are still required.

## Network patterns and spatial blocks

[DrivePanelPatterns](../../KiwiLean/R404/DrivePanelPatterns.lean) gives joint hit and avoidance limits for overlapping connected networks of interior horizontal and vertical segments through zero, paired with the four walls of a rhombus. General boundary panels remain open. [SpatialBlock](../../KiwiLean/S0009/SpatialBlock.lean) proves the spatial chaining bound for one block using the tilted return probabilities.

## Degree 29 and reusable lower bands

[FiniteTwentyNine](../../KiwiLean/S0047/FiniteTwentyNine.lean) proves optimality in degree 29, taking the finite range to 35 of 55. The upper three columns can be treated separately from a compressed lower diagram. [FiniteTripleLayout](../../KiwiLean/S0047/FiniteTripleLayout.lean) also supports general lower column lists for later degrees. The remaining cases use earlier donors or a checked library of signed pieces.

## Two-sided local-time estimates and boundary arcs

[KilledPeak](../../KiwiLean/S0009/KilledPeak.lean) and [PeakLower](../../KiwiLean/S0009/PeakLower.lean) give matching bounds of order $x e^{-x}$ for the maximum at geometric killing when $x ≥ 128$ and the drift speed times $x$ is at most $1/8$. Transfer to the original fixed-time problem remains open. The R404 exploration now also tracks a second painted arc in the same realization, including its [physical domain](../../KiwiLean/R404/DriveArcPhysical.lean).

## Degree 31

[FiniteThirtyOne](../../KiwiLean/S0047/FiniteThirtyOne.lean) uses degree 29 for the strip step and checks three lower-band patterns against the taller first column. This closes 36 of the 55 finite degrees.

## Universality for a marked arc

[DriveArcUniversal](../../KiwiLean/R404/DriveArcUniversal.lean) gives a common limit for the expected tests of the surviving component on expanding tile domains. The limit depends on the limiting angular width of a single painted boundary arc and the limiting test. General joint panel events still need work. [GoodKilled](../../KiwiLean/S0009/GoodKilled.lean) adds endpoint, duration and parity control to the lower witness.

## Degree 33 and double staircases

[FiniteThirtyThree](../../KiwiLean/S0047/FiniteThirtyThree.lean) proves optimality in degree 33, taking the finite range to 37 of 55. Two independent staircase factors can now share the lower band with arbitrary padding. The finite scan invokes that construction on 196 targets and uses only 36 individually listed exceptions.

## Favourite-site windows

[WindowUpper](../../KiwiLean/S0009/WindowUpper.lean) and [WindowLower](../../KiwiLean/S0009/WindowLower.lean) transfer the stopped-path estimates to the original simple symmetric walk. [AtomLower](../../KiwiLean/S0009/AtomLower.lean) and [AtomUpper](../../KiwiLean/S0009/AtomUpper.lean) bound endpoint probabilities on the inverse square-root scale. This checkpoint includes 23 independently replayed modules.

## The full walk test and convergence on fixed Brownian grids

[WalkTest](../../KiwiLean/S0009/WalkTest.lean) proves both directions of the Shi–Tóth integral test on the canonical space of increments. In the divergence case every favourite crosses the threshold at infinitely many common times. [GridCLT](../../KiwiLean/S0009/GridCLT.lean) establishes the open-set lower bound for walk samples on any fixed uniform grid. Independent normalized blocks converge jointly to the standard Gaussian increments, and summing the increments recovers the positions. The Brownian local-time comparison is still separate.

## Degree 35

[FiniteThirtyFive](../../KiwiLean/S0047/FiniteThirtyFive.lean) proves optimality in degree 35. The proof combines cut inequalities, donor estimates and a signed support library with a finite scan. These 25 modules passed independent kernel replay. The checked endpoints on this branch now cover 38 of the 55 finite degrees.

## Character tables for degrees 26 and 27

[FiniteAtlas27Target](../../KiwiLean/S0047/FiniteAtlas27Target.lean) reduces the two-column exception to source data and energy identities using fifty conjugacy classes. The checkpoint also contains the two finite lookup trees, [one batch of degree-26 checks](../../KiwiLean/S0047/FiniteAtlas26Block6.lean) and [the recipe tree verifier](../../KiwiLean/S0047/FinitePieceTree.lean). Neither degree is counted as a complete endpoint.

## Continuum cover times

[CenterShift](../../KiwiLean/S0003/CenterShift.lean) gives the large centering root, its expansion and the change in intensity when the detection radius shrinks. [Fluctuation](../../KiwiLean/S0003/Fluctuation.lean) proves the Gumbel limit for the infimum of covering times in either ball convention given the finite mesh estimates. [CoverMoments](../../KiwiLean/S0003/CoverMoments.lean) gives the absolute moments from the window bounds. [SliceCount](../../KiwiLean/S0003/SliceCount.lean) counts chambers of finite hyperplane arrangements. The Brownian vacancy and tail estimates on the manifold remain open.

## S0009 · Both Shi–Tóth results

[The joint Lean entry point](../../KiwiLean/S0009/FavouriteSites.lean) checks the
walk integral test on arbitrary probability spaces for all choices at ties,
and the two-sided Brownian tail with the sharp inverse cubic power under the
continuous occupation density assumptions. The independent strict build
covered all 124 modules. See [the scope and replay instructions](../../S0009-SCOPE.md).

## S0003 · Limiting constants and cells in a finite window

[CoverLimits](../../KiwiLean/S0003/CoverLimits.lean) gives convergence in
distribution and of all absolute moments, mean tending to Euler’s constant
and variance tending to π²/6 under the stated mesh tests and tail estimates.
[WindowIntensity](../../KiwiLean/S0003/WindowIntensity.lean) bounds the
mean cell count by the determinant density term and lower powers. The
geometric and Brownian estimates needed to finish the result remain open.

## S0003 · Mesh tails and the density of representatives

[WindowLeft](../../KiwiLean/S0003/WindowLeft.lean) transfers local pair
budgets and far decorrelation to the lower tail. [WindowRight](../../KiwiLean/S0003/WindowRight.lean)
uses a covering net and the singleton estimate for the upper tail.
[LexIntensity](../../KiwiLean/S0003/LexIntensity.lean) identifies the limiting
density of lexicographic representatives in a Poisson hyperplane model.
[JointError](../../KiwiLean/S0003/JointError.lean) controls both truncation
errors for separated tuples. The manifold estimates are still outstanding.

## S0003 · Separated tuples and atlas integration

[SurveyCriterion](../../KiwiLean/S0003/SurveyCriterion.lean) proves the sparse
survey conclusion from separated-tuple estimates, exponential gains for
a single extra site, and bounds on the discarded labels. The
[uniform truncation argument](../../KiwiLean/S0003/RepresentativeLimit.lean)
uses summability in the omitted offsets. [AtlasIntegral](../../KiwiLean/S0003/AtlasIntegral.lean)
identifies the limiting integrated density in a finite atlas.
[WindowFinite](../../KiwiLean/S0003/WindowFinite.lean) derives almost-sure
finiteness from a net and singleton decay. These are intermediate results.

## S0003 · From chart samples to continuum cover limits

[AtlasCoverLimits](../../KiwiLean/S0003/AtlasCoverLimits.lean) assembles the
two mesh comparisons, sparse vacancy law, atlas quadrature and cover-time
moments. Its inputs include the raw vacancy tests, mesh bounds and window
estimates in [AtlasSample](../../KiwiLean/S0003/AtlasSample.lean) and
[WindowBounds](../../KiwiLean/S0003/WindowBounds.lean).
[FirstVariation](../../KiwiLean/S0003/FirstVariation.lean) bounds the
quadratic remainder in the polar variational model. Identifying that model
with the local Green capacity and establishing the manifold inputs remain open.

## R404 · Joint tests with a shared boundary segment

[DriveArcOpen](../../KiwiLean/R404/DriveArcOpen.lean) treats joint open-path
tests from a nondegenerate western boundary segment to interior segments
sharing a lattice site. [DriveArcApprox](../../KiwiLean/R404/DriveArcApprox.lean)
allows products of observables on common driving grids. The generalized
arc lemmas and affected descendants were rebuilt independently. All 57
modules in this replay passed the kernel check. The full near-critical
profile remains open.

## S0003 — path events, polar clusters and the Dirichlet form (126 modules)

The conditional cover theorem now applies to measurable random continuous paths.
The exponent calculation for finite offset tests is reduced to a relative
probability estimate in terms of additive polar capacities. The variational
development proves the existence of the equilibrium potential, the dual
capacity identity and spectral comparisons under the stated form hypotheses.
The geometric identification of the form, the Green kernel and the killed
process on the manifold remains open. All 18 additions passed strict Lean
checking and kernel replay.

## S0003 — spectral and local vacancy bounds (149 modules)

The survival estimate now separates the ground state, its one-unit
coefficient and the decaying remainder. Green comparison yields an
explicit exponent error on the logarithmic separation scale. Local
offset tails and the lower-window estimate are reduced to site and
pair inequalities. The spectral and local hypotheses still need to
be supplied for the Brownian process. All 23 additions passed strict
Lean checking and kernel replay.

## S0047 — degree 44

The finite cover and split reduction now give
`KiwiLean.S0047.FiniteCore.Eight.Four.degree_44_optimal`.
The argument accepts any tableau on the stated source shape. The
kernel replay covered the 45 new modules and the shared tree module.
This advances the finite residual only. The full ranked entry stays open.

## S0003 — scaled capacities and initial hits (160 modules)

`Green.green_groups` derives the finite relative vacancy test from
the separated-target hypotheses, including the empty layer.
`Green.heat_targets` supplies the required one-unit estimate for
distant starts under deterministic-time heat-kernel and volume bounds.
The eleven new modules passed strict compilation and kernel replay.
The analytic identification with the killed process still has to be proved.

## R404 — multiple arcs and collar estimates (691 modules)

The 49 new modules include joint limits with a common upper terminal
endpoint and varying lower endpoints, a uniform exceptional event for
recolourings in a protected disk, and joint limits under the connected
network condition at each threshold. All passed an independent strict
rebuild and kernel replay. The remaining problem includes unrestricted
mixed events on the same field.

## S0003 — initial locations, pair increments and shell potentials (176 modules)

An upper bound for starts anywhere now yields exponential suppression
from the capacity gain at one enlarged group. The estimate tracks
the correction for a shrunk mesh. The Newtonian development includes
a regularized shell potential, its monotonicity and a uniform angular
gain. All 16 additions passed strict Lean and kernel replay. The full
manifold theorem remains conditional.

## S0047 — degree 37

The finite cover and the matched splitting plans now prove
`KiwiLean.S0047.FiniteCore.ThirtySeven.degree_37_optimal` for every
tableau on the specified shape. Strict checks and kernel replay passed
for the 28 additional modules. The same matching machinery serves
several of the larger degrees.

## S0047 — shared reductions for degrees 39, 41 and 43

The next 35 modules give finite splitting plans, their soundness,
and reusable reductions for middle and tall shapes. Each has passed
strict checking and kernel replay. The degree-specific certificates
and their final assembly are tracked separately.

## S0003 — singular Newton kernel and ball capacity (192 modules)

The singular energy now has a proved capacity formula for a closed
Euclidean ball and a uniform two-ball increment. The argument includes
positivity, scaling and the equilibrium shell. The Green comparison
also has pointwise distortion and integrated bounds. The 16 new modules
passed strict checking and replay. These Euclidean statements do not
yet identify the killed Brownian form on a manifold.

## Historical handoff at 514ca2d7a

Start from this commit on `work-lean`. Its parent `30a76ae4a` on
`work-research` is the latest checked checkpoint. The nine new Lean
files in this handoff are drafts. Run a fresh build, strict compilation
and kernel replay before adding them to the progress script. None of the
three ranked statements below is closed. Publish completed entries
selectively on top of current main. The last release was `3337e9de6`.

## 7 · R404 · Stauffer profile

Read [the optional adapter](../../optional/r404-absolute-arm/README.md)
and start with `ranked_from_ring_tests`. Two comparisons remain open,
stability of the ring experiment and simultaneous component counts and
crossings at arbitrarily small cutoffs. The two-sided disk four-arm
bound is proved. The four new Corridor files explore the second
comparison. Use a single intermediate rim with O(1/δ) cells. Two
separate long connections reaching one cell should force four arms,
so the 5/4 bound should leave O(δ^(1/4)) after summation. Then read
components by connectivity through gates and separation between gates.
Check CorridorRead first for unfinished work.

## 12 · R007 · Graphical partitions and dominance

[Exponents](../../KiwiLean/R007/Exponents.lean) proves all four log
rates with the continuous Gaussian persistence exponent. The positive
Gaussian survival prefactor is proved. The partition prefactors in
equivalent.md remain open. CuspSandwich, RateSlepian and NumericalRate
derive 1/(4√3) ≤ θ ≤ 1/4. Next try exact-power lower bounds via
FiniteBlockPrice, LocalRandomizedMoment and FiniteReferenceScalar.
Control block errors with summable margins, then handle finitely many
early cuts by shifting one geometric coordinate at fixed cost.

## 34 · R420 · Natural reconstruction

See [P26b scope](../../P26b-SCOPE.md) and OddSign. The generic version
is done. For natural coordinates the odd-dimensional primitive sign
remains. InertiaUpdate and RawInertia develop the rank-one change and
continuity of the form on homogeneous representatives. Next try
continuation across a circuit wall. Prove the common wall form has
the smaller rank and bound the rank change by one. Circuit bounds
classes annihilated off the circuit. Showing kernel classes have this
support remains a separate step.
