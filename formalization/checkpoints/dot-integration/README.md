# Top 50 Lean work on work-lean

See the [current handoff](HANDOFF.md) for the 54-branch audit and new proof replays.

The previous checkpoint retains the earlier research drafts, the reviewed catalog at `62732ccf8`, and all 46 Dot tips in [the snapshot](tips.tsv). The rank order is unchanged. S0005, P25a, P25b, P26a, P26b, R411 and R418 now have full Lean coverage on this branch. Other intermediate theorems below retain their stated hypotheses.

## Completed ranked theorems

**25 · S0005** — [Planar Brownian recovery](../../S0005-SCOPE.md). Angular occupation determines the planar occupation measure, compact trace, endpoint and terminal direction almost surely. The [scalar theorem](../../KiwiLean/S0005/Scalar.lean) also covers all dimensions at least two.

**28 · P25a** — [Monadic NIP and exponential orbit growth](../../P25a-SCOPE.md). [OrbitGap](../../KiwiLean/P25a/OrbitGap.lean) proves both implications and the quantitative lower bound. The milestones below are chronological and record which hypotheses remained at each stage.

**34 · P26a** — [Higher generic rigidity without large missing faces](../../P26a-SCOPE.md). The [final theorem](../../KiwiLean/P26a/Rigidity.lean) closes the characteristic-zero transfer and proves generic rigidity and the edge and g-number bounds. The earlier conditional results below record the order of development. P26b is tied at the same rank.

**34 · P26b** — [Natural affine reconstruction](../../R420-SCOPE.md). Dot proved the missing odd sign and both natural-coordinate endpoints. The release on main is `738c7e7c3`.

**41 · R411** — [Karlin’s endpoint conjecture](../../R411-SCOPE.md). The [interval theorem](../../KiwiLean/R411/KarlinInterval.lean) gives the maximum at both endpoints for all derivative orders and every finite nonnegative cap. The kernel checks the integer comparisons and interval covers for the last 4,482 pairs.

**46 · R418** — [Both exponential orbital-growth limits](../../R418-SCOPE.md). [CameronLimits](../../KiwiLean/R418/CameronLimits.lean) rules out a reduced stable counterexample by iterating strict descent of contact fibres. This proves both limits for arbitrary infinite oligomorphic permutation groups.

**48 · P25b** — [Labelled well-quasi-ordering](../../P25b-SCOPE.md). [Capping](../../KiwiLean/P25b/Capping.lean) chooses a minimal representation at each level, uses local copying to rule out long paths, and retains the labelled data up to a common group action. The [ranked theorem](../../KiwiLean/P25b/Ranked.lean) follows for arbitrary well-quasi-ordered labels.

## Advances since integration

Run `bash formalization/replays/check-top50-progress.sh` from the repository root to reproduce these checks. The [script](../../replays/check-top50-progress.sh) also accepts individual IDs such as `R411`. It builds the selected modules, treats warnings and admitted proofs as errors during re-elaboration, and replays the selected declarations with the kernel.

* **7 · Stauffer percolation.** [NarrowStep](../../KiwiLean/R404/NarrowStep.lean) reduces the finite Bernoulli RSW statement to one fixed-threshold estimate for the minority colour. [ThreeProjection](../../KiwiLean/R404/ThreeProjection.lean) proves a deterministic two-scale excursion dichotomy for the three coordinate projections. [TiltedBound](../../KiwiLean/R404/TiltedBound.lean) combines disjoint occurrence with closed crossing barriers. It proves that two projected spans differ by a fixed fraction of the scale with uniformly positive probability under the easy-crossing threshold. [ProjectionGrid](../../KiwiLean/R404/ProjectionGrid.lean) extracts a rectangle wider than its height. Chaining copies in [ProjectionRSW](../../KiwiLean/R404/ProjectionRSW.lean) proves both finite Bernoulli RSW estimates and the minority tail without a crossing assumption. [SubcriticalSquares](../../KiwiLean/R404/SubcriticalSquares.lean) proves decay below criticality and attainment of the first failed square by a randomized column exploration and finite OSSS. [NolinPrintedStrips](../../KiwiLean/R404/NolinPrintedStrips.lean) supplies the strip family under the stated arm and critical disk assumptions. The full cluster profile requires further inputs.
* **34 · Higher rigidity.** [BasedPencil](../../KiwiLean/P26a/BasedPencil.lean) constructs the pencil in coordinates. [Prolongation](../../KiwiLean/P26a/Prolongation.lean) derives the prolongation identities from low-degree relations and pairings. [GenericDirections](../../KiwiLean/P26a/GenericDirections.lean) supplies the commuting derivatives on the rational function field. [ExtendDirections](../../KiwiLean/P26a/ExtendDirections.lean) transfers them to a splitting field. [AlgebraicLemma](../../KiwiLean/P26a/AlgebraicLemma.lean) proves the two-form equality (1) from the stated graded hypotheses. [RigidityMatrix](../../KiwiLean/P26a/RigidityMatrix.lean) then derives infinitesimal rigidity in dimension six with explicit regularity, quotient and genericity assumptions. [FaceRigidity](../../KiwiLean/P26a/FaceRigidity.lean) transfers the conclusion to generic real placements and derives the low-degree ideal from the missing-face condition. The regular sequence, duality and anisotropy inputs for the face ring remain open.
* **41 · Karlin.** [FirstTestTheorem](../../KiwiLean/R411/FirstTestTheorem.lean) proves (17) by exhibiting a smooth admissible function for every 1 ≤ k ≤ n−2. For the single filter X, the [energy identity](../../KiwiLean/R411/FilterEnergy.lean) gives E′ = −X² − (X⁽ⁿ⁾)². The second filter satisfies F′ = z(F−X). Completing squares controls both required norms. The [four-knot construction](../../R411-FOUR-KNOT.md) separately covers all 55 indicated low-order pairs. [FractionalTest](../../KiwiLean/R411/FractionalTest.lean) constructs the smooth second test and proves its derivative lower bound. [FractionalHighest](../../KiwiLean/R411/FractionalHighest.lean) bounds its highest derivative by the stated minimum. [OscillationChord](../../KiwiLean/R411/OscillationChord.lean) uses the second mean value theorem to prove the constant 2.78 for a decreasing density. [StationaryChord](../../KiwiLean/R411/StationaryChord.lean) proves (19), including the stationary case. [SecondTestTheorem](../../KiwiLean/R411/SecondTestTheorem.lean) proves (18) for n ≥ 11, 1 ≤ k ≤ n−2 and 0 < z ≤ 1.5. It supplies one admissible function attaining the better of the two lower bounds. The comparisons with the interior estimates and the remaining orders are open.

### Further reductions

* **7 · Stauffer percolation.** [CriticalProfileInputs](../../KiwiLean/R404/CriticalProfileInputs.lean) derives strip crossings, the upper product, the minority tail and the one-arm comparison from the critical limits, the two prefactors and a landed four-arm lower comparison at one threshold. [CriticalShortcutInputs](../../KiwiLean/R404/CriticalShortcutInputs.lean) derives the mixed six-arm shortcut bounds from critical estimates and strip crossings.
* **34 · Higher rigidity.** [SphereRigidity](../../KiwiLean/P26a/SphereRigidity.lean) proves the induction on links of mod-two homology spheres with minimal nonfaces of size at most three. [RigidityBound](../../KiwiLean/P26a/RigidityBound.lean) gives generic rigidity and the edge count, including 6v − 21 in dimension four. [FaceNumbers](../../KiwiLean/P26a/FaceNumbers.lean) deduces g₂ ≥ g₁. These conclusions still require the face-ring reduction data for four-dimensional homology spheres.
* **41 · Karlin.** [SecondCertificate](../../KiwiLean/R411/SecondCertificate.lean) reduces individual comparisons for the second test to rational inequalities. [SmallReference](../../KiwiLean/R411/SmallReference.lean) gives a uniform lower bound for n ≥ 256 and k ≤ 49. The numerical coverage of all required comparisons remains open.

### Centered arms, specialization and large orders

* **7.** [NormalizedGate](../../KiwiLean/R404/NormalizedGate.lean) reduces the landed comparison to one lower bound for a centered cross before square failure. [LandedFromGates](../../KiwiLean/R404/LandedFromGates.lean) uses local Harris inequalities and finite RSW to extend the arms to every assigned side.
* **34.** [SumOfVariables](../../KiwiLean/P26a/SumOfVariables.lean) reduces generic anisotropy to the sum of the variables over the parameter field. The regular reduction, duality and this single anisotropy condition remain inputs. [ExtendRegular](../../KiwiLean/P26a/ExtendRegular.lean) proves preservation of regularity under field extension.
* **41.** For n ≥ 256, [SmallOrders](../../KiwiLean/R411/SmallOrders.lean) proves the exponential endpoint bound in §6.2 through k = 49 and beats both bounds in (6) for 3 ≤ k ≤ 37. [LargeOrders](../../KiwiLean/R411/LargeOrders.lean) proves the §6.3 exponential bound for 4 ≤ n−k ≤ 49 and beats the central bound in (6) through n−k = 25. The interior estimates still need proofs for the original function class.

### Comparison results

* **7.** [LogarithmicRusso](../../KiwiLean/R404/LogarithmicRusso.lean) and [GateLogarithmic](../../KiwiLean/R404/GateLogarithmic.lean) recover the lower bound even when the normalized gate probability is allowed to decay as the reciprocal of one plus the scaled bias. [GateAreaExtension](../../KiwiLean/R404/GateAreaExtension.lean) reduces this to a local bound and control of the probability times area across scales. [The cutoff construction](../../KiwiLean/R404/Dec24GPSCofinalSpatialEq6.lean) accepts the mixed shortcut estimates directly.
* **34.** [CanonicalInput](../../KiwiLean/P26a/CanonicalInput.lean) constructs the reduction data over the generic parameter field. The ranked conclusions now follow from two explicit hypotheses on the actual face ring, the face-ring theorem and Karu–Xiao anisotropy for the sum of the variables.
* **41.** [MiddleOrders](../../KiwiLean/R411/MiddleOrders.lean) proves the endpoint bound in §6.1 for k and n−k at least 50, improving the leading factor to 0.22. [NearLarge](../../KiwiLean/R411/NearLarge.lean) constructs a single admissible test beating the sum of the first estimate in (9) and the second in (10) throughout §6.3, for every first node beyond the cutoff.

### Joint comparisons and remaining inputs

* **7.** [GateCriticalTransfer](../../KiwiLean/R404/GateCriticalTransfer.lean) gives a second route to the gate estimate via a critical lower bound and a signed derivative comparison. [GateSeparation](../../KiwiLean/R404/GateSeparation.lean) excludes extra four-arm events at prescribed boundary balls while retaining a positive fraction of the critical mass.
* **34.** [Squarefree](../../KiwiLean/P26a/Squarefree.lean) derives finite dimensionality by reducing monomials to faces. [TopDegree](../../KiwiLean/P26a/TopDegree.lean) uses ridge relations and propagation through the facets to bound the top degree. [RigidityInputs](../../KiwiLean/P26a/RigidityInputs.lean) states exactly what remains for the generic quotient of a four-dimensional sphere. The hypotheses are regularity, absence of lower socle and Karu–Xiao anisotropy.
* **41.** [OrderComparison](../../KiwiLean/R411/OrderComparison.lean) proves that a single admissible test beats the near and central estimates for all n ≥ 256, all 7 ≤ n ≤ 16, and all k, n−k ≥ 50. Throughout, 3 ≤ k ≤ n−4. [NearMiddle](../../KiwiLean/R411/NearMiddle.lean) uses the weaker cutoff in both §§6.1 and 6.2. [NearNodal](../../KiwiLean/R411/NearNodal.lean) proves the nodal contribution at stationarity and [CentralInterpolation](../../KiwiLean/R411/CentralInterpolation.lean) bounds the central interpolation formula. The finite comparisons for 17 ≤ n ≤ 255 with min(k,n−k) < 50 and the full analytic reduction for the original function class remain open.

### Shared critical hypotheses for both percolation conclusions

[ProfileFromCriticalArms](../../KiwiLean/R404/ProfileFromCriticalArms.lean) and [ShapeFromCriticalArms](../../KiwiLean/R404/ShapeFromCriticalArms.lean) prove the scalar profile and the shape companion from the same five inputs. These are the disk four-arm normalization, the one-arm prefactor with power error, the critical paper limits, a centered gate lower bound at one threshold and the printed GPS law. The [pinned topology provider](../../optional/r404-schoenflies/README.md) supplies the interior charts. The replay verifies its hashes before using it. [ProfileFromFourWords](../../KiwiLean/R404/ProfileFromFourWords.lean) gives an alternative with four-word hypotheses. [GateSimpleArms](../../KiwiLean/R404/GateSimpleArms.lean) proves critical separation for opposite colors across the boundary band.

### From interpolation and geometry to estimates

* **7.** [GateAllArms](../../KiwiLean/R404/GateAllArms.lean) proves simultaneous critical separation for all four arms in a boundary band. [GateTransport](../../KiwiLean/R404/GateTransport.lean) and [GateRouting](../../KiwiLean/R404/GateRouting.lean) extend the arms along specified chains of balls.
* **34.** [RationalChains](../../KiwiLean/P26a/RationalChains.lean) transfers cochain exactness from mod two to characteristic zero. [StarExact](../../KiwiLean/P26a/StarExact.lean) proves the homogeneous cochain step for the stars of faces.
* **41.** [NearInterpolation](../../KiwiLean/R411/NearInterpolation.lean) proves the first bound of (9) together with both options in (10), assuming the local expansion and monotonicity of the weighted remainders. [CentralTheorem](../../KiwiLean/R411/CentralTheorem.lean) proves (11) from the node equation and pointwise interpolation. [StationaryComparison](../../KiwiLean/R411/StationaryComparison.lean) excludes a stationary competitor under these hypotheses for k ≥ 38 and n−k ≥ 26 when n ≥ 256 or both orders are at least 50. The endpoint test is chosen before the nodes and competitor.

### Critical gates, regularity and nodal interpolation

* **7.** [GateCriticalLower](../../KiwiLean/R404/GateCriticalLower.lean) proves the critical lower bound for four prescribed gates using the critical disk inputs. The first rim contacts alternate. Separated contacts can be routed to the required sides. Extending the estimate to the full range before the first failed square still requires a comparison.
* **34.** [Regularity](../../KiwiLean/P26a/Regularity.lean) proves regularity by eliminating an apex and applying the star complex argument to links. The rigidity conclusion now requires lower socle vanishing and the Karu–Xiao input. [FacetMonomial](../../KiwiLean/P26a/FacetMonomial.lean) proves spanning and nonvanishing for the top class.
* **41.** [StationaryNodal](../../KiwiLean/R411/StationaryNodal.lean) uses the explicit Chebyshev grid and [nodal interpolation](../../KiwiLean/R411/NodalInterpolation.lean) to obtain the stationary comparison in the stated range. The nodal bound for arbitrary admissible competitors is still required.

### Lower socle and interval competitors

* **34.** [LowerSocle](../../KiwiLean/P26a/LowerSocle.lean) proves lower socle vanishing and the standard face ring theorem. The remaining input to `rigidity_of_karu_xiao` is Karu–Xiao.
* **41.** [StationaryInterval](../../KiwiLean/R411/StationaryInterval.lean) normalizes translated interval competitors, including the Lipschitz bound and stationarity, for the comparison under the standard nodal estimate.

### Rank 16 supplies the rank 7 one-arm normalization

The [optional replay](../../optional/r404-absolute-arm/README.md) verifies the joint scalar and shape theorem with the one-arm prefactor supplied by rank 16. The three remaining inputs are the sharp critical four-arm law, a fixed-aspect six-arm test and the GPS trajectory law. This replay is separate from the five-group script.

### Characteristic two, nodal comparison and local pivotal estimates

* **34.** [ModTwoAnisotropy](../../KiwiLean/P26a/ModTwoAnisotropy.lean) proves anisotropy in characteristic two via the Cartier operator. The star cochain argument now works over both characteristics. Transport to characteristic zero is still required.
* **41.** [NodalComparison](../../KiwiLean/R411/NodalComparison.lean) proves the nodal estimate for every k below n using alternation, perturbation and a double zero.
* **7.** [GateCentralLower](../../KiwiLean/R404/GateCentralLower.lean) proves a lower bound for alternating arms in a small physical window using the two-site pivotal estimate. [BlockBoard](../../KiwiLean/R404/BlockBoard.lean) bounds the total probability of pivotal blocks from below using two events that force opposite outcomes and have disjoint supports outside the cover.

### Local four-arm lower bound and interval reduction

* **7.** [GateLocalLower](../../KiwiLean/R404/GateLocalLower.lean) proves the prescribed four-arm lower bound at small scaled bias from the critical inputs. [BlockSquare](../../KiwiLean/R404/BlockSquare.lean) gives a positive sum for any cover of the central half-square, and [BlockUniform](../../KiwiLean/R404/BlockUniform.lean) controls a pivotal block by a cover of a larger one. The local bound on scaled bias for this comparison uses the block size, independent of the ambient square.
* **34.** [LiftSpanning](../../KiwiLean/P26a/LiftSpanning.lean) and [PrimitiveCoefficients](../../KiwiLean/P26a/PrimitiveCoefficients.lean) give the rank and coefficient arguments for lifting from characteristic two.
* **41.** [KarlinReduction](../../KiwiLean/R411/KarlinReduction.lean) derives the actual endpoint supremum and attainment for k ≥ 38, n−k ≥ 26 and either n ≥ 256 or both indices ≥ 50, assuming the small-neighborhood estimate for all lengths at least two.

### Gate comparison and endpoint splines

* **7.** [BlockExterior](../../KiwiLean/R404/BlockExterior.lean) bounds the sum of exterior arm probabilities from below. [ExteriorPrice](../../KiwiLean/R404/ExteriorPrice.lean) connects these arms to a pivotal site. [GateFromCriticalArms](../../KiwiLean/R404/GateFromCriticalArms.lean) uses the resulting derivative bound to prove the gate comparison up to first failure, removing a hypothesis from the joint theorem.
* **41.** [FrozenComparison](../../KiwiLean/R411/FrozenComparison.lean) and [CollarTerms](../../KiwiLean/R411/CollarTerms.lean) control the effect of replacing an initial interval by its Taylor polynomial. [CollarPairs](../../KiwiLean/R411/CollarPairs.lean) reduces the remaining small-neighborhood argument in the large-order range to a condition on values of pairs of functions.

### Supported actions and alternation

* **28 · Monadic NIP and exponential orbit growth.** [JointOrbits](../../KiwiLean/P25a/JointOrbits.lean) gives the back-and-forth argument for joint orbits on a subset. [SupportedGluing](../../KiwiLean/P25a/SupportedGluing.lean) proves the gluing and complement results of §3 using the R418 orbit machinery. Replay this group with `R407`.
* **41.** [ContactSpacing](../../KiwiLean/R411/ContactSpacing.lean) and [AlternantReduction](../../KiwiLean/R411/AlternantReduction.lean) reduce the remaining endpoint neighborhood in the large-order range to existence of an alternating function whose highest jet is constant on the initial interval. Existence remains open.

### Counting with cuts and a variational construction

* **28.** [Exponential](../../KiwiLean/P25a/Exponential.lean) proves exponential growth of the set orbit counts from uniformly bounded cuts. [RowContacts](../../KiwiLean/P25a/RowContacts.lean) starts the proof that cuts exist.
* **41.** [FrozenMaximizer](../../KiwiLean/R411/FrozenMaximizer.lean) obtains a maximizer by compactness, [FrozenSeparation](../../KiwiLean/R411/FrozenSeparation.lean) supplies a supporting functional and [DifferenceKernel](../../KiwiLean/R411/DifferenceKernel.lean) recovers contacts from finite differences. Alternation still needs to be established.

### Fixed-aspect tests for rank 7

[HexWires](../../KiwiLean/R404/HexWires.lean) connects four prescribed contacts to consecutive neighbors. [SwitchMicro](../../KiwiLean/R404/SwitchMicro.lean) pays a constant probability cost for this local edit. [SwitchComparison](../../KiwiLean/R404/SwitchComparison.lean) switches unrevealed colors. Together with [SwitchPrices](../../KiwiLean/R404/SwitchPrices.lean), this removes the fixed-radius four-arm hypothesis and reduces the moving-radius estimates to two annulus tests, of which the four-arm test is derived below. The [joint theorem](../../optional/r404-absolute-arm/README.md) remains conditional.

### A static alternative to the trajectory law

* **7.** [ZeroAnchor](../../KiwiLean/R404/ZeroAnchor.lean) and [StaticAnchor](../../KiwiLean/R404/StaticAnchor.lean) extend the single negative snapshot argument through zero tilt if some dilations of that limiting law converge to a color-invariant law. The [optional replay](../../optional/r404-absolute-arm/README.md) checks both routes to the same scalar and shape conclusions.

### Local comparisons, patch unions and kernel partitions

* **7.** [GuardContinuity](../../KiwiLean/R404/GuardContinuity.lean) and [GuardZero](../../KiwiLean/R404/GuardZero.lean) reduce the self-dual limit under dilation to a comparison of nested quadrilaterals at biases approaching criticality. [MonotoneSwapBK](../../KiwiLean/R404/MonotoneSwapBK.lean) bounds two disjoint increasing events under a decreasing restriction.
* **28.** [FreshMarker](../../KiwiLean/P25a/FreshMarker.lean) gives independence across a marker. [PatchUnion](../../KiwiLean/P25a/PatchUnion.lean) controls exterior types on a union of translates.
* **41.** [KernelPartition](../../KiwiLean/R411/KernelPartition.lean) bounds the number of sign intervals of the supporting kernel. [SmoothRamp](../../KiwiLean/R411/SmoothRamp.lean) constructs the test used to study saturation.

### Karlin’s endpoint theorem in high orders

* **41.** [KarlinHigh](../../KiwiLean/R411/KarlinHigh.lean) proves both endpoint identities without additional analytic hypotheses in a range of high derivative orders. The [scope](../../R411-SCOPE.md) includes later extensions.

### Boundary separation and orbit growth

* **7.** [HalfPrice](../../KiwiLean/R404/HalfPrice.lean) bounds a mixed pair of arms starting from a short boundary interval. [CutEvents](../../KiwiLean/R404/CutEvents.lean) localizes the possible collisions to a band. [VariableHarris](../../KiwiLean/R404/VariableHarris.lean) proves the opposite-monotonicity inequality for independent site colours with arbitrary site probabilities.
* **28.** [GrowthFromPatches](../../KiwiLean/P25a/GrowthFromPatches.lean) reduces exponential orbit growth to the stated sequence and patch conditions, including a separate conclusion when no carriers are present.

### Routing from the sharp disk law

* **7.** [GateSharp](../../KiwiLean/R404/GateSharp.lean) uses the single-site sharp asymptotic to bound the probability of four prescribed gates from below. [SquareWires](../../KiwiLean/R404/SquareWires.lean) connects four separated patches to prescribed neighbours. [ExteriorToggle](../../KiwiLean/R404/ExteriorToggle.lean) allows colour switching with a fixed interior.
* **28.** [FrameTheorem](../../KiwiLean/P25a/FrameTheorem.lean) proves the uniform framing theorem, including the case of one exceptional index.

### Karlin’s endpoint theorem for large n

* **41.** [KarlinLarge](../../KiwiLean/R411/KarlinLarge.lean) covers 3 ≤ k ≤ n−4 for n ≥ 256 and caps τ ≥ 2^(n−1) n!. [KarlinLowCaps](../../KiwiLean/R411/KarlinLowCaps.lean) covers every nonnegative cap when n ≥ 256 and 3 ≤ k ≤ 37.

### All nonnegative caps in Karlin’s theorem

* **41.** [KarlinAllCaps](../../KiwiLean/R411/KarlinAllCaps.lean) extends the endpoint identity to every τ ≥ 0 throughout both [large-order ranges](../../R411-SCOPE.md).

### Uniform cut arity

* **28.** [UniformCuts](../../KiwiLean/P25a/UniformCuts.lean) bounds the number of entries required to witness a cut. [LimitPairs](../../KiwiLean/P25a/LimitPairs.lean) constructs the limiting pair from finite shifts, and [SharedPatch](../../KiwiLean/P25a/SharedPatch.lean) provides the common frame.

### First and second derivatives

* **41.** [KarlinEdges](../../KiwiLean/R411/KarlinEdges.lean) covers 1 ≤ k ≤ n−4 for every n ≥ 256 and every nonnegative cap.

### Balanced four-arm estimates at all scales

* **7.** [FourShells](../../KiwiLean/R404/FourShells.lean) deduces the uniform balanced four-arm estimate K(s/t)^(5/4) from the sharp one-site law. The [joint theorem](../../optional/r404-absolute-arm/README.md) now uses only the six-arm test in addition to the one-site law and a spatial limit input. [SixToFive](../../KiwiLean/R404/SixToFive.lean) separately reduces a weaker six-arm estimate with exponent above two to a five-arm area bound.

### Penultimate derivative

* **41.** [KarlinPenultimate](../../KiwiLean/R411/KarlinPenultimate.lean) proves both endpoint identities at k = n−1 for all n ≥ 256 and every nonnegative cap.

### Open pivotals, five arms and orbit growth

* **7.** [GatePositive](../../KiwiLean/R404/GatePositive.lean) uses a second moment to give uniformly positive probability of an open pivotal with long gates. [SquareFive](../../KiwiLean/R404/SquareFive.lean) wires five separated contacts. [TwinCount](../../KiwiLean/R404/TwinCount.lean) bounds the probability of two disjoint continuations from a pivotal box.
* **28.** [RowCriteria](../../KiwiLean/P25a/RowCriteria.lean) proves at most exponential orbit growth for closed oligomorphic groups on countably infinite sets under the two [tuple laws](../../KiwiLean/P25a/TupleLaws.lean).

### Five-arm reduction and coding tests

* **7.** [SixPower](../../KiwiLean/R404/SixPower.lean) deduces an annular six-arm test at exponent 33/16 from the critical one-arm envelope and the five-arm area bound. The latter remains a hypothesis. [FiveTrials](../../KiwiLean/R404/FiveTrials.lean) supplies a two-colour gluing estimate.
* **28.** [PairedSwitches](../../KiwiLean/P25a/PairedSwitches.lean) extracts paired changes on separated tuple intervals for the coding argument.

### Karlin at order n−2

* **41.** [KarlinSecondLast](../../KiwiLean/R411/KarlinSecondLast.lean) proves both endpoint identities at k = n−2 for every n ≥ 256 and τ ≥ 0. Only order n−3 remains in that range of n.

### Routing to a common pivotal

* **7.** [FiveCurves](../../KiwiLean/R404/FiveCurves.lean) interpolates five ordered contacts across a square annulus. [FiveMaintain](../../KiwiLean/R404/FiveMaintain.lean) protects the exterior arms and central spokes under two rounds of monotone resampling. [FiveTwin](../../KiwiLean/R404/FiveTwin.lean) retains disjoint continuations from a single pivotal. [VariableRusso](../../KiwiLean/R404/VariableRusso.lean) proves the finite difference form of the Margulis–Russo formula with position-dependent probabilities outside the varying sites.

### All derivative orders for large n

* **41.** [KarlinAllOrders](../../KiwiLean/R411/KarlinAllOrders.lean) combines the new n−3 barrier and interior estimate with the earlier results. Every order 1 ≤ k < n and every cap τ ≥ 0 are covered for n ≥ 256. Below 256 the theorem still requires k and n−k both at least 50.

### Two remaining inputs for Stauffer’s laws

* **7.** [FiveArea](../../KiwiLean/R404/FiveArea.lean) gives five-arm area decay from the sharp critical four-arm disk law. The [joint theorem](../../optional/r404-absolute-arm/README.md) now uses the six-arm exponent 33/16. Both the scalar and shape conclusions follow from the sharp four-arm disk law and a spatial scaling input. The separate six-arm test is discharged using the checked one-arm result. [VariableArmPrice](../../KiwiLean/R404/VariableArmPrice.lean) bounds pivotal probabilities for nonuniform site biases.

### Exponential orbit growth and the quantitative gap

* **28.** [MonadicNIP](../../KiwiLean/P25a/MonadicNIP.lean) proves that monadic NIP implies exponential upper growth for countably infinite structures with oligomorphic automorphism group, including languages with function symbols. [PairGap](../../KiwiLean/P25a/PairGap.lean) and [GridScale](../../KiwiLean/P25a/GridScale.lean) prove the eventual lower bound (c n / (log n)²)ⁿ from pair coding. The implication from failure of monadic NIP to the large-growth case is still open.

### First quarter of the orders for n ≥ 100

* **41.** [KarlinFirstQuarter](../../KiwiLean/R411/KarlinFirstQuarter.lean) adds 6,444 pairs below n = 256 to the earlier large-order result. All conclusions apply to every nonnegative cap.

### Single-snapshot reduction and formulas on guarded regions

* **7.** [The joint theorem](../../optional/r404-absolute-arm/KiwiLean/R404/RankedFromCriticalArms.lean) now follows from the sharp critical four-arm disk law and a single convergent sequence at strictly negative tilt on integer meshes. [VariableArmWindow](../../KiwiLean/R404/VariableArmWindow.lean) proves guard stability, discharging the self-dual zoom hypothesis.
* **28.** [SampleBound](../../KiwiLean/P25a/SampleBound.lean) rules out shattering in a coloured structure with the splitting property by bounding the number of responses on each finite sample. [CountableModels](../../KiwiLean/P25a/CountableModels.lean) shows how to extend a finite tuple match between models.

### Both directions and the large-growth case

* **28.** [OrbitGap](../../KiwiLean/P25a/OrbitGap.lean) proves the full equivalence and quantitative gap. [CountableIso](../../KiwiLean/P25a/CountableIso.lean) and [AllModels](../../KiwiLean/P25a/AllModels.lean) transfer the no-shattering conclusion to unary expansions of every model.

### Higher orders and labelled trees

* **41.** [KarlinBackward](../../KiwiLean/R411/KarlinBackward.lean) covers every 1 ≤ k ≤ n−26 for n ≥ 100 and every nonnegative cap. Combined with all orders for n ≥ 256, this leaves 8,751 pairs below n = 256 outside the all-cap results.
* **48.** [GapTree](../../KiwiLean/P25b/GapTree.lean) proves well-quasi-ordering for ordered binary trees with bounded priorities and well-quasi-ordered labels. The application to labelled ages is open.

### Short complementary orders and the initial split

* **41.** [KarlinShort](../../KiwiLean/R411/KarlinShort.lean) adds 3,276 pairs below n = 256 for every cap. This leaves 5,475 pairs in that range. The last four orders for n ≥ 100 and n < 256 account for 624 of those.
* **48.** [ForwardSplit](../../KiwiLean/P25b/ForwardSplit.lean) proves the online forward Ramseyan split by cutting paths according to principal left ideal sizes. [ForwardTree](../../KiwiLean/P25b/ForwardTree.lean) lifts it to finite trees with all tuple lengths simultaneously. Its height still depends on the tree. [Placement](../../KiwiLean/P25b/Placement.lean) proves the placement dichotomy under the five-row and local map hypotheses. The surgery and decoding in the ranked result remain open.

### Two-sided disk estimates, one-block comparison and context splitting

* **7.** The [joint theorem](../../optional/r404-absolute-arm/README.md) now accepts eventual positive upper and lower bounds on the normalized critical four-arm probability, together with convergence of a single sequence of laws at negative scaled tilt. [PivotalOneBlock](../../KiwiLean/R404/PivotalOneBlock.lean) proves two inequalities for the expected corrected angular weights under the Cardy moment and separation estimates. Neither of the two remaining inputs to the joint theorem is claimed here.
* **48.** [SplitContext](../../KiwiLean/P25b/SplitContext.lean) gives a single assignment of all side leaves under the idempotent context hypotheses. [ForwardPool](../../KiwiLean/P25b/ForwardPool.lean) proves that a fixed finite set of edge and hop values and a bounded number of levels suffice to bound all displayed path products, even in an infinite monoid.

### Synchronized exploration and uniform normalization

* **7.** [PivotalScan](../../KiwiLean/R404/PivotalScan.lean) gives the martingale for the center pivotal event. [PivotalBuild](../../KiwiLean/R404/PivotalBuild.lean) constructs the synchronized scan subject to chart and approximation estimates. [PivotalComparison](../../KiwiLean/R404/PivotalComparison.lean) iterates the bounds over smaller domains. The geometric inputs and comparison with disks remain open.
* **48.** [RawTree](../../KiwiLean/P25b/RawTree.lean) derives a decomposition with bounded guards from monadic NIP and oligomorphy. [Omissions](../../KiwiLean/P25b/Omissions.lean) controls families of omitted cells. [UniformSplit](../../KiwiLean/P25b/UniformSplit.lean) now supplies a **single** bound on the levels across all trees satisfying the two finite-orbit properties. The [normalization proof](../../KiwiLean/P25b/RankPaths.lean) tracks one record per rank, resetting higher records on each rank drop. Applying these results still requires proving the orbit properties for the guarded operations, performing surgery and decoding the tree embedding.

### Every order for n ≥ 100 and the last order for all n

* **41.** [KarlinHundred](../../KiwiLean/R411/KarlinHundred.lean) covers both endpoints for every order and cap from n = 100 on. [KarlinPenultimateAll](../../KiwiLean/R411/KarlinPenultimateAll.lean) extends the last derivative order down to n = 2. The remaining 4,753 pairs in the [scope audit](../../R411-SCOPE.md) satisfy 3 ≤ n < 100 and 1 ≤ k ≤ n−2. These results use no external numerical certificate.

### Second-last order, physical scans and repeated transfers

* **7.** [PivotalPhysical](../../KiwiLean/R404/PivotalPhysical.lean) constructs the synchronized scan for sufficiently large domains given the R398 chart and marked Cardy inputs. [PivotalMirror](../../KiwiLean/R404/PivotalMirror.lean) proves reflection invariance of the conformal radius.
* **41.** [KarlinSecondLastAll](../../KiwiLean/R411/KarlinSecondLastAll.lean) covers k = n−2 for every n ≥ 3 and every cap. This adds 97 pairs and leaves 4,656.
* **48.** [PathFiniteness](../../KiwiLean/P25b/PathFiniteness.lean) proves finite coding up to bottom units for transfers with fixed endpoints. [RepeatInterval](../../KiwiLean/P25b/RepeatInterval.lean) selects three consecutive contexts with a common idempotent transfer and locates earlier copies of their hidden hop values.

### Wide-angle induction and decoding a gap embedding

* **7.** [PivotalUniform](../../KiwiLean/R404/PivotalUniform.lean) reduces the marked quadrilateral estimate to the bounded-radius and narrow-angle cases under the chart and marked Cardy hypotheses. [PivotalSwap](../../KiwiLean/R404/PivotalSwap.lean) chooses the driving corner using cyclic symmetry.
* **48.** [Gauges](../../KiwiLean/P25b/Gauges.lean) obtains finite right-unit representatives for path transfers on the actual strong colours. [DecodeRead](../../KiwiLean/P25b/DecodeRead.lean) uses the priority tree theorem to compare two properly marked diagrams, preserving the selected colour at every length and increasing the leaf labels in order. Constructing such diagrams for arbitrary configurations remains open.

### Third-last order and guarded operation palettes

* **41.** [KarlinThird](../../KiwiLean/R411/KarlinThird.lean) covers k = n−3 for n ≥ 18 and all caps. [ThirdData](../../KiwiLean/R411/ThirdData.lean) checks the finite comparisons directly in the kernel. The remaining range has 4,574 pairs.
* **48.** [NodeFiniteness](../../KiwiLean/P25b/NodeFiniteness.lean) gives finite representatives up to changes of child coordinates for the simple operations. [StageCount](../../KiwiLean/P25b/StageCount.lean) proves the counter recurrence and preservation under projection. [StageTag](../../KiwiLean/P25b/StageTag.lean) constructs the finite priorities and exact counters used for decoding.

### Uniform representations from monadic NIP and two landing paths

* **48.** [Initial](../../KiwiLean/P25b/Initial.lean) obtains faithful normalized representations and a uniform forward split from the monadic NIP and oligomorphy hypotheses. [HistoryTree](../../KiwiLean/P25b/HistoryTree.lean) decorates every node with finite sets of earlier products. [HistoryRepeat](../../KiwiLean/P25b/HistoryRepeat.lean) selects three contexts with identical boundary records and the same idempotent product. This makes the check for repeating a context local. The duplication, termination and assembly of a labelled embedding are still needed.
* **7.** [PivotalTwins](../../KiwiLean/R404/PivotalTwins.lean) builds separated lattice paths from opposite neighbours of the centre. [PivotalLanding](../../KiwiLean/R404/PivotalLanding.lean) controls their boundary contacts. These are geometric steps towards the bounded-radius estimate.

### All terminal orders, pivotal lower bound and a decreasing charge

* **41.** [KarlinTerminal](../../KiwiLean/R411/KarlinTerminal.lean) covers the last three orders for every admissible n and cap, and all orders for n ≥ 100. Exactly 4,560 pairs have yet to be covered by this theorem.
* **7.** [PivotalComparisonWindow](../../KiwiLean/R404/PivotalComparisonWindow.lean) establishes a lower bound of order R^(−5/4) for marked quadrilaterals whose angular mass is bounded below, using the R398 chart and marked Cardy inputs. The narrow-angle upper bound and transfer to the disk event are still required.
* **48.** [Duplicate](../../KiwiLean/P25b/Duplicate.lean) preserves a faithful configuration after duplicating three blocks. [Graft](../../KiwiLean/P25b/Graft.lean) lifts a local replacement, and [PictureCrop](../../KiwiLean/P25b/PictureCrop.lean) prunes the side trees. [StageMass](../../KiwiLean/P25b/StageMass.lean) gives a natural number measure for decreasing the number of branches above an elastic edge. The termination argument and final assembly remain open.

### Local copies and boundary crossings

* **48.** [LocalCopy](../../KiwiLean/P25b/LocalCopy.lean) cuts the number of branches before a gate while preserving the labelled diagram up to a common group action. [LabelledAge](../../KiwiLean/P25b/LabelledAge.lean) reduces the ranked statement to finding uniformly capped pictures.
* **7.** [PivotalSquareHex](../../KiwiLean/R404/PivotalSquareHex.lean) and [PivotalOpposition](../../KiwiLean/R404/PivotalOpposition.lean) establish the finite crossing and duality steps for the pivotal event.

### Small Karlin dimensions and the disk lower bound

* **41.** [KarlinSixteen](../../KiwiLean/R411/KarlinSixteen.lean) proves both endpoint conclusions for every dimension through sixteen, every admissible order and every cap. This leaves 4,482 pairs for the unrestricted cap statement.
* **7.** [PivotalDiskLower](../../KiwiLean/R404/PivotalDiskLower.lean) transfers the marked estimate to the actual disk four-arm weight. Given domain charts, the weight times R to the power 5/4 is eventually bounded below by a positive constant.

### A Borel inverse for planar occupation and exact endpoint witnesses

* **25.** [PlaneLaw](../../KiwiLean/S0005/PlaneLaw.lean) gives one Borel decoder on the union of all compactly supported planar laws. [Occupation](../../KiwiLean/S0005/Occupation.lean) recovers the planar occupation measure when the even radial moments and integer angular frequencies are recoverable. [PairAverage](../../KiwiLean/S0005/PairAverage.lean) gives a sufficient criterion for the latter step. The Brownian calculation is still required.
* **41.** [ScoreWitness](../../KiwiLean/R411/ScoreWitness.lean) proves the tabulated derivative lower bounds for every remaining pair using integer-checked rational enclosures for the two endpoint tests.

### Critical four-arm bounds and Brownian moment recovery

* **7.** [Disk order](../../KiwiLean/R404/PivotalDiskOrder.lean) gives two-sided bounds for the critical disk four-arm weight. The [optional ranked module](../../optional/r404-absolute-arm/KiwiLean/R404/RankedFromCriticalArms.lean) supplies the domain charts and proves the bounds unconditionally. What remains is weak convergence of the single sequence of laws at tilt −1. [SnapshotTests](../../KiwiLean/R404/SnapshotTests.lean) proves that this is equivalent to countably many comparisons for finite intersections of padded crossings.
* **25.** [ModeRecovery](../../KiwiLean/S0005/ModeRecovery.lean) derives all even radial levels from the angular modes under the joint moment identities. [RawMoments](../../KiwiLean/S0005/RawMoments.lean) proves integrability for the Brownian law. [HeatLaplacian](../../KiwiLean/S0005/HeatLaplacian.lean) computes the second derivatives needed in the Gaussian transition formula.

### Closing Karlin’s endpoint conjecture

* **41.** [GridTransfer](../../KiwiLean/R411/GridTransfer.lean) and [KarlinBelow](../../KiwiLean/R411/KarlinBelow.lean) handle every cap up to the Chebyshev threshold. Above it [HighDominance](../../KiwiLean/R411/HighDominance.lean) compares the verified interval bounds to the endpoint witnesses. [Karlin](../../KiwiLean/R411/Karlin.lean) combines the ranges, and [IntervalJets](../../KiwiLean/R411/IntervalJets.lean) transfers the conclusion to derivatives within the closed interval.

### A critical-lattice criterion for the near-critical profile

* **7.** [CutoffLimit](../../KiwiLean/R404/CutoffLimit.lean) reduces the negative-tilt limit to fixed cutoffs. [CutoffClose](../../KiwiLean/R404/CutoffClose.lean) bounds the probability of nearby retained activations, and [CutoffFrames](../../KiwiLean/R404/CutoffFrames.lean) expresses the separated terms by tests on the critical field. The [joint theorem](../../optional/r404-absolute-arm/KiwiLean/R404/RankedFromCriticalArms.lean) now follows from the [critical comparisons](../../KiwiLean/R404/CutoffSnapshot.lean) for arbitrarily small cutoffs. Those comparisons remain open.

### Planar Brownian recovery from angular occupation

* **25.** [Uniform](../../KiwiLean/S0005/Uniform.lean) gives one Borel decoder for the full spatial occupation measure and another for the compact trace, proving the planar reconstruction and refuting the original trace non-recovery conjecture. [ScalarPlane](../../KiwiLean/S0005/ScalarPlane.lean) recovers the first coordinate and the absolute value of the second as a joint occupation measure from one angular coordinate. The [scope note](../../S0005-SCOPE.md) records the remaining endpoint and general scalar claims.

### Partition lower bounds and crossing stability

* **12.** [GraphicalPower](../../KiwiLean/R007/GraphicalPower.lean) gives an unconditional lower bound of c n^(−1/4) for the conjugate comparison at every sufficiently large size and for graphicality at every sufficiently large even size. [AverageBallot](../../KiwiLean/R007/AverageBallot.lean) averages the ballot bound at fixed area, and [RobustCount](../../KiwiLean/R007/RobustCount.lean) injects the resulting partitions into the desired event. This does not yield the conjectured sharp exponents or leading constants.
* **7.** [CutoffProtected](../../KiwiLean/R404/CutoffProtected.lean) replaces a single-site deletion by a detour around a small disk for a protected crossing. [CutoffFifthCost](../../KiwiLean/R404/CutoffFifthCost.lean) bounds the probability of the exceptional arm event.

### Scalar occupation and coarse crossing comparisons

* **25.** [AxisRecovery](../../KiwiLean/S0005/AxisRecovery.lean) extracts the next weighted radial level from integer frequencies of the scalar projection. [AxisUnweight](../../KiwiLean/S0005/AxisUnweight.lean) removes the angular variance weight by regularized division. [AxisReadout](../../KiwiLean/S0005/AxisReadout.lean) gives a Borel map to the joint occupation of squared radius and scalar direction, assuming the [moment identities](../../KiwiLean/S0005/Axis.lean) and zero time at the poles. Deriving these hypotheses from general-dimensional Brownian motion remains open.
* **7.** [CutoffCoarseApprox](../../KiwiLean/R404/CutoffCoarseApprox.lean) bounds the loss in replacing marked sites by entire cells for crossings with positive padding. [CutoffCover](../../KiwiLean/R404/CutoffCover.lean) gives a finite set of cell indices independent of the mesh.

### Dominance, cell tests and the angular generator

* **12.** [ComparisonPower](../../KiwiLean/R007/ComparisonPower.lean) proves that a given direction of dominance and comparability in either direction each have probability at least c/n for two independent uniform partitions of n at all sufficiently large n. [CarrierBins](../../KiwiLean/R007/CarrierBins.lean) matches the two partitions by Durfee side and a second integer statistic. The asymptotic equivalents remain open.
* **7.** [CutoffCellSum](../../KiwiLean/R404/CutoffCellSum.lean) reduces the negative-tilt limit to finite sums of masked crossing probabilities. The [joint theorem](../../optional/r404-absolute-arm/KiwiLean/R404/RankedFromCriticalArms.lean) still requires the resulting comparison tests.
* **25.** [AxisGenerator](../../KiwiLean/S0005/AxisGenerator.lean) derives the scalar moment recurrences from scaling and a compensated expectation identity. [AxisSecond](../../KiwiLean/S0005/AxisSecond.lean) proves the two directional derivative formulas away from zero, and [AxisSums](../../KiwiLean/S0005/AxisSums.lean) sums the angular variance over an orthonormal basis.

### Critical counts and Euclidean Gaussian derivatives

* **7.** [CutoffInversion](../../KiwiLean/R404/CutoffInversion.lean) rewrites each pattern in terms of empty-cell probabilities. [CutoffLaplaceLimit](../../KiwiLean/R404/CutoffLaplaceLimit.lean) and [the joint theorem](../../optional/r404-absolute-arm/KiwiLean/R404/RankedFromCriticalArms.lean) now require only comparisons of critical masked crossings weighted by a Laplace transform of one normalized count of important sites. Proving those comparisons remains open.
* **25.** [AxisTrace](../../KiwiLean/S0005/AxisTrace.lean) evaluates the Laplacian in all dimensions. [AxisStein](../../KiwiLean/S0005/AxisStein.lean) proves the coordinate integration-by-parts identity using a transverse normal coordinate to avoid the singular point.

### Scalar recovery in every dimension

* **25.** [Scalar](../../KiwiLean/S0005/Scalar.lean) proves recovery of the joint occupation of squared radius and the scalar direction from that angular coordinate alone for every unit vector and every d ≥ 2. [AxisEquation](../../KiwiLean/S0005/AxisEquation.lean) supplies the heat identity, [AxisPoles](../../KiwiLean/S0005/AxisPoles.lean) excludes atoms at the poles, and [AxisCompensated](../../KiwiLean/S0005/AxisCompensated.lean) derives the moment recurrences. The [terminal-point claim](../../S0005-SCOPE.md) remains open.
* **7.** [MomentNet](../../KiwiLean/R404/MomentNet.lean) constructs separated sets in a prescribed order. [MomentSupport](../../KiwiLean/R404/MomentSupport.lean) proves disjointness of the annuli used in the moment bound.
* **12.** [SignWitness](../../KiwiLean/R007/SignWitness.lean) bounds the probability of an unfavorable sign sum from below. [CoordinateSpread](../../KiwiLean/R007/CoordinateSpread.lean) bounds the fraction of partitions with small contrast or short Durfee side.

### Graphical probabilities tend to zero

* **12.** [GraphicalUpper](../../KiwiLean/R007/GraphicalUpper.lean) proves that both the graphical and conjugate dominance probabilities are at most A exp(−c √log n) for sufficiently large n, hence tend to zero. [WindowIteration](../../KiwiLean/R007/WindowIteration.lean) combines disjoint sign tests and [SparseCuts](../../KiwiLean/R007/SparseCuts.lean) bounds the accumulated error. The asymptotic equivalents and sharp exponents remain open.
* **7.** [MomentNetPrice](../../KiwiLean/R404/MomentNetPrice.lean) bounds the probability that a finite set of distinct sites is important using a product of distance-dependent costs. [MomentRows](../../KiwiLean/R404/MomentRows.lean) sums the cost of inserting one site.
* **25.** [EndReduction](../../KiwiLean/S0005/EndReduction.lean) proves Borel recovery of the terminal point assuming simple cut points and cut times accumulating at one. [EndCompact](../../KiwiLean/S0005/EndCompact.lean) constructs the decoder via compact subsets of the path law. Both cut properties remain to be established for Brownian motion. [CutSegments](../../KiwiLean/S0005/CutSegments.lean) gives rescaled segments and time reversal.

### Separated critical probes and independent partitions

* **7.** [MomentWindow](../../KiwiLean/R404/MomentWindow.lean) bounds the weighted moment of order k by Cᵏ k! and the contribution from pairs closer than η by 9 k² η^(3/4) Cᵏ k!. [MomentSnapshot](../../KiwiLean/R404/MomentSnapshot.lean) uses these estimates to reduce convergence to comparisons of the separated sums. The [ranked reduction](../../optional/r404-absolute-arm/KiwiLean/R404/RankedFromCriticalArms.lean) still requires those comparisons.
* **12.** [ComparisonUpper](../../KiwiLean/R007/ComparisonUpper.lean) proves that, for two independent uniform partitions of n, both the probability of dominance in a specified direction and the probability of comparability tend to zero. The upper bounds are constant multiples of exp(−c √log n). The [iteration](../../KiwiLean/R007/ProbeIteration.lean) is shared with the graphical bound.
* **25.** [CutBarrier](../../KiwiLean/S0005/CutBarrier.lean) proves a lower bound proportional to a for staying to the right of −a and ending with real coordinate in [3,4], for 0 ≤ a ≤ 1. [CutPotential](../../KiwiLean/S0005/CutPotential.lean) proves the conditional evolution of a truncated heat potential, with [logarithmic bounds](../../KiwiLean/S0005/CutEstimate.lean). These estimates are steps toward the two open Brownian cut properties.

### Planar Brownian motion avoids its starting point

* **25.** [CutPolar](../../KiwiLean/S0005/CutPolar.lean) proves almost sure nonreturn to the origin at all positive times through time one. The proof uses a [disk avoidance estimate](../../KiwiLean/S0005/CutEscape.lean) on [countable observation sets](../../KiwiLean/S0005/CutStopping.lean) and path continuity. [CutTube](../../KiwiLean/S0005/CutTube.lean) proves positive probability for tubes around straight lines and [CutPass](../../KiwiLean/S0005/CutPass.lean) adds transverse control to the half-plane estimate.
* **7.** [MomentDensity](../../KiwiLean/R404/MomentDensity.lean) expresses the separated sums as integrals in fixed cell coordinates. [MomentDomination](../../KiwiLean/R404/MomentDomination.lean) bounds the densities away from collisions and [MomentDistance](../../KiwiLean/R404/MomentDistance.lean) controls the spacing test in the mesh limit.
* **12.** [TiltedPrices](../../KiwiLean/R007/TiltedPrices.lean) and [TiltedSpread](../../KiwiLean/R007/TiltedSpread.lean) extend the exact-size counting estimates to nonnegative weights on the other coordinates.

### Fixed-position reduction for the near-critical profile

* **7.** [MomentFixed](../../KiwiLean/R404/MomentFixed.lean) applies a [dominated convergence argument](../../KiwiLean/R404/MomentDominated.lean) to the positive part of the difference between two meshes. The [ranked reduction](../../optional/r404-absolute-arm/KiwiLean/R404/RankedFromCriticalArms.lean) now needs critical probability comparisons at almost every fixed tuple of distinct positions. Those comparisons remain open.

### Polynomial upper bounds for all four partition probabilities

* **12.** [DominanceUpper](../../KiwiLean/R007/DominanceUpper.lean) proves that the graphical, conjugate, ordered and comparable probabilities are each bounded above by A n^(−c) for some A,c > 0 and all sufficiently large n. [PeakPenalty](../../KiwiLean/R007/PeakPenalty.lean) combines disjoint contrasts with exponential moment bounds. Identifying the exponents and proving the asymptotic equivalents remain open.
* **25.** [CutAnnulus](../../KiwiLean/S0005/CutAnnulus.lean) gives logarithmic upper and lower bounds on the chance of avoiding a small disk after a past event. [CutLayer](../../KiwiLean/S0005/CutLayer.lean) computes the probability of the two-sided constraints at one scale of a prospective cut.
* **7.** [MomentConditionalLimit](../../KiwiLean/R404/MomentConditionalLimit.lean) gives a separate route to the fixed-position criterion by conditioning on independent four-arm events in small disks. This route assumes a sharp single-disk asymptotic and comparisons of conditional probabilities. Both assumptions remain open.

### Cut times approach one for planar Brownian motion

* **25.** [CutTerminal](../../KiwiLean/S0005/CutTerminal.lean) proves the cut-time conclusion on continuous path space, using [local cuts](../../KiwiLean/S0005/CutLocalProof.lean), [recurrence](../../KiwiLean/S0005/CutRecurrence.lean) and time reversal. The [scope note](../../S0005-SCOPE.md) describes the one remaining assumption for endpoint recovery by this route.
* **7.** [MomentSplice](../../KiwiLean/R404/MomentSplice.lean) shows when four arms can be joined across two annuli. [MomentAnnularPrice](../../KiwiLean/R404/MomentAnnularPrice.lean) bounds the error from replacing the interior by an arbitrary filling. The [annular criterion](../../KiwiLean/R404/MomentAnnularLimit.lean) still requires comparisons under conditioning and a sharp single-disk law.
* **12.** [PrefixTransfer](../../KiwiLean/R007/PrefixTransfer.lean) bounds probabilities of events depending on the initial partition coordinates using independent geometric counts. [LowDyadicUpper](../../KiwiLean/R007/LowDyadicUpper.lean) then bounds conjugate dominance by a discrete Gaussian survival probability with explicit error terms.

### Gluing separated arm tests and comparing stationary survival

* **7.** [MixBridge](../../KiwiLean/R404/MixBridge.lean) bounds the joint mass of inner and outer tests from below after accounting for the loss at the two cuts. The gluing cost is uniform at large scales. Convergence of the critical tests remains open.
* **12.** [LogCellTilt](../../KiwiLean/R007/LogCellTilt.lean) controls a moving threshold by a Gaussian shift of uniformly bounded cost. [LogCellRate](../../KiwiLean/R007/LogCellRate.lean) identifies the zero-threshold interval law with stationary persistence and bounds the shifted tests at every smaller positive exponential rate.

### Brownian endpoint recovery

* **25.** [UniformEndpoint](../../KiwiLean/S0005/UniformEndpoint.lean) recovers the endpoint and its direction by Borel maps of angular occupation alone. [ConeDecoder](../../KiwiLean/S0005/ConeDecoder.lean) exploits terminal pieces lying inside a wedge, together with the almost sure absence of a return to the wedge vertex within it. This removes the last cut-point hypothesis. See the [complete scope](../../S0005-SCOPE.md).

### Four-arm mixing, stationary upper rates and middle stresses

* **7.** [MixLimit](../../KiwiLean/R404/MixLimit.lean) proves that the difference between the two conditional laws on distant observations tends uniformly to zero as the inner scale shrinks. The result uses the four-arm power comparison and crossing charts and treats square boundaries. The full near-critical limit is still needed.
* **12.** [StationaryUpper](../../KiwiLean/R007/StationaryUpper.lean) identifies a common stationary survival exponent θ and a positive prefactor. For every σ < θ/2, both conjugate dominance and graphical probabilities multiplied by n^σ tend to zero. This does not yet identify their leading constants.
* **34 · R420.** [Stress](../../KiwiLean/R420/Stress.lean) turns derivative generation into degree-one detection. [Reconstruction](../../KiwiLean/R420/Reconstruction.lean) proves affine equivalence from equal middle stresses assuming detection for both configurations. [Anisotropy](../../KiwiLean/R420/Anisotropy.lean) proves that no nonzero middle class of the generic rational parameter quotient of a mod-two homology sphere has square zero in even dimension. [Multiplier](../../KiwiLean/R420/Multiplier.lean) gives an exchange identity. For the natural-coordinate proof, [Lift](../../KiwiLean/R420/Lift.lean) uniquely lifts each quadratic correction under cancellation and local representability, by varying one coordinate at a time. Both detection arguments are still in progress.

### Disk exits, weighted ballots and changes of field

* **7.** [MixDiskLimit](../../KiwiLean/R404/MixDiskLimit.lean) transfers the mixing estimate to Euclidean disk exits for events supported away from the inner hole. Several marked sites still have to be handled jointly.
* **12.** [LowerTransfer](../../KiwiLean/R007/LowerTransfer.lean) gives a lower bound with a positive margin on the central cuts for unconditioned geometric arrays. [BallotEnergy](../../KiwiLean/R007/BallotEnergy.lean) bounds the probability of satisfying the weighted ballot inequalities from an initial buffer. Conditioning on the exact area is still necessary.
* **34 · R420.** [Exchange](../../KiwiLean/R420/Exchange.lean) and [Prolong](../../KiwiLean/R420/Prolong.lean) address the algebraic steps in degree-one detection. [Transfer](../../KiwiLean/R420/Transfer.lean) carries detection to real coordinates by taking coefficients in a basis of the field extension. [Bidegree](../../KiwiLean/R420/Bidegree.lean) proves the vanishing argument in the natural-coordinate proof by comparing a single polynomial coefficient.

### Generic reconstruction, simultaneous marks and geometric cut bounds

* **34 · R420.** [Generic](../../KiwiLean/R420/Generic.lean) proves both derivative generation and labeled affine reconstruction under exactly the generic homology-sphere hypotheses. [Scope and replay](../../P26b-SCOPE.md) distinguishes this theorem from the open natural-coordinate case.
* **7.** [MixAnnularScale](../../KiwiLean/R404/MixAnnularScale.lean) transfers the conditional laws at a bounded number of separated marked sites to laws conditioned on annuli. It retains the mark bits and remote observations.
* **12.** [FullCuts](../../KiwiLean/R007/FullCuts.lean) combines the central event with two weighted ballot estimates to cover the full range of geometric cuts.

### Open disks, partition lower bounds and multiplication on invisible forms

* **7.** [FillLimit](../../KiwiLean/R404/FillLimit.lean) reduces the negative-tilt weak limit to comparisons in open disks at arbitrarily small cutoffs and convergence of the rescaled four-arm probability to a positive constant. The [optional adapter](../../optional/r404-absolute-arm/README.md) carries these two hypotheses to the joint conclusion. The two-sided estimate already proved does not imply convergence on its own.
* **12.** [LowSurvivalLower](../../KiwiLean/R007/LowSurvivalLower.lean) proves a buffered lower bound across the low blocks at each exponent above the stationary rate. [JointBallot](../../KiwiLean/R007/JointBallot.lean) retains the exact total size while imposing the tail ballot and slope constraints, with an explicit error. Combining the blocks and obtaining sharp asymptotics remain open.
* **34.** [Closure](../../KiwiLean/R420/Closure.lean) proves the multiplication law for invisible forms under the socle and injectivity hypotheses. [Crease](../../KiwiLean/R420/Crease.lean) proves a geometric consequence of a nontrivial lift. See [P26b scope](../../P26b-SCOPE.md) for what separates these results from reconstruction in the given coordinates.

### Partition exponents and two geometric reductions

* **12.** [StationaryExponent](../../KiwiLean/R007/StationaryExponent.lean) proves that the negative logarithm of graphical probability divided by log size tends to θ/2 along even sizes. Dominance against the conjugate has the same limit at all sizes. The [scope](../../R007-SCOPE.md) distinguishes these results from comparability of independent partitions and the stronger equivalents.
* **7.** [AmplitudeLimit](../../KiwiLean/R404/AmplitudeLimit.lean) derives the positive four-arm limit from stability of angular tests. The [optional adapter](../../optional/r404-absolute-arm/README.md) reduces the joint conclusion to this stability and the open-disk comparisons.
* **34.** [RowLift](../../KiwiLean/R420/RowLift.lean) reduces the separating height to edge equations and associativity near one origin. [Boundary](../../KiwiLean/R420/Boundary.lean) derives the graph properties from exposed faces. [OddGap](../../KiwiLean/R420/OddGap.lean) gives a conditional obstruction in the odd section.

### Given-coordinate reconstruction, two independent partitions and square crossings

* **34.** [Given](../../KiwiLean/R420/Given.lean) proves recovery and reconstruction conditional on socle duality in dimensions d and d−1 and two injectivity statements in dimension d. The [scope](../../P26b-SCOPE.md) details the construction of the lift and the exclusion of the separating height.
* **12.** [TwinRate](../../KiwiLean/R007/TwinRate.lean) gives the upper estimate at every power below θ for both ordered dominance and comparability of independent partitions.
* **7.** [AmplitudePainted](../../KiwiLean/R404/AmplitudePainted.lean) reduces the negative-tilt weak limit to critical tests with prescribed square colors. The [optional adapter](../../optional/r404-absolute-arm/README.md) derives the joint conclusion from the two remaining comparisons.

### Four logarithmic rates and the reduction to one odd-dimensional sign

* **12.** [DominanceExponent](../../KiwiLean/R007/DominanceExponent.lean) gives all four logarithmic limits. Graphical partitions at even sizes and conjugate dominance have exponent θ/2. Both comparisons of independent partitions have exponent θ. The [scope](../../R007-SCOPE.md) distinguishes these limits from the two leading constants.
* **34.** [PolytopeSocle](../../KiwiLean/R420/PolytopeSocle.lean) proves duality in every dimension. [FigureSlice](../../KiwiLean/R420/FigureSlice.lean) constructs the quotient to a normalized vertex figure. [OddSign](../../KiwiLean/R420/OddSign.lean) reduces reconstruction to a single Hodge–Riemann sign condition on odd-dimensional vertex figures. This sign condition remains open.
* **7.** [AmplitudeCounted](../../KiwiLean/R404/AmplitudeCounted.lean) reduces convergence to square switches and simultaneous comparisons using component counts. [DiskCorner](../../KiwiLean/R404/DiskCorner.lean) bounds the four corner errors for the short annuli. The [optional adapter](../../optional/r404-absolute-arm/README.md) records the current conditional joint theorem.

### Continuous persistence, critical annuli and signatures

* **7.** [AmplitudeAnnularTests](../../KiwiLean/R404/AmplitudeAnnularTests.lean) reduces the near-critical limit to two comparisons using ordinary alternating annuli. Both comparisons remain open. [CorridorSix](../../KiwiLean/R404/CorridorSix.lean) shows that close passages by two distinct spanning components force four open arms and two closed arms.
* **12.** [Exponents](../../KiwiLean/R007/Exponents.lean) proves all four partition rates with θ given by the infimum of the continuous Gaussian survival cost per unit time. It also proves existence of the Gaussian process and its positive survival prefactor. The partition prefactors remain open.
* **34 · P26b.** [MiddleSignature](../../KiwiLean/R420/MiddleSignature.lean) derives the even middle sign from lower signs and Lefschetz. [InertiaHR](../../KiwiLean/R420/InertiaHR.lean) relates the primitive sign to the indices of successive signed forms. [Circuit](../../KiwiLean/R420/Circuit.lean) bounds the dimension of classes supported on a circuit. The odd sign for natural reconstruction remains open.

## Initial snapshot replay

Use the pinned Lean 4.35.0 toolchain. From the repository root, with the project dependencies and Mathlib cache available, run

```sh
bash formalization/replays/check-work-research.sh
```

The [script](../../replays/check-work-research.sh) builds the dependency closure, elaborates the 12 selected modules again with warnings and `sorry` treated as errors, and runs `leanchecker` on those modules. The printed axiom reports cover the named endpoints. A successful focused replay does not certify every imported checkpoint.

| Rank | Source | Progress and remaining step |
| --- | --- | --- |
| 7 · R404 | [NarrowAspectRSW](../../KiwiLean/R404/NarrowAspectRSW.lean) | Reduces the two crossing bounds to one rounded 16∶15 estimate using square overlaps. The narrow estimate and the concrete lattice hypotheses are still required. |
| 12 · R007 | [UniformDurfeeLimit](../../KiwiLean/R007/UniformDurfeeLimit.lean) | Proves the local Gaussian limit and L¹ convergence of the rescaled cell density for the Durfee side of a uniform partition of size n. [Exact conditioning](../../KiwiLean/R007/ExactSizeSideLaw.lean) joins the [profile calculation](../../KiwiLean/R007/ConditionedSideProfile.lean) to the original integer-size law. The [normalizer](../../KiwiLean/R007/NormalizerFormula.lean) now rewrites the integrand once. |
| 12 · R007 | [MovingCapIntegrals](../../KiwiLean/R007/MovingCapIntegrals.lean) | Transfers convergence to moving bounded tests and normalized moving likelihoods under domination. The joint persistence estimates for graphical partitions and dominance remain open. |
| 23 · R033 | [DyadicEndpointTransfer](../../KiwiLean/R033/DyadicEndpointTransfer.lean) | Combines dyadic sign blocks and middle coefficients in a pathwise Kac error bound. Joint sampling and probabilistic error estimates remain. |
| 33 · S0047 | [DirectBand](../../KiwiLean/S0047/DirectBand.lean) | Proves the integer allocation and regularity tests in the eight-column case. The signed representation step remains. |
| 34 · R419 / P26a | [ProjectedScalar](../../KiwiLean/P26a/ProjectedScalar.lean) | Proves the projected derivative identities and scalar action on the moving subspace under the specified prolongation and spectral hypotheses. |
| 41 · R411 | [SplineEnvelope](../../KiwiLean/R411/SplineEnvelope.lean), [HalfLineKernel](../../KiwiLean/R411/HalfLineKernel.lean) | Replays Dot’s low-order spline witnesses, envelope comparisons and finite trigonometric kernel. The general Karlin endpoint remains open. |
| 46 · R418 | [RealResidualAddresses](../../KiwiLean/R418/RealResidualAddresses.lean) | Recovered the 168-module source tree from Dot’s hash-checked archive. Its structural reduction remains separate from the focused replay. |

## Integration details

* [Alternative versions](alternatives.tsv) lists competing blobs by path, with one branch per distinct alternative. Look up its commit in [tips.tsv](tips.tsv) and use `git show COMMIT:PATH` from the repository root to read the original. The table records the merge selection before subsequent proof fixes. All Dot commits remain reachable through merge parents.
* The R398 and R404 refactors follow the record-geometry snapshot when shared code differs. Other lines supply the one-arm, shape and ordinary-state work. The original source for `Dec23GPSNativeFiniteReadout` was absent from the tips. The [two dependent drafts](historical/KiwiLean/R404) are preserved outside the active module tree. Five other R404 sources were recovered from the [native reduction](../dec23/R404-native-prior-reduction.md) and [tail estimates](../dec23/R404-true-core-tail-and-animals.md) using the recorded source digests.
* The finite and Gaussian R007 lines take precedence over overlapping draft versions. Further draft sources remain available. Historical material from completed problems, including R412, is kept [separately](historical). The reviewed source manifests for R412, S0002, S0004, S0006, S0007 and S0012 still match.
* S0047 combines the twist and degree-twelve branches. The [certificate generator](../../optional/s0047-split-square/finite-cyclic-bases/emit-signed-replay.py) reproduced all 40 saved modules byte for byte and supplied the other 246. Full replay also requires the [optional representation theory inputs](../../optional/s0047-split-square/SCOPE.md). Regeneration alone proves no certificate.
* The [R418 archive](../dec23/R418-real-anchors-reduced-cores-c747c1b63bed.md) matched all 17 loose sources and supplied 151 more. Its original replay evidence remains in the archive.
