#!/usr/bin/env bash
# Replay the new work-lean endpoints separately from completed ranked proofs.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# == 0 ]]; then set -- R404 R007 R033 S0047; fi
modules=()
split=()
for result in "$@"; do
  case "$result" in
    R404)
      modules+=(KiwiLean.R404.{RingRoughChildPrice,RingRoughRowStep,RingRoughRowBudget,RingRoughTripleGrid,RingRoughTriplePatch,RingRoughTripleUniform,RingRoughMissTriple,RingRoughAttachment,RingRoughForkChain,RingRoughForkGrid,RingRoughForkPrice,RingRoughForkTransit,RingRoughForkCrop,RingRoughTubeAnchor,RingRoughDeleteFork,RingRoughInteriorRead,RingRoughInteriorPrice,RingRoughCompactSwitch,RingRoughCompactPrice,RingRoughConditionalPrice,RingRoughConditioningDisk,RingRoughExperiment,RingRoughSupportFloor,RingRoughCompactTransfer,RingRoughCompactSharp,RingRoughPositivePrice,Dec25CorridorArmInnerOrder,Dec25CorridorFaceSlide,Dec25CorridorFaceDistribution,Dec25CorridorRankedFromFaces,Dec25CorridorFixedShapeAnnulus,Dec25CorridorOriginAnnularSource,Dec25CorridorRankedRingFloor,Dec25CorridorRankedConditioning,Dec25CorridorReferenceRings,Dec25CorridorOpenArmPrices,RingRoughBuffered,RingRoughPositiveSharp,RingRoughPhysicalPanel,RingRoughChartPanel,RingRoughFixedSharp,RingRoughSlope,RingRoughChartSpace,RingRoughChartRoom,RingRoughSourceScale,RingRoughChartReplica,RingRoughReplicaTags,RingRoughPhysicalSharp,RingRoughCountable,RingRoughJointNet,RingRoughJointPrice,RingRoughComponentLimit,RingRoughCoupled,RingRoughProduct,RingRoughSequence,RingRoughSnapshot,RingRoughCoupledSharp,RingRoughJointCoupling,RingRoughCenterSupport,RingRoughColorAverage,RingRoughPaintedCount,RingRoughPlateCoupling,RingRoughCoupledSnapshot,RingRoughGatePrice,RingRoughPlateTests,RingRoughGateScales,RingRoughGateMatrix,RingRoughGateSnapshot,RingRoughGateSpan,RingRoughNetCollar,RingRoughNetRead,RingRoughNetPrice,RingRoughFilledBits,RingRoughNetSnapshot,RingRoughNetStable,RingRoughFilledTuple,RingRoughGateBanks,RingRoughBareGate,RingRoughBarePrice,RingRoughGateClear,RingRoughBareSnapshot,RingRoughMarkCell,RingRoughMarkInterior,RingRoughMarkPixel,RingRoughPaintOracle,RingRoughRaster,RingRoughRasterBracket,RingRoughRasterPrice,RingRoughRasterSnapshot,RingRoughRouteSeparation,RingRoughTransitColor,RingRoughRouteLabels,RingRoughRouteOrder,RingRoughRouteSectors,RingRoughRouteTest,RingRoughRouteLink,RingRoughRouteLower,RingRoughRouteScale,RingRoughRouteCost,RingRoughRouteSignal,RingRoughRouteBracket,RingRoughRouteSurface,RingRoughRouteAngular,RingRoughRouteCauchy,RingRoughRouteNest,RingRoughRouteRegular,RingRoughRouteSnapshot,RingRoughRouteStable,RingRoughRouteTuple,RingRoughAtlas,RingRoughAtlasPanel,RingRoughAtlasPrice,RingRoughAtlasRead,RingRoughAtlasSnapshot,RingRoughAtlasSquare,RingRoughAtlasStable,RingRoughAtlasTransfer,RingRoughPortal,RingRoughPortalBracket,RingRoughPortalCover,RingRoughPortalScale,RingRoughPortalSignals,RingRoughPortalTest,RingRoughSignalAngular,RingRoughSignalCauchy,RingRoughSignalColours,RingRoughSignalCountable,RingRoughSignalCoupling,RingRoughSignalDraw,RingRoughSignalInterval,RingRoughSignalLaw,RingRoughSignalLimit,RingRoughSignalPaths,RingRoughSignalPortals,RingRoughSignalPositive,RingRoughSignalSnapshot,RingRoughSignalSpace,RingRoughSignalTuple,RingRoughMeshCompare,RingRoughMeshGeometry,RingRoughMeshPrice,RingRoughMeshRead,RingRoughMeshSlide,RingRoughMeshSquare,RingRoughMeshTransfer,RingRoughBankAngular,RingRoughBankPortal,RingRoughBankPrice,RingRoughBankSector,RingRoughBankWalk,RingRoughBanks,RingRoughMeshSnapshot,RingRoughBankProbe,RingRoughBankClean,RingRoughBankExterior,RingRoughBankRaster,RingRoughBankShell,RingRoughBankSnapshot,RingRoughWallOrder})
      ;;
    R007)
      modules+=(KiwiLean.R007.{ExitStencilCensus,ActualExitStencilEnergy,ExitStencilWhiteLimit,OrdinaryExitObservation,OrdinaryExitWhiteLimit,OrdinaryExitMeshTransfer,OrdinaryExitPairTransfer,OrdinaryLocalWhiteMoment,OrdinaryWhitePrefix,OrdinaryExitDeletion,OrdinaryFullExitApproximation,OrdinaryExitCurve,OrdinaryExitModulus,OrdinaryExitPairModulus,OrdinaryMacroUniformReserve,OrdinaryPinnedMeshPrice,OrdinaryJointSignTransfer,OrdinaryExitGrid,OrdinaryExitMinimum,OrdinaryMacroUniformCoupling,OrdinaryPermanentAllBudgets,OrdinaryTrueNonfreeWing,OrdinaryMacroMinStrip,OrdinaryMacroCouplingRate,OrdinaryMacroFiniteReadout,OrdinaryMacroRelativeRate,OrdinaryMacroReplacement,OrdinaryPermanentExitStrip,OrdinaryPermanentExitMinimum,OrdinaryRightLawTransfer,OrdinaryTrueExitApproximation,OrdinaryIntegerExitApproximation,OrdinaryFixedExitMark,OrdinaryIntegerExitCap,OrdinaryEntrancePacketTail,OrdinaryTrueEntranceTailPrice,OrdinaryEntranceProjection,OrdinaryEntranceRounding,GenuineFiniteEntrance,IndependentMacroReadout,OrdinaryEntranceCapWeight,OrdinaryFreshSingleton,OrdinaryMacroCommonDirection,OrdinaryMacroPermanentCoupling,OrdinaryTrueFreshWing,OrdinaryTruePacketRead,OrdinaryMaskedCharge,OrdinaryEntranceBlockRead,OrdinaryEntranceCapRead,OrdinaryEntranceFresh,OrdinaryEntranceMinimum,OrdinaryHybridTrueCensus,OrdinaryTerminalReferenceFloor,OrdinaryEntranceMinPrice,OrdinaryIntegerEntranceCap,OrdinaryJointCapLaw,OrdinaryGibbsMacroCoupling,OrdinarySplitRotationBill,OrdinaryPermanentGrid,OrdinaryPermanentSlice,OrdinaryPermanentOuter,OrdinaryRelativeTerminalMark,OrdinaryJointIntegerCaps,OrdinaryCommonLimit,OrdinaryCompactSoftPrice,OrdinaryFamilyLimit,PositiveRawCapObservables,OrdinaryCompactLimit,OrdinaryIntegerTube,OrdinaryMiddleLoss,OrdinaryRetainedPrice,OrdinaryRetainedApproximation,OrdinaryRetainedLimit,OrdinaryWallError,OrdinaryWallLimit,OrdinaryWallPositive,OrdinaryGibbsEquivalent,OrdinaryModalCoefficient,OrdinaryModalSharp,UniformPartitionPowers,GraphicalLeadingConstants,ExactTwoAreaOrderUpper,ExactTruePairedUpper,ExactCanonicalPairedUpper,ExactTwoAreaAE,ExactRankedAE,ExactRealizedBoxLower,ExactScaledRealized,ExactJointCauchy,ExactLateKernelMargin,ExactWeakRealizedPrice,ExactStationaryLowBox,ExactQuarterFloor,ExactCentralPairOrder,ExactDyadicPinnedBracket,ExactCompleteLateLimit,ExactWeightedQuarterLaw,ExactWeightedNonzero,ExactUniformLatePrice,SharpComparisonOrder,ExactCompensatedBound,ExactCompensatedKernel,ExactWeightedLocalKernel,OrdinaryPhysicalSlope,ExactRankedQuarterLimit,OrdinaryAreaSum,OrdinaryAreaSumCoupling,OrdinarySlopeMarkedOuter,OrdinarySumLoad,OrdinarySumSensor,ExactQuarterOrthant,OrdinarySumReplacement,ExactQuarterLayer,ExactQuarterLayerLimit,OrdinarySumExport,OrdinarySumThreshold,ExactOrthantUnique,ExactOrthantPort,OrdinaryTiltedExit,OrdinaryTiltedMinimum,OrdinaryTiltedTransfer,ExactWeakOrthants,ExactDampedMass,ExactQuarterMassCap,OrdinaryMarkedCaps,OrdinaryMarkedPrice,OrdinaryTiltedMark,OrdinaryMarkedLimit,OrdinaryMarkedWall,ExactRawOrthantLimit,OrdinaryRetainedSumTail,OrdinaryRetainedContrastTail,ExactRawTails,ExactReflectedBox,ExactTightUpgrade,ExactWeightedTight,PartitionConstants})
      ;;
    R033)
      modules+=(KiwiLean.R033.{SequenceRefresh,GoodSuffixMinorant,SuffixUniqueness,SuffixPriceUnique,CommonPrefixBox,ReversePrefixPrice,ReverseEnvelope,ReverseContinuumBox,ReverseCuts,ReverseShave,ReverseTests,ReverseFiniteTest,ReverseLikely,ReverseConditional,PhysicalReverseTest,SignedRadialPrice,SignedReverseTests,ReverseObservation,SignedReverseLimit,ReverseLimitCut,ReversePhysicalPath,PhysicalPathObservation,ReversePulseLipschitz,PrefixInvariantFactor,ReverseCutModulus,ReverseFarGap,ReverseFreshBoundary,ReverseHistoryTight,ReverseHistoryVanish,ReverseJointLimit,ReversePathCluster,ReversePathCompact,ReversePathDecay,ReversePathTight,ReversePrefixLaw,ReverseRows,ReverseSplitFactor,DyadicHistoryLaw,IndependentConditionedPrefix,PhysicalReverseHistory,ReverseGaussianChain,ReverseGaussianLaw,ReverseHistoryConvergence,ReverseHistoryUnique,ReversePhysicalBlock,ReversePhysicalProduct,ReversePhysicalRows,ReversePrefixDecay,ReverseProposals,ReverseRemoteProposal,ReverseTrialTail,SignedHistoryEvent,SignedHistoryInvariant,SignedJointHistory,DyadicStationarity,DyadicSymmetricConvergence,DyadicUpdates,FiniteReverseConvergence,LocalReverseWindows,ReverseLocalConvergence,ReverseTrialInvariant,SymmetricHistoryWindows,SymmetricReverseWall,PhysicalTerminalPath,ReverseHeightMoment,ReverseHeightSection,ReverseSlabPosterior,ReverseWindowChain,ReverseWindowHeight,ReverseWindowLaw,ReverseWindowPosterior,ReverseWindowProduct,ReverseWindowProfiles,ReverseWindowShave,ReverseWindowTests,SignedHistoryProduct,WindowHistories,WindowHistoryStationary,WindowHistoryTight,PhysicalTerminalConditioned,PhysicalTerminalConvergence,PhysicalTerminalFour,PhysicalTerminalLaw,PhysicalTerminalWindows,WindowHistoryConvergence,WindowHistoryGood,WindowHistoryInvariant,WindowTilt,WindowTiltRestrict,WindowTwice,SectionSelector,ReverseWindowSuffix})
      ;;
    S0047)
      split+=(KiwiLean.S0047.{EnlargedTwelveResidualGeometry,EnlargedTwelveResidualProfiles,EnlargedTwelveResidualTiles,EnlargedTwelveResidualRows,EnlargedTwelveResidualCuts,EnlargedTwelveResidualTwisted,EnlargedTwelveResidualDirect,EnlargedTwelveResidualTransfer,EnlargedTwelveResidualPacking,EnlargedTwelveResidualInterfaces,EnlargedTwelveResidualOptimal,EnlargedTwelveClosedCorner,EnlargedTwelveRowData,EnlargedTwelveRowEnvelope,EnlargedTwelveThinPrefix,EnlargedTwelveHighClassifier,EnlargedTwelveFreeColumns,EnlargedTwelveHighPacking,EnlargedTwelveBandOrder,EnlargedTwelveHighBands,EnlargedTwelveHighTiles,EnlargedTwelveHighOptimal,EnlargedTwelveHighPlacements,EnlargedTwelvePieri,EnlargedTwelveColumnChain,EnlargedTwelveRowChain,EnlargedTenWideWaste,EnlargedTenWideActual,EnlargedTenWideCuts,EnlargedTenWideTableaux,EnlargedTenFlexibleReserve,EnlargedTenCorner,EnlargedTwelveHighMaps,EnlargedMarkedRegularTransfer,EnlargedTenSecondCorner,EnlargedTenSignedBand,EnlargedTenSixRows,EnlargedTwelveMarkedSigned,EnlargedTenRowPacking,EnlargedTenShortCorner,EnlargedShortSignedColumns,EnlargedShortSignedHigh,EnlargedShortSignedRows,EnlargedTenFifthRow,EnlargedTenFiveColumns,EnlargedTenFiveSigned,EnlargedTenResidualSigned,EnlargedTenSmallProfiles,EnlargedTwelveHighActual,EnlargedTenOddRows,EnlargedTenSmallActual,EnlargedTenThroughNine,EnlargedShortFourthSeed,EnlargedShortOptimal,EnlargedTenEvenRows,EnlargedTenDepthThreeTable,EnlargedTenDepthThreeCuts,EnlargedTenDepthThreeActual,EnlargedTenLastRowTable,EnlargedTenLastRowCuts,EnlargedTenDepthThreeComplete,EnlargedTenLastProfiles,EnlargedTenPairActual,EnlargedTenPairShort,EnlargedTenPairTable,EnlargedTenPairTall,EnlargedTenOptimal,EnlargedTenSixCuts,EnlargedTenSixData,EnlargedTenSixSeeds,EnlargedTenSixTable,EnlargedTenSixTransfer,FiniteShortPrefix,EnlargedAllOptimal,FiniteAtlas15Data,FiniteAtlas15,FiniteEndpointCharacter,FiniteRimEndpoint,FiniteStripInduction,FiniteStripPrefix,FiniteTrianglePeelActual,FiniteAtlas16,FiniteAtlas16Data,FiniteAtlas17,FiniteAtlas17Checks,FiniteAtlas17Data,FiniteAtlas18Data,FiniteListCertificate})
      ;;
    *) echo "Unknown result $result" >&2; exit 2 ;;
  esac
done
if ((${#split[@]})); then
  stage=$(mktemp -d)
  if [[ -z "${SAXL_SRC:-}" ]]; then
    SAXL_SRC=$stage/src
    python3 optional/s0047-split-square/reconstruct-saxl.py --output "$SAXL_SRC"
  fi
  if [[ -z "${TAUCETI_SRC:-}" ]]; then
    TAUCETI_SRC=$stage/tau
    python3 optional/s0047-finite-work/reconstruct-tauceti.py "$TAUCETI_SRC" --include-lr
  fi
  python3 replays/dec25-split-deps.py --tauceti "$TAUCETI_SRC" "$SAXL_SRC" "${split[@]}" > "$stage/order"
  lake env bash -euc '
    stage=$1
    export LEAN_PATH="$stage/out:$LEAN_PATH"
    while read -r mod; do
      path=${mod//./\/}.lean
      out="$stage/out/${path%.lean}.olean"
      mkdir -p "$(dirname "$out")"
      root=.
      if [[ $mod == OAI.* ]]; then root=$2; fi
      if [[ $mod == TauCeti.* ]]; then root=$3; fi
      lean -j1 --error=hasSorry -R "$root" -o "$out" "$root/$path"
    done < "$stage/order"
    shift 3
    for mod in "$@"; do
      lean -j1 -DwarningAsError=true --error=hasSorry "${mod//./\/}.lean"
    done
    leanchecker --verbose "$@"
  ' replay "$stage" "$SAXL_SRC" "$TAUCETI_SRC" "${split[@]}"
fi
if ((!${#modules[@]})); then exit 0; fi
lake build "${modules[@]}"
exec lake env bash -euc '
  for mod in "$@"; do
    lean -j1 -DwarningAsError=true --error=hasSorry "${mod//./\/}.lean"
  done
  leanchecker --verbose "$@"
' replay "${modules[@]}"
