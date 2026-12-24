#!/usr/bin/env bash
# Checked advances after the initial Dot snapshot. Pass one or more result IDs
# for a smaller replay. With no arguments all five groups are checked.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# == 0 ]]; then set -- R404 R419 R411 R418 R407; fi
modules=()
for result in "$@"; do
  case "$result" in
    R404)
      bash optional/r404-schoenflies/prepare.sh
      modules+=(KiwiLean.R398.Dec23CriticalStripWindows)
      modules+=(KiwiLean.R404.{RSWIncrement,StrictBoardLines,InnerBoardGluing,FiniteRSWEquivalence,NarrowStep,ThreeProjection})
      modules+=(KiwiLean.R404.{ProjectionBK,ProjectionCrossing,LargeWalkBarrier,TiltedBound})
      modules+=(KiwiLean.R404.{ProjectionOrient,ProjectionGrid,ProjectionRSW})
      modules+=(KiwiLean.R404.{NolinLengthGuard,CriticalArmDecay,FiniteOSSS,ColumnExploration,SubcriticalSquares})
      modules+=(KiwiLean.R404.{Dec24GPSPivotalWindowCore,NolinLengthFromArms,NolinPrintedStrips})
      modules+=(KiwiLean.R404.{Dec23ReferenceEvents,UpperProduct,NolinCriticalStrips,NolinMarkerScale})
      modules+=(KiwiLean.R404.{NolinMarkerFromFour,NolinProfileInputs,CriticalProfileInputs,CriticalShortcutInputs})
      modules+=(KiwiLean.R404.{PartialHarris,CrossGates,CrossGateExtension,LandedFromGates,NormalizedGate})
      modules+=(KiwiLean.R404.{Dec24GPSCofinalSpatialEq6,LogarithmicRusso,GateLogarithmic,GateAreaExtension})
      modules+=(KiwiLean.R404.{GateCriticalTransfer,GateSeparation})
      modules+=(KiwiLean.R404.{GateCutGrid,GateSimpleArms})
      modules+=(KiwiLean.R404.{ProfileFromFourWords,ProfileFromCriticalArms,ShapeFromCriticalArms})
      modules+=(KiwiLean.R404.{GateAllArms,GateTransport,GateRouting})
      modules+=(KiwiLean.R404.{GateRoutingPrice,GateRoutingLower,GateRim,GateAlternation,GatePorts})
      modules+=(KiwiLean.R404.{GateMeshCurves,GateRimMetric,GateFanCurves,GateCriticalLower})
      modules+=(KiwiLean.R404.{TriangularRectPivotalUpper,TriangularRectPivotalSum,GateJointPivot,GateJointEstimate,GateJointAperture})
      modules+=(KiwiLean.R404.{GateCentralLower,GateShellDrift})
      modules+=(KiwiLean.R404.{BlockVariation,BlockComparison,BlockShortcut,BlockBoard})
      modules+=(KiwiLean.R404.{GateLocalClear,GateLocalLower})
      modules+=(KiwiLean.R404.{BlockSquare,BlockDetour,BlockCircuit,BlockUniform})
      modules+=(KiwiLean.R404.{BlockGrid,BlockMesh,BlockGrowth,ExteriorArms,BlockCut,BlockExterior})
      modules+=(KiwiLean.R404.{GateLongLower,ExteriorPatch,ExteriorSelection,ExteriorOrder,ExteriorCurves})
      modules+=(KiwiLean.R404.{ExteriorRoute,ExteriorMesh,ExteriorPivot,ExteriorHarris,ExteriorPrice})
      modules+=(KiwiLean.R404.{GateGuard,GateScaleResponse,GateFromCriticalArms})
      modules+=(KiwiLean.R404.{Dec23CriticalAnchoredPowers,Dec23CriticalOnlyFourWindow,Dec23TwoSignArmPhases})
      modules+=(KiwiLean.R404.{HexLayer,HexRing,HexFan,HexCut,HexWires,HexClip})
      modules+=(KiwiLean.R404.{SwitchReveal,SwitchInterface,SwitchSectors,SwitchProtection,SwitchComparison})
      modules+=(KiwiLean.R404.{SwitchJoin,SwitchMicro,SwitchAnnuli,SwitchPrices})
      modules+=(KiwiLean.R404.{Dec23NegativeAnchorSqueeze,Dec23MovingOppositeStates,Dec23AllMovingStatesFromOneNegative,ZeroAnchor,StaticAnchor})
      modules+=(KiwiLean.R404.{MonotoneSwap,MonotoneSwapBK,GuardContinuity,GuardZero})
      modules+=(KiwiLean.R404.{HalfArm,HalfCap,HalfAnchor,HalfCount,HalfExpectation,HalfPrice,HalfDefect})
      modules+=(KiwiLean.R404.{CutPrefixes,CutCollision,CutEvents})
      modules+=(KiwiLean.R404.{VariableLaw,VariableHarris})
      modules+=(KiwiLean.R404.{SquareAccess,SquareCut,SquareWires,ExteriorToggle})
      modules+=(KiwiLean.R404.{CutPrice,CutSeparation,GateSharp})
      ;;
    R419|P26a)
      for source in KiwiLean/P26a/*.lean; do
        mod=${source%.lean}
        modules+=("${mod//\//.}")
      done
      ;;
    R411)
      modules+=(KiwiLean.R411.{SplineEnvelope,SplineRegularity,SplineWitness,ChebyshevEndpoint})
      modules+=(KiwiLean.R411.{FourKnotData,FourKnotEnvelope,FourKnotWitness,EndpointDilation})
      modules+=(KiwiLean.R411.{HalfLineEstimate,KernelTransform,HigherModes,KernelAddition})
      modules+=(KiwiLean.R411.{KernelMoments,KernelRoots,KernelExistence,KernelDerivatives})
      modules+=(KiwiLean.R411.{KernelEnergy,FilterEnergy,ResolventFilter,FirstTest})
      modules+=(KiwiLean.R411.{FirstTestRatio,FirstEndpoint,FirstTestTheorem})
      modules+=(KiwiLean.R411.{FractionalMonotone,FractionalBound,FractionalGaussian,FractionalJet,FractionalTest})
      modules+=(KiwiLean.R411.{FractionalMultiplier,MultiplierNorm})
      modules+=(KiwiLean.R411.{KernelSpectrum,KernelFourier,FractionalInversion,FractionalHighest})
      modules+=(KiwiLean.R411.{OscillationChord,OscillationDensity,OscillationBranch})
      modules+=(KiwiLean.R411.{PhaseJacobian,ConvexPhase,StationaryChord,PhaseMonotonicity})
      modules+=(KiwiLean.R411.{PositiveFrequencies,ReciprocalPhase,ReciprocalTail,FractionalUniform})
      modules+=(KiwiLean.R411.{SpectralArgument,KernelPhase,SecondTest,SecondEndpoint,SecondTestTheorem})
      modules+=(KiwiLean.R411.{RationalSine,RationalReference,RationalFractional,SecondCertificate,SmallRatios,SmallReference})
      modules+=(KiwiLean.R411.{SmallFractional,SmallOrders,LargeSigma,LargeReference,LargeOrders})
      modules+=(KiwiLean.R411.{MiddleTrig,MiddleSteps,MiddleProduct,MiddleSigma,MiddleExponent,MiddleOrders,NearLarge})
      modules+=(KiwiLean.R411.{NearMiddle,CentralBounds,CentralGrid,CentralOrders,OrderComparison})
      modules+=(KiwiLean.R411.{StationaryNodes,NearNodal,NodeProducts,CentralInterpolation})
      modules+=(KiwiLean.R411.{FirstNodeEnergy,CentralDynamics,NodeBarrier,WeightedEnergy,EnergyComparison,CentralDecay})
      modules+=(KiwiLean.R411.{CentralTheorem,CentralParameters,NearProduct,NearRemainder,NearInterpolation,NearGrid,StationaryComparison})
      modules+=(KiwiLean.R411.{NodalRolle,NodeFactorization,ChebyshevZeros,ChebyshevNodes,NodalValues})
      modules+=(KiwiLean.R411.{NodalPolynomial,NodalAgreements,NodalVariation,TailCoefficient,NodalInterpolation,StationaryNodal})
      modules+=(KiwiLean.R411.{IntervalNormalization,StationaryInterval})
      modules+=(KiwiLean.R411.{NodalAlternation,NodalDouble,NodalPerturbation,NodalExtrema,NodalComparison})
      modules+=(KiwiLean.R411.{StationaryReduction,IntervalDilation,KarlinReduction})
      modules+=(KiwiLean.R411.{JetSplice,JetSpliceBounds,FrozenInterval,FrozenComparison})
      modules+=(KiwiLean.R411.{CollarProduct,CollarGain,CollarCapped,CollarSum,PolynomialBarrier,BarrierIteration,CollarTerms})
      modules+=(KiwiLean.R411.{CollarCone,CollarPairs,CollarSigns})
      modules+=(KiwiLean.R411.{CollarVariation,CollarTaylor,CollarPolynomial,CollarSplit,CollarAlternant})
      modules+=(KiwiLean.R411.{WeakVariation,ContactSpacing,AlternantReduction})
      modules+=(KiwiLean.R411.{JetCompactness,FrozenMaximizer,FrozenSeparation,DualContacts,DualKernel,DifferenceKernel,DifferenceSigns})
      modules+=(KiwiLean.R411.{DifferencePasses,ContactTransfer,KernelSignals,LimitedSignals,KernelPartition,SmoothRamp})
      modules+=(KiwiLean.R411.{JetSlack,KernelSaturation,SaturatedPieces,KarlinHigh})
      modules+=(KiwiLean.R411.{CentralShort,NodeGaps,NodeAmplitudes,NodeDilation,NearLow,KarlinLow,KarlinLarge})
      modules+=(KiwiLean.R411.{PolynomialCap,KarlinLowCaps})
      ;;
    R418)
      modules+=(KiwiLean.R418.{Compression,Assembly,FinitePalette,SetIndiscernible,ExteriorRamsey,CanonicalOrbitTypes})
      modules+=(KiwiLean.R418.{ActualOrbitExtension,TupleCodingGrid,HiddenParameterOrder,MarkerEntropy,GrowthLimit,StrideLowerRate})
      modules+=(KiwiLean.R418.{AnchoredShuffle,NormalizedOrbitBounds,HiddenOrderGrowth,TupleCodingGrowth,FiniteInvariantFormulas,StronglyMinimalOrbitGeometry})
      modules+=(KiwiLean.R418.{IndiscerniblePairCoding,NamedIndiscernibleSet,UniqueIndiscernibleAnchor,CutProfileBase,MutualCutBridge,SingletonCutBase})
      modules+=(KiwiLean.R418.{SingletonCriteriaBase,SingletonCutTools,SingletonCut,UnaryCutCoordinates,TwoBank,RobustCut})
      modules+=(KiwiLean.R418.{UnaryCutBank,OrbitCompactness,DenseIndiscernibleCopy,NamedTupleDenseStretch,BinaryShattering,OrderWitness})
      modules+=(KiwiLean.R418.{ComponentCompression,PatchTransfer,ComponentPalette,PersistentComponent,OwnPersistentPatch,ComponentAction})
      modules+=(KiwiLean.R418.{ComponentHalfGraphs,TupleUnaryCut,CanonicalFiniteTypes,ModelPatternTransfer,PointwisePermutationClosure,CanonicalAutomorphisms})
      modules+=(KiwiLean.R418.{CanonicalCategoricity,CellularActions,QuotientTrichotomy,FirstOrderTrichotomy,ModelTupleOrders,StableIndiscernibleSets})
      modules+=(KiwiLean.R418.{DiagonalMarkerData,DiagonalCrossedShifts,SingletonSwitches,MarkerFamilyExtraction,SingletonDichotomy,EndlessTriviality})
      modules+=(KiwiLean.R418.{OmegaShellActions,WreathSeries,DecorationGraphs,WreathOrbitTypes,CellularDecorationSeries,ExteriorSetTransport})
      modules+=(KiwiLean.R418.{TwistedBurnside,InfiniteStabilizerBurnside,IntrinsicPaletteActions,OccupiedSetPattern,TrueSetDecorations,SetOrbitDecorationEmbedding})
      modules+=(KiwiLean.R418.{UnlabelledAssemblyEndpoint,OrbitAllowances,FiniteCoverRate,ColourAmplification,CellularLabelled,LabelledOccupancy})
      modules+=(KiwiLean.R418.{ShufflePositions,VariableBlockShapes,LabelledPartitionCount,OccupancySeries,LabelledAssemblyEndpoint,FiniteCoverTupleRate})
      modules+=(KiwiLean.R418.{OmegaShellFiniteRank,IntrinsicOmegaShell,InvariantPartitionHeight,OmegaPartitionCongruences,IntrinsicTranspositionFibres,IntrinsicAlgebraicity})
      modules+=(KiwiLean.R418.{PointPairWitness,IndiscernibleSetSupport,FiniteParameterDeletion,FiniteRateOrdinaryStability,PatchCut,PersistentProfile})
      modules+=(KiwiLean.R418.{MarkedOrbitCount,UnlabelledFrame,LabelledFrame,LocalTransport,MovingMarker,BankCut})
      modules+=(KiwiLean.R418.{OrderMarker,BankOrder,BankFrame,PatchBankProof,FrameBounds,QuantitativePatch})
      modules+=(KiwiLean.R418.{ContactThinning,ContactRows,ContactReservoir,ContactCriterion,QuantitativeComponent,TupleSetComparison})
      modules+=(KiwiLean.R418.{GenuineComponentPalettes,OrderedExtraction,ComponentOrderExclusion,LabelledLimitReduction,UnlabelledLimitReduction,CountableTrace})
      modules+=(KiwiLean.R418.{ClassificationReduction,StableQuotientReduction,StableSetContacts,CanonicalSetAnchor,ContactFibres,ContactTest})
      modules+=(KiwiLean.R418.{ContactOverlap,FourPointFibre,FibreTransport,InvariantQuotientRank,InvariantQuotientOligomorphy,AdmissibleSetPalettes})
      modules+=(KiwiLean.R418.{FiniteSpectralBudget,WeightedGraphInflation,SupportedBlockActions,SupportedDecorationPalette,AdmissibleSetEmbedding,InflatedOrbitTransport})
      modules+=(KiwiLean.R418.{OrdinaryRadii,RelativeDecorationSeries,CanonicalQuotientLayers,ActionFactor,CanonicalReducedCore,FiniteSupportEscape})
      modules+=(KiwiLean.R418.{CommutatorSwap,InfiniteContact,ContactGrid,NestedFibres,ContactOrder,DefinableFactorTransfer})
      modules+=(KiwiLean.R418.{OrdinaryRadiiLabelled,OrdinaryRadiusSetEndpoint,ReducedPointPairCameron,NativeHereditaryPartitions,FirstOrderNativeCameron,FactorOrbitGrowth})
      modules+=(KiwiLean.R418.{GenericTransportSwaps,StronglyMinimalDisintegrated,StronglyMinimalTransport,GenericCorrespondenceGrid,StronglyMinimalCircuits,StronglyMinimalCanonical})
      modules+=(KiwiLean.R418.{CounterexampleResidual,CameronLimits})
      ;;
    R407)
      modules+=(KiwiLean.P25a.{JointOrbits,Residual,Classes,GuardActions,SupportedGluing})
      modules+=(KiwiLean.P25a.{TreeCode,SetGluing,GuardPalette,GuardTrees,Exponential,RowContacts})
      modules+=(KiwiLean.P25a.{FreshTransport,MarkerClasses,FreshMarker,CutCriteria,PatchUnion})
      modules+=(KiwiLean.P25a.{DenseEM,SeparatedRows,CellPalette,RetainedRows,CarrierFamilies,OrderedCuts})
      modules+=(KiwiLean.P25a.{GrowthFromPatches,OrderTests,FourPointExclusion,UniformOrder,MutualRows})
      modules+=(KiwiLean.P25a.{FramePlacement,FrameBreak,FrameTheorem})
      ;;
    *) echo "Unknown result $result" >&2; exit 2 ;;
  esac
done
lake build "${modules[@]}"
exec lake env bash -euc '
  for mod in "$@"; do
    lean -j1 -DwarningAsError=true --error=hasSorry "${mod//./\/}.lean"
  done
  leanchecker --verbose "$@"
' replay "${modules[@]}"
