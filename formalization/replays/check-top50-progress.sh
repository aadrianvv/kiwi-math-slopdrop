#!/usr/bin/env bash
# Strict replay of completed top-50 proofs. Pass a result ID
# for a smaller replay. With no arguments all eleven groups are checked.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# == 0 ]]; then set -- S0005 R407 R419 R411 R418 R408 R420 R007 R033 R406 S0009; fi
modules=()
for result in "$@"; do
  case "$result" in
    S0009)
      while IFS= read -r mod; do modules+=("$mod"); done < replays/s0009-modules.txt
      ;;
    R406)
      while IFS= read -r mod; do modules+=("$mod"); done < replays/r406-modules.txt
      ;;
    R033)
      while IFS= read -r mod; do modules+=("$mod"); done < replays/r033-modules.txt
      ;;
    R007)
      while IFS= read -r mod; do modules+=("$mod"); done < replays/r007-modules.txt
      ;;
    R407|P25a)
      for source in KiwiLean/P25a/*.lean; do
        mod=${source%.lean}
        modules+=("${mod//\//.}")
      done
      ;;
    R408|P25b)
      for source in KiwiLean/P25b/*.lean; do
        mod=${source%.lean}
        modules+=("${mod//\//.}")
      done
      ;;
    R411)
      for source in KiwiLean/R411/*.lean; do
        mod=${source%.lean}
        modules+=("${mod//\//.}")
      done
      ;;
    S0005)
      for source in KiwiLean/S0005/*.lean; do
        mod=${source%.lean}
        modules+=("${mod//\//.}")
      done
      ;;
    R419|P26a)
      for source in KiwiLean/P26a/*.lean; do
        mod=${source%.lean}
        modules+=("${mod//\//.}")
      done
      ;;
    R420|P26b)
      while IFS= read -r mod; do modules+=("$mod"); done < replays/r420-modules.txt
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
