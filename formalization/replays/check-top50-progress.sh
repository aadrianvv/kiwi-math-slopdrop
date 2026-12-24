#!/usr/bin/env bash
# Checked advances after the initial Dot snapshot. Pass one or more result IDs
# for a smaller replay. With no arguments all three groups are checked.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# == 0 ]]; then set -- R404 R419 R411; fi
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
      ;;
    R419|P26a)
      modules+=(KiwiLean.P26a.{PencilBridge,SpectralProjection,RealizeSpectrum,GradedDescent,Prolongation,BasedPencil})
      modules+=(KiwiLean.P26a.{ExtendPencil,ExtendDirections,GenericDirections,AlgebraicLemma,Koszul,RigidityMatrix})
      modules+=(KiwiLean.P26a.{RankTransfer,GenericRigidity,FaceIdeal,FaceReduction,FaceRigidity})
      modules+=(KiwiLean.P26a.{ConeRigidity,GlueRigidity,VertexLinks,ModTwoHomology,SphereRigidity})
      modules+=(KiwiLean.P26a.{EdgeCount,RigidityBound,FaceNumbers})
      modules+=(KiwiLean.P26a.{AnisotropySpecialization,OneDirection,SumOfVariables})
      modules+=(KiwiLean.P26a.{ExtendSpaces,ExtendIdeal,ExtendRegular})
      modules+=(KiwiLean.P26a.{ExtendGrading,ExtendDuality,ExtendReduction,BaseFieldInput})
      modules+=(KiwiLean.P26a.{CanonicalQuotient,CanonicalTrace,CanonicalDuality,CanonicalInput})
      modules+=(KiwiLean.P26a.{ParameterRank,Squarefree,Ridges,FacetPropagation,TopDegree,RigidityInputs})
      modules+=(KiwiLean.P26a.{OrientedFaces,ModTwoChains,RationalChains,ConeContraction})
      modules+=(KiwiLean.P26a.{StarCochains,StarIdeal,StarExact})
      modules+=(KiwiLean.P26a.{StarParameters,ReducedExact,GlobalRegular,ApexVariable,LinkSubstitution})
      modules+=(KiwiLean.P26a.{LinkIdeal,LinkReduction,ParameterPivots,Regularity,TopClass,FacetMonomial})
      modules+=(KiwiLean.P26a.{SocleLink,LowerSocle})
      modules+=(KiwiLean.P26a.{Cartier,CartierIdeal,CartierDirections,CartierRows,ModTwoAnisotropy})
      modules+=(KiwiLean.P26a.{CoefficientRank,LiftRelations,LiftSpanning,ClearDenominators,PrimitiveCoefficients})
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
      ;;
    *) echo "Unknown result $result" >&2; exit 2 ;;
  esac
done
lake build "${modules[@]}"
lake env bash -euc '
  for mod in "$@"; do
    lean -j1 -DwarningAsError=true --error=hasSorry "${mod//./\/}.lean"
  done
  leanchecker --verbose "$@"
' replay "${modules[@]}"
