import KiwiLean.R404.Dec24GPSCofinalOneInnerSource
import KiwiLean.R404.Dec24PublishedSixOriginProvider
/-! Global spatial cutoff from ordinary unmarked percolation sources.
The only six-arm estimate is at the origin and outer radius one, the four-arm
upper estimate has a single regular inner circle, and each Nolin six-word
comparison may have its own neighbourhood and constant. The same signed
state law works for all paths; no occupation convergence is an input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory OrdinaryArms DiskThreshold GPSMarks
open scoped ENNReal NNReal Topology
variable [MetrizableSpace SepBound]
local instance sourcePackageSepMetric : MetricSpace SepBound := TopologicalSpace.metrizableSpaceMetric SepBound
variable {T:Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

theorem cofinal_spatial_of_published_plane {σ:Type*} [Nonempty σ] {lam:ℝ}
    (P:σ→NearCriticalSpatialPath lam) (chart:GPSArc.InteriorArcCharts PhysicalPlane)
    {D:ℝ→Set Site} {C₄ d c η ε q g γ C β:ℝ} {free:Bool}
    (circles:∀ᶠ R:ℝ in atTop,Clock.BoundaryCircle (D R) R C₄) (dp:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d)
    (mixed:FixedCircleFourUpper D C₄) (nolin4:PrintedNolinFour ε)
    (path:PublishedBoundaryPath separatedToRaw literalSource (fun n=>Clock.weight (Clock.diskExit n)) T)
    (cp:0<c)(ηp:0<η)(disk:KiwiLean.R398.Arm.DiskPrefactor c η)
    (strips:PublishedStrips ε q g γ) (words:PublishedSixWordsAtOrigin ε free)
    (C0:0≤C)(bp:0<β)
    (unit:∀a:ℝ,0<a→a<1→∀ᶠ R:ℝ in atTop,
     (siteLaw KiwiLean.R398.Arm.critical).real (mixedRound R (scaledEquilateral R 0) a 1) ≤ C*a^(2+β))
    (L:ℝ) : ∃ K≥L, ∀(m:ℕ),0<m→∀y:Fin m→ℝ×ℝ,
      spatialInterior K y→SpatialEq6Inputs P K y := by
  obtain ⟨_,ordinary⟩:=PublishedNolin.of_origin_words strips words
  exact cofinal_spatial_eq6_one_circle P chart circles dp sharp mixed nolin4 path
    cp ηp disk ordinary C0 bp (six_at_unit_disk unit) L

#print axioms cofinal_spatial_of_published_plane
end KiwiLean.R404.Triangular.GPSPlane
end
