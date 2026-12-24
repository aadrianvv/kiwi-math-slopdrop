import KiwiLean.R404.Dec24GPSCofinalSpatialEq6
import KiwiLean.R404.Dec24GPSOnePhysicalCircle
import KiwiLean.R404.Dec24MovingPublishedState
/-! Unmarked published sources for the one cofinal family of Euclidean
Eq. (6) cutoffs. The same signed law works for every moving bias of
limiting tilt λ; it is not prescribed separately on different paths. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory OrdinaryArms DiskThreshold GPSMarks
open scoped ENNReal NNReal Topology
variable [MetrizableSpace SepBound]
local instance oneCircleCofinalSepMetric : MetricSpace SepBound := TopologicalSpace.metrizableSpaceMetric SepBound
variable {T:Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem cofinal_spatial_eq6_one_circle {σ:Type*} [Nonempty σ] {lam:ℝ}
    (P:σ→NearCriticalSpatialPath lam) (chart:GPSArc.InteriorArcCharts PhysicalPlane)
    {D:ℝ→Set Site} {C₄ d c η ε q g γ A C β:ℝ}
    (circles:∀ᶠ R:ℝ in atTop,Clock.BoundaryCircle (D R) R C₄)(dp:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d)
    (mixed:FixedCircleFourUpper D C₄)(nolin4:PrintedNolinFour ε)
    (path:PublishedBoundaryPath separatedToRaw literalSource (fun n=>Clock.weight (Clock.diskExit n)) T)
    (cp:0<c)(ηp:0<η)(disk:KiwiLean.R398.Arm.DiskPrefactor c η)
    (ordinary:PublishedNolin ε A q g γ) (C0:0≤C)(bp:0<β)(six:CriticalSix C β)(L:ℝ):
    ∃K≥L, ∀(m:ℕ),0<m→∀y:Fin m→ℝ×ℝ,spatialInterior K y→SpatialEq6Inputs P K y := by
  obtain ⟨ν,all⟩:=moving_state_from_published_circle_boundary circles dp sharp path lam
  have sharp4:=Clock.center_from_physical_annuli (Clock.disk_domains_of_boundary_circles circles) dp sharp
  obtain ⟨E,ep,H,H1,window⟩:=window_from_one_inner circles mixed ordinary.toPublishedStrips nolin4 sharp4
  exact cofinal_spatial_eq6 P ν (fun j=>all (P j)) chart cp ηp ep H1 disk window ordinary C0 bp six sharp4 L
#print axioms cofinal_spatial_eq6_one_circle
end KiwiLean.R404.Triangular.GPSPlane
end
