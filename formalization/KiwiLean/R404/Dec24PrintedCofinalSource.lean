import KiwiLean.R404.Dec24GPSCofinalSpatialEq6
import KiwiLean.R404.Dec24GPSOnePhysicalCircle
import KiwiLean.R404.Dec24PublishedSixOriginProvider
import KiwiLean.R404.Dec24PrintedSignedSource
/-! Cofinal cutoff for the *printed* J1 metric, with the original full
critical state retained and the signed law obtained by continuous projection.
Each Nolin word may have its own constants; the only critical six-arm input is
centered and has outer radius one. No area/stencil data are assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory OrdinaryArms DiskThreshold GPSMarks
open scoped ENNReal NNReal Topology
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem cofinal_spatial_of_printed_plane {σ:Type*} [Nonempty σ] {lam:ℝ}
    (P:σ→NearCriticalSpatialPath lam) (chart:GPSArc.InteriorArcCharts PhysicalPlane)
    {D:ℝ→Set Site} {C₄ d c η ε q g γ C β:ℝ} {free:Bool}
    (circles:∀ᶠ R:ℝ in atTop,Clock.BoundaryCircle (D R) R C₄) (dp:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d)
    (mixed:FixedCircleFourUpper D C₄) (nolin4:PrintedNolinFour ε)
    {h:Z≃ₜBound} (path:Published98 h (fun n=>Clock.weight (Clock.diskExit n)) T)
    (cp:0<c)(ηp:0<η)(disk:KiwiLean.R398.Arm.DiskPrefactor c η)
    (strips:PublishedStrips ε q g γ)(words:PublishedSixWordsAtOrigin ε free)
    (C0:0≤C)(bp:0<β)
    (unit:∀a:ℝ,0<a→a<1→∀ᶠ R:ℝ in atTop,
     (siteLaw KiwiLean.R398.Arm.critical).real (mixedRound R (scaledEquilateral R 0) a 1) ≤ C*a^(2+β))
    (L:ℝ) : ∃ K≥L, ∀(m:ℕ),0<m→∀y:Fin m→ℝ×ℝ,
      spatialInterior K y→SpatialEq6Inputs P K y := by
  obtain ⟨ν,all⟩:=path.signed_from_circle_clock circles dp sharp lam
  have sharp4:=Clock.center_from_physical_annuli (Clock.disk_domains_of_boundary_circles circles) dp sharp
  obtain ⟨E,ep,H,H1,window⟩:=window_from_one_inner circles mixed strips nolin4 sharp4
  obtain ⟨_,ordinary⟩:=PublishedNolin.of_origin_words strips words
  exact cofinal_spatial_eq6 P ν (fun j=>all (P j)) chart cp ηp ep H1 disk window ordinary C0 bp
    (six_at_unit_disk unit) sharp4 L
#print axioms cofinal_spatial_of_printed_plane
end KiwiLean.R404.Triangular.GPSPlane
