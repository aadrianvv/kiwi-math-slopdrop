import KiwiLean.R404.Dec23ReferenceSamples
import KiwiLean.R404.Dec23LiteralSignedSamples
import KiwiLean.R404.Dec23PlaneSignedFromGPS
/-! Unrestricted ordinary microscopic many-site correlations of the two
signs from ordinary macroscopic GPS state data. The normalization is
the actual cell moment convention, and no joint tagged law is an input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Function PlaneFusion ArmMenger PhysicalArm Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem reference_correlations_from_ordinary_gps {State:Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D:ShortcutQuadTopology State}(E:ShortcutCompactQuadStateEncoding D)(law:ℝ→ProbabilityMeasure State)
    (clock:ℝ→ℝ)(gps:GPSWeakStateLimitInput E law clock){c₄ c:ℝ}
    (cal:Tendsto (fun r:ℝ=>clock r*r^(5/4:ℝ)) atTop (𝓝 c₄))(arc:ShortcutArcStraightening PhysicalPlane)
    (paper:CriticalPaperLimits centerDisk)(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(lam:ℝ):
    SignedReferenceCorrelations lam:=by
  intro m mp y inj
  let : Nontrivial (Fin (m+1)):=Fin.nontrivial_iff_two_le.mpr (by omega)
  apply physical_samples_of_ordinary_paths y inj lam
  intro r rp sep
  obtain ⟨A,H⟩:=unrestricted_signed_point_law E law clock gps cal arc paper hc disk
    (fun _:Unit=>physicalSamplePath y lam) rp sep
  exact ⟨A,H ()⟩

#print axioms reference_correlations_from_ordinary_gps
end KiwiLean.R404.Triangular.RecordCross
