import KiwiLean.R404.Dec23SignedNaturalTents
import KiwiLean.R404.Dec23ReferenceFromOrdinaryGPS
import KiwiLean.R404.Dec23FullRankedFromTents
import KiwiLean.R404.Dec23LeadingFromPhysicalFourWindow
/-! Exact full Stauffer leading-scope consequence from literal ordinary
GPS state convergence plus calibrated critical arm input and a finite-size
minority crossing criterion. No conditional/moving multipoint, band,
area, smoothness or nearcritical multi-arm estimates are assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory Function ArmMenger PhysicalArm Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem leading_profile_from_ordinary_gps {State:Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D:ShortcutQuadTopology State}(E:ShortcutCompactQuadStateEncoding D)(law:ℝ→ProbabilityMeasure State)
    (clock:ℝ→ℝ)(gps:GPSWeakStateLimitInput E law clock){c₄ c:ℝ}
    (cal:Tendsto (fun r:ℝ=>clock r*r^(5/4:ℝ)) atTop (𝓝 c₄))(arc:ShortcutArcStraightening PhysicalPlane)
    (paper:CriticalPaperLimits centerDisk)(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (outside:OffCriticalCrossingDecay):FullLeadingRankedConclusion:=by
  have band:∀ᶠ r:ℝ in atTop,c/2≤r^armExponent*diskProb r ∧ r^armExponent*diskProb r≤c+1:=by
    exact (disk.eventually (Ioo_mem_nhds (half_lt_self hc) (by linarith:c<c+1))).mono fun _ h=>⟨h.1.le,h.2.le⟩
  have env:=critical_envelope_from_two_sided_order (half_pos hc) band
  have four:=(physical_four_six_together paper (half_pos hc) band).1
  have geom (L:ℝ)(L0:0≤L):∃a q k V:ℝ,JointFisherGeometry L 1 a q k V:=by
    obtain ⟨K,K1,W⟩:=four L L0
    exact joint_geometry_from_disk_limit_and_four hc disk env L0 K1 zero_lt_one W
  have allU (L:ℝ)(L0:0≤L)(j:ℕ)(v:ℝ)(vp:0<v):UniformLocalUpper L j v:=by
    obtain ⟨a,q,k,V,G⟩:=geom L L0
    exact uniform_local_upper_of_actual_geometry L0 G j vp
  obtain ⟨K,K1,W⟩:=four 1 zero_le_one
  have rect:=reference_rectangles_from_limit_and_crossings hc disk env K1 W outside
  apply full_ranked_from_continuous_tents (fun L L0=>allU L L0 1 1 zero_lt_one)
    (allU 1 zero_le_one) _ (positive_records_from_limit_and_four hc disk env K1 W)
    (leading_exterior_of_rectangle_and_first rect (allU 1 zero_le_one 1 1 zero_lt_one))
  intro lam
  exact signed_natural_tent_means hc disk paper (reference_correlations_from_ordinary_gps E law clock gps cal arc paper hc disk lam)

#print axioms leading_profile_from_ordinary_gps
end KiwiLean.R404.Triangular.RecordCross
