import KiwiLean.R404.Dec23SignedNaturalTents
import KiwiLean.R404.Dec23TwoSignedReferenceSamples
import KiwiLean.R404.Dec23OrdinarySignedSnapshot
import KiwiLean.R404.Dec23FullRankedFromTents
import KiwiLean.R404.Dec23LeadingFromPhysicalFourWindow
/-! Full Stauffer leading profile reduced to two ordinary one-time quad
snapshots with normalized physical probabilities p=(1/2)±R^{-3/4}. No
external process with a calibrated square/disk clock, nearcritical arm,
microscopic normalization, area or finite-volume limit is an assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory Function ArmMenger PhysicalArm Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem full_stauffer_of_two_static_quads {State:Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D:ShortcutQuadTopology State}(E:ShortcutCompactQuadStateEncoding D)
    (unit:∀ε:ℝ,ε=1 ∨ ε= -1→OrdinarySignedQuadSnapshot E ε)(arc:ShortcutArcStraightening PhysicalPlane)
    {c:ℝ}(paper:CriticalPaperLimits centerDisk)(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (camia:CamiaPlaneConnectionLaw)(outside:OffCriticalCrossingDecay):FullLeadingRankedConclusion:=by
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
  apply signed_natural_tent_means hc disk paper
  by_cases zero:lam=0
  · rw [zero];exact reference_at_zero hc disk camia
  apply reference_nonzero_from_two_signed_reads zero
  intro ε sign
  exact ordinary_snapshot_yields_samples E (unit ε sign) arc paper hc disk

#print axioms full_stauffer_of_two_static_quads
end KiwiLean.R404.Triangular.RecordCross
