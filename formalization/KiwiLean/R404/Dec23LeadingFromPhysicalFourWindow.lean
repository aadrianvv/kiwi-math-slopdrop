import KiwiLean.R404.Dec23OrdinaryNearCriticalBands
import KiwiLean.R404.Dec23LeadingRankedReduction
import KiwiLean.R404.Dec23LeadingExterior
import KiwiLean.R404.Dec23CoarseOneArmEnvelope
import KiwiLean.R404.Dec23RectFromUniformFour
import KiwiLean.R404.Dec23FullApertureFourier

/-! Once a small physical four-arm window is supplied, all remaining
lattice estimates in the leading-only aperture reduction (including the
actual disjoint positive feeder) need no six-arm input. The paper inputs
which supply the four-arm window can be stated independently. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Topology

theorem leading_ranked_of_physical_four_window
    {b U:ℝ} (bp:0<b) (U1:1≤U) (win:Clock.Window b U)
    {c:ℝ} (hc:0<c) (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (crossing:OffCriticalCrossingDecay) (ordinary:∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryApertureBand x h)):
    LeadingRankedConclusion:=by
  have env:∃M D:ℝ,CriticalEnvelope M D:=critical_envelope_from_two_sided_order (a₀:=c/2) (B:=c+1) (half_pos hc)
    ((disk.eventually (eventually_gt_nhds (half_lt_self hc))).and (disk.eventually (eventually_lt_nhds (lt_add_one c)))|>.mono
       fun _ h=>⟨h.1.le,h.2.le⟩)
  have geom (Λ:ℝ) (Λ0:0≤Λ):∃a q k V:ℝ,JointFisherGeometry Λ 1 a q k V:=by
    obtain ⟨K,K1,W⟩:=win.uniform bp U1 Λ Λ0
    exact joint_geometry_from_disk_limit_and_four hc disk env Λ0 K1 zero_lt_one W
  have upper (Λ:ℝ) (Λ0:0≤Λ):UniformLocalUpper Λ 1 1:=by
    obtain ⟨a,q,k,V,G⟩:=geom Λ Λ0
    exact uniform_local_upper_of_actual_geometry Λ0 G 1 zero_lt_one
  obtain ⟨K,K1,W⟩:=win.uniform bp U1 1 zero_le_one
  have rect:=reference_rectangles_from_limit_and_crossings hc disk env K1 W crossing
  have escape:=finite_escape_of_reference_rectangles hc disk rect
  apply leading_ranked_of_physical_bands upper _ (positive_records_from_limit_and_four hc disk env K1 W)
    (leading_exterior_of_rectangle_and_first rect (upper _ zero_le_one))
  intro x h hp
  obtain ⟨a,q,k,V,G⟩:=geom (|x|+1) (by positivity)
  exact mesoscopic_intensity_from_ordinary_area (ordinary x h hp).some (compact_arm_of_joint G) escape

#print axioms leading_ranked_of_physical_four_window
end KiwiLean.R404.Triangular.RecordCross
end
