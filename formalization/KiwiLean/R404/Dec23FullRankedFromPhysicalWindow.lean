import KiwiLean.R404.Dec23FullLeadingScope
import KiwiLean.R404.Dec23LeadingFromPhysicalFourWindow
/-! Full leading rank (including C-infinity away from zero) from the
same genuine small physical P4 window and ordinary truncated area tests.
The extra regularity costs no new stochastic hypothesis whatsoever. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Topology
theorem full_ranked_of_physical_four_window
    {b U:ℝ} (bp:0<b) (U1:1≤U) (win:Clock.Window b U)
    {c:ℝ} (hc:0<c) (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (crossing:OffCriticalCrossingDecay) (ordinary:∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryApertureBand x h)):
    FullLeadingRankedConclusion:=by
  apply full_leading_of_two_ray_bounds (leading_ranked_of_physical_four_window bp U1 win hc disk crossing ordinary)
  have env:∃M D:ℝ,CriticalEnvelope M D:=critical_envelope_from_two_sided_order (a₀:=c/2) (B:=c+1) (half_pos hc)
    ((disk.eventually (eventually_gt_nhds (half_lt_self hc))).and (disk.eventually (eventually_lt_nhds (lt_add_one c)))|>.mono
       fun _ h=>⟨h.1.le,h.2.le⟩)
  obtain ⟨K,K1,W⟩:=win.uniform bp U1 1 zero_le_one
  obtain ⟨a,q,k,V,G⟩:=joint_geometry_from_disk_limit_and_four hc disk env zero_le_one K1 zero_lt_one W
  exact fun j u up=>uniform_local_upper_of_actual_geometry zero_le_one G j up

#print axioms full_ranked_of_physical_four_window
end KiwiLean.R404.Triangular.RecordCross
end
