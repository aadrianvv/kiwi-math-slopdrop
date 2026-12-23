import KiwiLean.R404.Dec23CriticalOnlyFourWindow
import KiwiLean.R404.Dec23CoarseOneArmEnvelope
import KiwiLean.R404.Dec23LeadingFromPhysicalFourWindow
import KiwiLean.R404.Dec23NolinOneScalePhysical
/-! Full leading ranked conclusion from critical arm input plus explicit
continuum-ensemble and exterior data. Not an unconditional badge: the two
last inputs below are genuine, separately identified physical limits/scales. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem leading_ranked_of_critical_arm_orders {D:ℝ→Set Site}{B:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (orders:ArmMenger.CriticalDiskOrders D)
    {c:ℝ}(hc:0<c) (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (seed:Nolin.NearEasySeed) (ordinary:∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryApertureBand x h)):
    LeadingRankedConclusion:=by
  have one:∀ᶠ u:ℝ in atTop,c/2≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤c+1:=
    ((disk.eventually (eventually_gt_nhds (half_lt_self hc))).and (disk.eventually (eventually_lt_nhds (lt_add_one c)))).mono
      (fun _ z=>⟨z.1.le,z.2.le⟩)
  obtain ⟨M,H,env⟩:=Pivotal.critical_envelope_from_two_sided_order (half_pos hc) one
  obtain ⟨b,K,bp,K1,win⟩:=ArmMenger.four_window_from_critical_orders disks orders env
  exact leading_ranked_of_physical_four_window bp K1 win hc disk (Nolin.outside_decay_from_one_measured_scale seed) ordinary

#print axioms leading_ranked_of_critical_arm_orders
end KiwiLean.R404.Triangular.RecordCross