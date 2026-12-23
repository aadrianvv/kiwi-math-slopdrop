import KiwiLean.R404.Dec23CriticalOnlyFourWindow
import KiwiLean.R404.Dec23UniformWindowUpgrade
import KiwiLean.R404.Dec23SignedOccupationEnvelope
/-! Genuine L1 control of both signed fragment masses under Bernoulli coupling.
The only arm priors are the three critical orders; there is no moving-arm or
nearcritical cluster-area law in the hypotheses. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Topology

theorem signed_area_of_true_critical_orders {S:ℝ→Set Site}{err M H Λ:ℝ}
    (disks:PhysicalArm.DiskMasks S err)(orders:ArmMenger.CriticalDiskOrders S)
    (env:CriticalEnvelope M H)(Λ0:0≤Λ):SignedAreaEnvelope Λ:=by
  obtain ⟨b,K,bp,K1,win⟩:=ArmMenger.four_window_from_critical_orders disks orders env
  obtain ⟨U,U1,W⟩:=win.uniform bp K1 Λ Λ0
  exact signed_area_vanishing_envelope Λ0 U1 env W

#print axioms signed_area_of_true_critical_orders
end KiwiLean.R404.Triangular.RecordCross
end

