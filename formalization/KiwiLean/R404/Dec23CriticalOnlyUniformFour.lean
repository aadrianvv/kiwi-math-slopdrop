import KiwiLean.R404.Dec23CriticalOnlyFourWindow
import KiwiLean.R404.Dec23CoarseOneArmEnvelope
import KiwiLean.R404.Dec23FourBoxWindowExtension
/-! Uniform true four-arm aperture at every nonzero scaled bias budget. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Filter Pivotal PhysicalArm KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem every_physical_four_window_from_critical_orders {D:ℝ→Set Site}{err a A:ℝ}(disks:DiskMasks D err)
    (orders:CriticalDiskOrders D) (ap:0<a)
    (one:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤A):
    ∀Λ:ℝ,0≤Λ→∃K≥1,UniformFourBoxWindow Λ K:=by
  obtain ⟨M,H,env⟩:=critical_envelope_from_two_sided_order ap one
  obtain ⟨b,K,bp,K1,window⟩:=four_window_from_critical_orders disks orders env
  exact fun Λ Λ0=>window.uniform bp K1 Λ Λ0

#print axioms every_physical_four_window_from_critical_orders
end KiwiLean.R404.Triangular.ArmMenger