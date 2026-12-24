import KiwiLean.R404.NolinLengthFromArms
import KiwiLean.R404.Dec23CriticalOnlyFourWindow
import KiwiLean.R404.Dec23CriticalPaperLimits

/-! A second route to the strip family using only critical arm estimates.
Here the physical four-arm window comes from the annular pivotal
induction, with no comparison hypothesis at off-critical biases. -/

noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set Filter KiwiLean.R398.Arm

theorem lower_length_product_from_critical_orders {D : ℝ → Set Site} {B a U d : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (orders : ArmMenger.CriticalDiskOrders D)
    (ap : 0 < a)
    (one : ∀ᶠ u : ℝ in atTop, a ≤ u^armExponent * diskProb u ∧ u^armExponent * diskProb u ≤ U)
    (dp : 0 < d) (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∀ e : ℝ, 0 < e → e < 1/2 → ∃ g η : ℝ, 0 < g ∧ 0 < η ∧ LowerLengthProduct e g η := by
  obtain ⟨_,_,env⟩ := Pivotal.critical_envelope_from_two_sided_order ap one
  obtain ⟨E,K,Ep,K1,win⟩ := ArmMenger.four_window_from_critical_orders disks orders env
  exact fun _ ep eh => lower_length_product_of_window ep eh ap one dp sharp Ep K1 win

theorem published_strips_from_prices {a U d : ℝ}
    (prices : ArmMenger.CriticalPrices)
    (ap : 0 < a)
    (one : ∀ᶠ u : ℝ in atTop, a ≤ u^armExponent * diskProb u ∧ u^armExponent * diskProb u ≤ U)
    (dp : 0 < d) (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∀ e : ℝ, 0 < e → e < 1/2 → ∃ q g η : ℝ, PublishedStrips e q g η := by
  obtain ⟨_,_,env⟩ := Pivotal.critical_envelope_from_two_sided_order ap one
  obtain ⟨E,K,Ep,K1,win⟩ := ArmMenger.four_window_from_prices prices env
  exact (finite_rsw_supplies_both finite_bernoulli_rsw
    (fun _ ep eh => lower_length_product_of_window ep eh ap one dp sharp Ep K1 win)).1

theorem published_strips_from_critical_limits {D : ℝ → Set Site} {B a U d : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (paper : ArmMenger.CriticalPaperLimits D)
    (ap : 0 < a)
    (one : ∀ᶠ u : ℝ in atTop, a ≤ u^armExponent * diskProb u ∧ u^armExponent * diskProb u ≤ U)
    (dp : 0 < d) (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∀ e : ℝ, 0 < e → e < 1/2 → ∃ q g η : ℝ, PublishedStrips e q g η :=
  (finite_rsw_supplies_both finite_bernoulli_rsw
    (lower_length_product_from_critical_orders disks
      (ArmMenger.critical_orders_from_literature paper) ap one dp sharp)).1

#print axioms lower_length_product_from_critical_orders
#print axioms published_strips_from_critical_limits
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
