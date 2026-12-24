import KiwiLean.R404.VariableArmStability
import KiwiLean.R404.Dec23CriticalOnlyFourWindow
import KiwiLean.R404.Dec23UniformWindowUpgrade

/-! Guard stability from the ordinary critical prices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane

theorem guard_stability_of_prices {M D : ℝ} (env : Pivotal.CriticalEnvelope M D)
    (prices : ArmMenger.CriticalPrices) : GuardStability := by
  obtain ⟨_,_,ep,K1,win⟩ := ArmMenger.four_window_from_prices prices env
  obtain ⟨_,L1,uniform⟩ := win.uniform ep K1 1 zero_le_one
  exact guard_stability env L1 uniform

#print axioms guard_stability_of_prices
end KiwiLean.R404.Triangular.GPSPlane
