import KiwiLean.S0012.BranchingPair
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Testing the actual product law by any nonnegative measurable function. -/
namespace KiwiLean.S0012
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

theorem offspring_and_forest (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (F : ℕ → (ℕ → Tree) → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    ∫⁻ T, F (T []) (forest [] T) ∂gw ν =
      ∑' k : ℕ, ν {k} * ∫⁻ X, F k X ∂Measure.infinitePi (fun _ : ℕ => gw ν) := by
  let G (p : ℕ × (ℕ → Tree)) := F p.1 p.2
  have hG : Measurable G := measurable_from_prod_countable_right hF
  calc
    _ = ∫⁻ p, G p ∂ν.prod (Measure.infinitePi (fun _ : ℕ => gw ν)) := (root_forest_preserving ν).lintegral_comp hG
    _ = _ := by rw [lintegral_prod G hG.aemeasurable,lintegral_countable']; exact tsum_congr fun k => mul_comm _ _

#print axioms offspring_and_forest
end
end KiwiLean.S0012
