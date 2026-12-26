import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
/-! The fixed measurable set testing all signs and both endpoint boxes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory
def boxTests (a b : ℝ) : Set ((ℚ ⊕ Bool) → ℝ) :=
  {y | ∀ q : ℚ, y (.inl q) ≤ 0} ∩ {y | ∀ e : Bool, y (.inr e) ∈ Icc a b}
theorem measurable_boxTests (a b : ℝ) : MeasurableSet (boxTests a b) := by
  apply MeasurableSet.inter
  · simp only [ofPred_forall];exact MeasurableSet.iInter fun q => measurableSet_le (measurable_pi_apply _) measurable_const
  · simp only [ofPred_forall];exact MeasurableSet.iInter fun e => (measurable_pi_apply _) measurableSet_Icc

#print axioms measurable_boxTests
end KiwiLean.R007.Gaussian
