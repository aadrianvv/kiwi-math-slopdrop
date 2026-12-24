import KiwiLean.S0005.CutTests

/-! # The single-scale cut-point property used for the passage to all scales -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Set
set_option autoImplicit false

def LocalCut {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (W : ℝ → Ω → ℂ) : Prop :=
  ∃ a : ℝ, 1 ≤ a ∧ ∃ A : Set Curve, MeasurableSet A ∧ 0 < mass μ W A ∧
    ∀ p ∈ A, Continuous p → p 0 = 0 →
      ∃ t ∈ Ioo (0:ℝ) 1, (∀ u ∈ Icc 0 t, ‖p u‖ ≤ a) ∧
        (2*a ≤ ‖p 1‖ ∧ ‖p 1‖ ≤ 4*a) ∧
        ∀ u ∈ Icc 0 t, ∀ v ∈ Icc t 1, p u = p v → u = t ∧ v = t

end KiwiLean.S0005.Cut
