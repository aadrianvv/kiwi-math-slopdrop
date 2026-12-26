import KiwiLean.S0003.RelativeCost

/-! The relative survival budget decreases with the observation time
and increases with the error allowed in the exponent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Rayleigh
open Real

variable {V g C x t p δ s ε : ℝ}

lemma budget_nn (cn : 0 ≤ C) (xn : 0 ≤ x) (pn : 0 ≤ p) :
    0 ≤ budget V g C x t p := by
  have B : 0 ≤ exp x - 1 := sub_nonneg.mpr (one_le_exp xn)
  unfold budget
  positivity

lemma relative_budget_mono (cn : 0 ≤ C) (xn : 0 ≤ x) (pn : 0 ≤ p)
    (gp : 0 < g) (ht : s ≤ t) (hδ : δ ≤ ε) :
    relativeBudget V g C x t p δ ≤ relativeBudget V g C x s p ε := by
  have H : budget V g C x t p ≤ budget V g C x s p := by
    unfold budget
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left ht (by positivity)) _
  have E := exp_le_exp.mpr hδ
  exact add_le_add (mul_le_mul H E (exp_pos _).le (budget_nn cn xn pn)) (sub_le_sub E le_rfl)

end KiwiLean.S0003.Rayleigh
