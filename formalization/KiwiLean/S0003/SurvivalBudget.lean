import KiwiLean.S0003.GroundObservation

/-! Relative avoidance error after factoring out the principal
exponential. The error budget is uniform over targets with the
same eigenvalue and one-unit hitting bounds. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Rayleigh
open Real

def budget (V g C x t p : ℝ) :=
  C * √V * exp (g - (g/2)*t) + ((exp x-1)*(C * √V) + C * √(V*x/g) + p)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Q : Form F} {K : Submodule ℝ F} {h : Ground Q K} {A : Flow h}
  {P : ℝ → ℝ} {C : ℝ} (O : Observation A P C)

include O in
theorem Observation.relative_survival {t x p : ℝ} (ht : 1 ≤ t)
    (bound : bottom Q K ≤ x) (small : x ≤ Q.g/2) (hit : |P 1-1| ≤ p) :
    |P t / exp (-(bottom Q K*t)) - 1| ≤ budget Q.V Q.g C x t p := by
  have g := Q.gap
  have v := Q.vol
  have c := O.cn
  have lt : bottom Q K < Q.g := by linarith
  have H := O.survival_error lt ht
  have R : |P t / exp (-(bottom Q K*t)) - O.amp| ≤ C * √Q.V * exp (Q.g - (Q.g/2)*t) := by
    rw [div_sub' (exp_pos _).ne',abs_div,abs_of_pos (exp_pos _),
      div_le_iff₀ (exp_pos _),mul_assoc (C * √Q.V),←exp_add]
    rw [neg_mul (bottom Q K) t] at H
    refine H.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right (bound.trans small) (by linarith : 0 ≤ t)]
  refine (abs_sub_le _ O.amp _).trans (add_le_add R (O.amp_error.trans ?_))
  refine add_le_add (add_le_add ?_ ?_) hit
  · exact mul_le_mul_of_nonneg_right (sub_le_sub (exp_le_exp.mpr bound) le_rfl) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound v.le) g.le)) c

end KiwiLean.S0003.Rayleigh
