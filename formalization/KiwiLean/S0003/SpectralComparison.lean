import KiwiLean.S0003.RayleighForm

/-! The two-sided spectral estimate (2) follows by testing the
capacity with a normalized killed function and using Poincaré. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Rayleigh

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Q : Form F) (K : Submodule ℝ F)

lemma bottom_lower (h : admissible Q K) :
    capacity Q K / Q.V / (1 + capacity Q K / (Q.V * Q.g)) ≤ bottom Q K := by
  have C := capacity_nonneg Q K h
  have v0 := Q.vol
  have g0 := Q.gap
  obtain ⟨v,hv,mv⟩ := h
  have hn := v0.trans_le (trial_norm Q mv)
  refine le_csInf ⟨_,Q.one-v,hv,hn,rfl⟩ ?_
  rintro _ ⟨f,hf,hp,rfl⟩
  have P := mul_le_mul_of_nonneg_left (Q.poincare f) C
  have A := mul_le_mul_of_nonneg_left (capacity_test Q K hf) v0.le
  have B : capacity Q K * ‖f‖^2 ≤
      Q.V * Q.energy f + capacity Q K * (Q.energy f / Q.g) := by
    exact P.trans (by rw [mul_add,mul_left_comm]; exact add_le_add A le_rfl)
  have D : 0 < 1 + capacity Q K / (Q.V * Q.g) := by positivity
  rw [le_div_iff₀ hp,div_mul_eq_mul_div,div_le_iff₀ D,div_mul_eq_mul_div,div_le_iff₀ v0]
  exact B.trans (le_of_eq (by field_simp))

theorem spectral_comparison (h : admissible Q K) :
    capacity Q K / Q.V / (1 + capacity Q K / (Q.V * Q.g)) ≤ bottom Q K ∧
    bottom Q K ≤ capacity Q K / Q.V :=
  ⟨bottom_lower Q K h, bottom_upper Q K h⟩

#print axioms spectral_comparison
end KiwiLean.S0003.Rayleigh
