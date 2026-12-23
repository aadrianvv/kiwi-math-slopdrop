import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! S0006: deterministic good-sample estimates for both two and three directions.
The normalized transverse coefficients incorporate their latitude radii. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace

lemma dot_two_bound (a b k l : ℝ) (hk : k^2 ≤ 4/5) (hl : l^2 ≤ 4/5) :
    (a*k+b*l)^2 ≤ (8/5:ℝ)*(a^2+b^2) := by
  have hC : (a*k+b*l)^2 ≤ (a^2+b^2)*(k^2+l^2) := by nlinarith [sq_nonneg (a*l-b*k)]
  have hP := mul_le_mul_of_nonneg_left (show k^2+l^2 ≤ (8/5:ℝ) by linarith) (show 0 ≤ a^2+b^2 by positivity)
  linarith

lemma dot_three_bound (a b c k l m : ℝ) (hk : k^2 ≤ 4/5) (hl : l^2 ≤ 4/5) (hm : m^2 ≤ 4/5) :
    (a*k+b*l+c*m)^2 ≤ (12/5:ℝ)*(a^2+b^2+c^2) := by
  have hC : (a*k+b*l+c*m)^2 ≤ (a^2+b^2+c^2)*(k^2+l^2+m^2) := by
    nlinarith [sq_nonneg (a*l-b*k), sq_nonneg (a*m-c*k), sq_nonneg (b*m-c*l)]
  have hP := mul_le_mul_of_nonneg_left (show k^2+l^2+m^2 ≤ (12/5:ℝ) by linarith) (show 0 ≤ a^2+b^2+c^2 by positivity)
  linarith

lemma offdiag (a b d : ℝ) (hd₁ : -(1/10:ℝ) ≤ d) (hd₂ : d ≤ 1/10) :
    -(1/10:ℝ)*(a^2+b^2) ≤ 2*a*b*d := by
  by_cases hab : 0 ≤ a*b
  · have h₁ := mul_le_mul_of_nonneg_left hd₁ (show 0 ≤ 2*a*b by linarith)
    nlinarith [sq_nonneg (a-b)]
  · have hab' : 2*a*b ≤ 0 := by linarith
    have h₁ := mul_le_mul_of_nonpos_left hd₂ hab'
    nlinarith [sq_nonneg (a+b)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem transverse_two (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : |⟪u,v⟫_ℝ| ≤ 1/10) (a b : ℝ) :
    (9/10:ℝ)*(a^2+b^2) ≤ ‖a • u + b • v‖^2 := by
  rw [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, hu, hv, mul_one, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  obtain ⟨hl,hh⟩ := abs_le.mp hc
  nlinarith [offdiag a b (⟪u,v⟫_ℝ) hl hh]

theorem transverse_three (u v w : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hc₁ : |⟪u,v⟫_ℝ| ≤ 1/10) (hc₂ : |⟪u,w⟫_ℝ| ≤ 1/10) (hc₃ : |⟪v,w⟫_ℝ| ≤ 1/10)
    (a b c : ℝ) : (4/5:ℝ)*(a^2+b^2+c^2) ≤ ‖a • u + b • v + c • w‖^2 := by
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, hu, hv, hw, mul_one, sq_abs, inner_add_left,
    real_inner_smul_left, real_inner_smul_right]
  obtain ⟨hl₁,hh₁⟩ := abs_le.mp hc₁
  obtain ⟨hl₂,hh₂⟩ := abs_le.mp hc₂
  obtain ⟨hl₃,hh₃⟩ := abs_le.mp hc₃
  nlinarith [offdiag a b (⟪u,v⟫_ℝ) hl₁ hh₁, offdiag a c (⟪u,w⟫_ℝ) hl₂ hh₂,
    offdiag b c (⟪v,w⟫_ℝ) hl₃ hh₃]

/-- The good two-sample Gram bound implies squared axial projection at most 16/25. -/
theorem good_two_projection (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : |⟪u,v⟫_ℝ| ≤ 1/10) (a b k l : ℝ) (hk : k^2 ≤ 4/5) (hl : l^2 ≤ 4/5) :
    (a*k+b*l)^2 ≤ (16/25:ℝ) * ((a*k+b*l)^2+‖a • u + b • v‖^2) := by
  linarith [dot_two_bound a b k l hk hl, transverse_two u v hu hv hc a b]

/-- The good three-sample Gram bound implies squared axial projection at most 3/4. -/
theorem good_three_projection (u v w : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hc₁ : |⟪u,v⟫_ℝ| ≤ 1/10) (hc₂ : |⟪u,w⟫_ℝ| ≤ 1/10) (hc₃ : |⟪v,w⟫_ℝ| ≤ 1/10)
    (a b c k l m : ℝ) (hk : k^2 ≤ 4/5) (hl : l^2 ≤ 4/5) (hm : m^2 ≤ 4/5) :
    (a*k+b*l+c*m)^2 ≤ (3/4:ℝ) * ((a*k+b*l+c*m)^2+‖a • u + b • v + c • w‖^2) := by
  linarith [dot_three_bound a b c k l m hk hl hm, transverse_three u v w hu hv hw hc₁ hc₂ hc₃ a b c]

end KiwiLean.S0006
