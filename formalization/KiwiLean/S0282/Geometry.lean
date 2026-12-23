module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace KiwiLean.S0282

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem constant_of_sphere_threeAP {R : ℝ} {x u z : E}
    (hx : ‖x‖ ^ 2 = R) (hu : ‖u‖ ^ 2 = R) (hz : ‖z‖ ^ 2 = R)
    (h : x + z = (2 : ℝ) • u) : x = u ∧ u = z := by
  have hpar := parallelogram_law_with_norm ℝ x z
  have h2norm : ‖(2 : ℝ) • u‖ ^ 2 = 4 * R := by
    rw [norm_smul, mul_pow, hu]
    norm_num
  rw [h, h2norm, hx, hz] at hpar
  have hsub : ‖x - z‖ ^ 2 = 0 := by nlinarith
  have hnorm : ‖x - z‖ = 0 := by
    nlinarith [norm_nonneg (x - z)]
  have hxz : x = z := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have h2 : (2 : ℝ) • x = (2 : ℝ) • u := by
    calc
      (2 : ℝ) • x = x + x := two_smul ℝ x
      _ = x + z := by rw [hxz]
      _ = (2 : ℝ) • u := h
  have hxu : x = u := (smul_right_injective E (show (2 : ℝ) ≠ 0 by norm_num)) h2
  exact ⟨hxu, hxu.symm.trans hxz⟩

theorem two_norm_step_sq_le_four_width {C w : ℝ} {u h : E}
    (hm : |‖u - h‖ ^ 2 - C| ≤ w) (h0 : |‖u‖ ^ 2 - C| ≤ w)
    (hp : |‖u + h‖ ^ 2 - C| ≤ w) :
    2 * ‖h‖ ^ 2 ≤ 4 * w := by
  have hpar := parallelogram_law_with_norm ℝ u h
  have hm' := abs_le.mp hm
  have h0' := abs_le.mp h0
  have hp' := abs_le.mp hp
  nlinarith

end KiwiLean.S0282
