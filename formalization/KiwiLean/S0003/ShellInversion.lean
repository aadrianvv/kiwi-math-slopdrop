import KiwiLean.S0003.ShellDecreasing

/-! Exterior bound by inversion in the unit sphere. Regularization
scales by the same factor as squared distance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement

variable {d : ℕ} {a : ℝ} (ap : 0 < a) {x : Space d}

lemma inversion_identity (xp : 0 < ‖x‖) (θ : Direction d) (a : ℝ) :
    ‖x-θ.val‖^2 + a =
    ‖x‖^2 * (‖(‖x‖^2)⁻¹ • x - θ.val‖^2 + a/‖x‖^2) := by
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),norm_eq_of_mem_sphere]
  field_simp
  ring

include ap

lemma kernel_inversion (xp : 0 < ‖x‖) (θ : Direction d) :
    kernel a x θ.val =
      (‖x‖^2) ^ power d * kernel (a/‖x‖^2) ((‖x‖^2)⁻¹ • x) θ.val := by
  unfold kernel
  rw [inversion_identity xp θ a,mul_rpow (by positivity) (by positivity)]

lemma shell_exterior (hd : 3 ≤ d) (xp : 0 < ‖x‖) :
    shell a x ≤ (‖x‖^2) ^ power d := by
  have E : shell a x = (‖x‖^2) ^ power d * shell (a/‖x‖^2) ((‖x‖^2)⁻¹ • x) := by
    unfold shell
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (kernel_inversion ap xp))
  rw [E]
  exact mul_le_of_le_one_right (by positivity) (shell_bound (by positivity) hd _)

lemma shell_reciprocal (hd : 3 ≤ d) (u : 1 ≤ ‖x‖) :
    shell a x ≤ 1 / ‖x‖ := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  refine (shell_exterior ap hd (zero_lt_one.trans_le u)).trans ?_
  have p : power d ≤ -(1/2) := by unfold power; linarith
  refine (rpow_le_rpow_of_exponent_le (one_le_pow₀ u) p).trans (le_of_eq ?_)
  rw [rpow_neg (sq_nonneg _),← sqrt_eq_rpow,sqrt_sq (norm_nonneg _),one_div]

end Newton
end KiwiLean.S0003
