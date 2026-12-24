import KiwiLean.P5e.ConeRoot
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Two polynomial barriers in the complex wedge coordinate. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory
noncomputable section

def U (z : ℂ) := 2 * root z - (root z)^2
def u (z : ℂ) := (U z).re

theorem u_eq (z : ℂ) : u z = 2 * v z * (1 - v z) + ‖root z‖^2 := by
  unfold u U v
  simp only [pow_two,Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat]
  linarith only [Complex.sq_norm_sub_sq_re (root z)]

theorem U_norm {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖U z‖ ≤ 3 := by
  have he : ‖root z‖ ≤ 1 := by rw [root_norm]; exact Real.rpow_le_one (norm_nonneg _) hz p_pos.le
  unfold U
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_ofNat]
  linarith only [he,pow_le_pow_left₀ (norm_nonneg _) he 2]

theorem root_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖root z‖ ≤ 1 := by
  rw [root_norm]
  exact Real.rpow_le_one (norm_nonneg _) hz p_pos.le

theorem v_le {z : ℂ} (hz : ‖z‖ ≤ 1) : v z ≤ 1 :=
  (Complex.re_le_norm _).trans (root_le hz)

theorem u_lower {z : ℂ} (hz : ‖z‖ ≤ 1) (hm : 0 < margin z) : ‖z‖^2 ≤ u z := by
  have he : ‖z‖ ≤ ‖root z‖ := by
    rw [root_norm]
    exact Real.self_le_rpow_of_le_one (norm_nonneg _) hz (by norm_num [p])
  rw [u_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (le_add_of_nonneg_left
    (mul_nonneg (mul_nonneg (by norm_num) ((v_pos z).mpr hm).le) (sub_nonneg.mpr (v_le hz))))

theorem u_start {s : ℝ} (hs : 0 ≤ s) : u s ≤ 2 * s ^ p := by
  rw [u_eq,root_norm,Complex.norm_of_nonneg hs,show v s = s^p by rfl]
  linarith only [sq_nonneg (s^p)]

theorem U_diff {z : ℂ} (hm : 0 < margin z) : DifferentiableAt ℂ U z :=
  ((differentiableAt_const _).mul (root_diff hm)).sub ((root_diff hm).pow 2)

def truncate (F : ℂ → ℂ) (z : ℂ) := if ‖z‖ ≤ 1 then F z else 0

theorem truncate_meas {F : ℂ → ℂ} (hf : Measurable F) : Measurable (truncate F) :=
  Measurable.ite (measurableSet_le measurable_id.norm measurable_const) hf measurable_const

theorem truncate_bound {F : ℂ → ℂ} {M : ℝ} (hm : 0 ≤ M) (hb : ∀ {w}, ‖w‖ ≤ 1 → ‖F w‖ ≤ M)
    (z : ℂ) : ‖truncate F z‖ ≤ M := by
  unfold truncate
  split
  · exact hb ‹_›
  · rwa [norm_zero]

theorem truncate_diff {F : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ < 1)
    (hd : DifferentiableAt ℂ F z) : DifferentiableAt ℂ (truncate F) z := by
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_id.norm.eventually_lt continuousAt_const hz] with w hw
  exact ite_eq_left (le_of_lt hw)

theorem root_meas : Measurable root := by unfold root; fun_prop
theorem U_meas : Measurable U := (measurable_const.mul root_meas).sub (root_meas.pow_const 2)

#print axioms u_lower
#print axioms u_start
end
end KiwiLean.P5e.Wedge