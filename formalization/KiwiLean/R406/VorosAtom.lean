import KiwiLean.R406.VorosTotal
import KiwiLean.R406.DiskChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Logarithmic factors of the two rotated canonical products in strip coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


def atom (β r : ℝ) (z : ℂ) : ℂ := 1 - rot β * Complex.exp z / (r:ℂ)
def branch (β : ℝ) (E : ℕ → ℝ) (z : ℂ) : ℂ := ∑' i, Complex.log (atom β (E i) z)

theorem atom_diff (β r : ℝ) : Differentiable ℂ (atom β r) := by
  unfold atom
  fun_prop

theorem atom_form (β r : ℝ) (z : ℂ) : atom β r z =
    1 - rot (β+z.im)*↑(exp z.re / r) := by
  have B : Complex.exp z = rot z.im * ↑(exp z.re) := by
    rw [rot,Complex.ofReal_exp,←Complex.exp_add,add_comm,Complex.re_add_im]
  rw [atom,B,rot_add,Complex.ofReal_div]
  ring

theorem atom_im (β r : ℝ) (z : ℂ) :
    (atom β r z).im = -(sin (β+z.im) * (exp z.re/r)) := by
  rw [atom_form]
  simp [rot,Complex.exp_im,Complex.exp_re]

theorem atom_top {r : ℝ} (rp : 0 < r) {z : ℂ} (h : z ∈ Scaling.strip α) :
    (atom α r z).im < 0 := by
  have B := abs_lt.mp (show |z.im| < α from h)
  rw [atom_im]
  exact neg_neg_of_pos (mul_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [α_lt]))
    (by positivity))

theorem atom_bottom {r : ℝ} (rp : 0 < r) {z : ℂ} (h : z ∈ Scaling.strip α) :
    0 < (atom (-α) r z).im := by
  have B := abs_lt.mp (show |z.im| < α from h)
  rw [atom_im,show -α+z.im = -(α-z.im) by ring,sin_neg,neg_mul,neg_neg]
  exact mul_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [α_lt])) (by positivity)

theorem atom_norm (β : ℝ) {r : ℝ} (rp : 0 < r) (z : ℂ) :
    ‖-(rot β * Complex.exp z / (r:ℂ))‖ = exp z.re * r⁻¹ := by
  rw [norm_neg,norm_div,norm_mul,norm_rot,one_mul,Complex.norm_exp,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos rp,div_eq_mul_inv]

theorem atom_log (β : ℝ) {r : ℝ} (rp : 0 < r) (z : ℂ) (l : exp z.re * r⁻¹ ≤ 1/2) :
    ‖Complex.log (atom β r z)‖ ≤ 3/2 * (exp z.re * r⁻¹) := by
  rw [atom,sub_eq_add_neg,←atom_norm β rp]
  apply Complex.norm_log_one_add_half_le_self
  rwa [atom_norm β rp]

theorem atom_arg (β : ℝ) {r : ℝ} (rp : 0 < r) (z : ℂ) :
    |(Complex.log (atom β r z)).im| ≤ (2*π+2) * (exp z.re * r⁻¹) := by
  rcases le_total (exp z.re * r⁻¹) (1/2) with l|l
  · exact (Complex.abs_im_le_norm _).trans ((atom_log β rp z l).trans
      (mul_le_mul_of_nonneg_right (by linarith [pi_pos]) (by positivity)))
  rw [Complex.log_im]
  exact (abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩).trans
    (by nlinarith [pi_pos])

end Voros
end KiwiLean.R406
