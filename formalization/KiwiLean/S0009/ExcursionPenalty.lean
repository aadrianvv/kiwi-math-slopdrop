import KiwiLean.S0009.MarkedReturn
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Quadratic bound on the local-time deficit of a return excursion.
No loss depending on the lattice spacing is incurred in the exponent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

lemma excursion_penalty {E C h : ℝ} (p : 0 < E) (cn : 0 ≤ C) (cu : C ≤ 1) (hn : 0 ≤ h) :
    h - h*(1-C) - h^2/E ≤ E*C*(1-exp (-h))/(1-(1-E)*exp (-h)) := by
  have H := exp_pos h
  have K : h ≤ exp h-1 := by linarith [add_one_le_exp h]
  have D : 0 < E+(exp h-1) := by linarith
  calc
    _ ≤ E*C*h/(E+h) := by
      rw [le_div_iff₀ (by positivity)]
      field_simp
      linarith [mul_nonneg (sq_nonneg h) (show 0 ≤ h+E-E*C by nlinarith)]
    _ ≤ E*C*(exp h-1)/(E+(exp h-1)) := by
      rw [div_le_div_iff₀ (by positivity) D]
      linarith [mul_nonneg (sub_nonneg.mpr K) (by positivity : 0 ≤ E*E*C)]
    _ = _ := by
      rw [exp_neg]
      have T : 0 < 1-(1-E)*(exp h)⁻¹ := by
        rw [←div_eq_mul_inv,sub_pos,div_lt_one H]
        linarith
      rw [div_eq_div_iff D.ne' T.ne']
      field_simp
      ring

namespace Tilt
variable (V : Tilt)
lemma speed_covers : 1-V.r^2 ≤ 2*V.speed := by
  have E := V.speed_pos
  have P := V.rp
  have R := V.ru
  have H : V.speed * (1+V.r^2) = 1-V.r^2 := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (show 1+V.r^2 ≤ 2 by nlinarith) E.le]

lemma corr_covers (z : ℤ) :
    1-(V.corr z)^2 ≤ 2*z.natAbs*V.speed := by
  have E := one_add_mul_le_pow (show -2 ≤ V.r^2 - 1 by nlinarith) z.natAbs
  rw [add_sub_cancel,←pow_mul,mul_comm (2:ℕ),pow_mul] at E
  unfold corr
  linarith [mul_le_mul_of_nonneg_left V.speed_covers (Nat.cast_nonneg (α := ℝ) z.natAbs)]

lemma marked_bound {z : ℤ} (e : z ≠ 0) {h : ℝ} (hn : 0 ≤ h) :
    (V.killed.mark z (exp (-h))).real (Tick {0} 1) ≤
      exp (-V.speed-h+2*z.natAbs*h*(V.speed+h)) := by
  have A := V.escape_pos e
  have B : h^2/V.escape z ≤ 2*z.natAbs*h^2 := by
    have H := V.corr_covers z
    rw [escape,div_div_eq_mul_div,div_le_iff₀ V.speed_pos]
    linarith [mul_le_mul_of_nonneg_left H (sq_nonneg h)]
  rw [V.marked_return e (exp_pos _).le (exp_le_one_iff.mpr (by linarith))]
  apply le_trans _ (add_one_le_exp _)
  linarith [excursion_penalty A (sq_nonneg (V.corr z)) (V.corr_sq_lt e).le hn,
    mul_le_mul_of_nonneg_left (V.corr_covers z) hn]

end Tilt
end KiwiLean.S0009
