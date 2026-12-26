import KiwiLean.S0009.FairLaw
import KiwiLean.S0009.KilledLength
import KiwiLean.S0009.Correlation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Logarithmic bounds for the exact change-of-drift price.
The time survival mass is comparable to the square of the speed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

lemma second_order_log {t : ℝ} (u : t ≤ 1/2) :
    -t-2*t^2 ≤ log (1-t) ∧ log (1-t) ≤ -t := by
  have E : 0 < 1-t := by linarith
  have H := log_le_sub_one_of_pos (inv_pos.mpr E)
  rw [log_inv] at H
  have K : (1-t)⁻¹ ≤ 1+t+2*t^2 := by
    rw [←one_div,div_le_iff₀ E]
    linarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
  constructor <;> linarith [log_le_sub_one_of_pos E]

namespace Tilt
variable (V : Tilt)

lemma speed_log (q : V.speed ≤ 1/2) :
    -V.speed-2*V.speed^2 ≤ log V.r ∧ log V.r ≤ -V.speed+V.speed^2 := by
  have E := V.speed_pos
  have H : V.r*(1+V.speed) = V.survival := by
    rw [speed,survival]
    field_simp
    ring
  have K : V.r ≤ 1-V.speed+V.speed^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+V.speed by positivity)
    linarith [V.survival_lt,pow_pos E 3]
  exact ⟨(second_order_log q).1.trans (log_le_log (by linarith)
    (by linarith [V.r_speed])),(log_le_sub_one_of_pos V.rp).trans (by linarith)⟩

lemma survival_log (q : V.speed ≤ 1/2) :
    -V.speed^2/2-V.speed^4 ≤ log V.survival ∧ log V.survival ≤ -V.speed^2/2 := by
  have E := V.speed_pos
  have B := second_order_log (by nlinarith : V.speed^2 ≤ 1/2)
  rw [show 1-V.speed^2 = V.survival^2 by linarith [V.survival_speed],
    Real.log_pow,Nat.cast_ofNat] at B
  constructor <;> linarith

lemma survival_gap :
    V.speed^2/2 ≤ 1-V.survival ∧ 1-V.survival ≤ V.speed^2 := by
  have E := V.survival_pos
  have H := V.survival_lt
  constructor <;> nlinarith [V.survival_speed]

lemma log_price {n h : ℕ} {y : ℝ} (q : V.speed ≤ 1/2) (small : V.speed*y^2 ≤ 1)
    (heat : V.speed*√n = y) (l : y^2 ≤ h*V.speed) (u : h*V.speed ≤ y^2+4) :
    -(y^2)/2-10 ≤ log (V.r^h/V.survival^n) ∧
      log (V.r^h/V.survival^n) ≤ -(y^2)/2+4 := by
  have R := V.rp
  have S := V.survival_pos
  have P := V.speed_pos
  have A : h*V.speed^2 ≤ 3 := by
    linarith [mul_le_mul_of_nonneg_right u P.le]
  have B : n*V.speed^2 = y^2 := by rw [←heat,mul_pow,sq_sqrt (by positivity),mul_comm]
  have D : n*V.speed^4 ≤ 1 := by
    linarith [congrArg (fun x => x*V.speed^2) B,mul_le_mul_of_nonneg_right small P.le]
  rw [log_div (by positivity) (by positivity),log_pow,log_pow]
  obtain ⟨r,t⟩ := V.speed_log q
  obtain ⟨s,v⟩ := V.survival_log q
  have H := Nat.cast_nonneg (α := ℝ) h
  have N := Nat.cast_nonneg (α := ℝ) n
  constructor
  · linarith [mul_le_mul_of_nonneg_left r H,mul_le_mul_of_nonneg_left v N]
  linarith [mul_le_mul_of_nonneg_left t H,mul_le_mul_of_nonneg_left s N]

theorem fee_bounds {n h : ℕ} {y : ℝ} (q : V.speed ≤ 1/2) (small : V.speed*y^2 ≤ 1)
    (heat : V.speed*√n = y) (l : y^2 ≤ h*V.speed) (u : h*V.speed ≤ y^2+4) :
    exp (-10)*exp (-(y^2)/2) ≤ V.fee h n*V.speed^2 ∧
      V.fee h n*V.speed^2 ≤ (2*exp 4)*exp (-(y^2)/2) := by
  have R := V.rp
  have S := V.survival_pos
  have H := V.survival_lt
  obtain ⟨a,b⟩ := V.log_price q small heat l u
  have A := exp_le_exp.mpr a
  have B := exp_le_exp.mpr b
  rw [exp_log (by positivity),sub_eq_add_neg,exp_add] at A
  rw [exp_log (by positivity),exp_add] at B
  rw [fee,←div_div,div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ (sub_pos.mpr H)]
    exact mul_le_mul (by rwa [mul_comm]) V.survival_gap.2 (by linarith) (by positivity)
  rw [div_le_iff₀ (sub_pos.mpr H)]
  linarith [mul_le_mul_of_nonneg_right B (sq_nonneg V.speed),
    mul_le_mul_of_nonneg_left V.survival_gap.1
      (show 0 ≤ exp (-(y^2)/2)*exp 4 by positivity)]

end Tilt
end KiwiLean.S0009
