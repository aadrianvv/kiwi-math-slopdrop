import KiwiLean.S0009.Ballot
import KiwiLean.S0009.Bias

/-! A Gaussian endpoint price times an atom of a second biased
coin, and concentration in an interval about the mean. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology
open scoped ENNReal

lemma tip_bounds (w : Word) : -(w.length:ℤ) ≤ tip w ∧ tip w ≤ w.length := by
  induction w with
  | nil => simp
  | cons b w h =>
    have H : step b = 1 ∨ step b = -1 := by cases b <;> simp [step]
    simp only [tip_cons,List.length_cons]
    omega

namespace Tilt
variable (V : Tilt)

lemma change_atom {n : ℕ} (p : 0 < n) {z : ℤ} {δ : ℝ} (q : |δ| < 1)
    (e : 2*δ = V.speed+(z:ℝ)/n) :
    V.drift.endpoint n z ≤ exp (-(((z:ℝ)-n*V.speed)^2/(4*n)))*(bias δ q).endpoint n z := by
  have P : 0 < (n:ℝ) := by exact_mod_cast p
  have Q : 0 < 1-δ^2 := by nlinarith [(abs_lt.mp q).1,(abs_lt.mp q).2]
  have F : (V.speed-δ)*((z:ℝ)-n*δ)/(1-δ^2) ≤ -(((z:ℝ)-n*V.speed)^2/(4*n)) := by
    have H : δ = (V.speed+(z:ℝ)/n)/2 := by linarith
    have K : (V.speed-δ)*((z:ℝ)-n*δ) = -(((z:ℝ)-n*V.speed)^2/(4*n)) := by
      rw [H]; field_simp;ring
    rw [K,div_le_iff₀ Q]
    nlinarith [mul_nonneg (sq_nonneg δ)
      (show 0 ≤ ((z:ℝ)-n*V.speed)^2/(4*n) by positivity)]
  let A := duration n ∩ {w | tip w = z}
  let t := -(((z:ℝ)-n*V.speed)^2/(4*n))
  have B : V.drift.law A ≤ ENNReal.ofReal (exp t) * (bias δ q).law A := by
    rw [Coin.full,Coin.full,←ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [←ENNReal.ofReal_mul (exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    apply (V.bias_ticket δ q w).trans
    rw [show w.val.length = n from w.property.1,show tip w.val = z from w.property.2]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr F) ((bias δ q).ticket_nn _)
  have D := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((bias δ q).finite ((duration_stop _).subset inter_subset_left))) B
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at D
  exact D

lemma bulk_tail {n : ℕ} (p : 128 ≤ √n) (q : V.speed ≤ 1/2) (t : ℝ) (s : t^2 = 1) :
    V.drift.law.real (duration n ∩ {w | 8*√n ≤ t*(tip w-n*V.speed)}) ≤ exp (-16) := by
  have S := sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have N : 0 < √n := by linarith
  let δ := V.speed+4*t/√n
  have E : δ*√n = V.speed*√n+4*t := by unfold δ;field_simp
  have H : |δ| < 1 := by
    have P := V.speed_pos
    rw [abs_lt]
    constructor
    · apply lt_of_mul_lt_mul_right _ N.le
      nlinarith [show -1 ≤ t by nlinarith]
    apply lt_of_mul_lt_mul_right _ N.le
    nlinarith [show t ≤ 1 by nlinarith]
  apply V.bias_bound inter_subset_left δ H
  rintro w ⟨_,hw⟩
  have D : 8*√n ≤ t*(tip w-n*V.speed) := hw
  have L : (V.speed-δ)*(tip w-n*δ) ≤ -16 := by
    have C : (V.speed-δ)*(tip w-n*δ)*√n =
        -4*t*(tip w-n*V.speed)+16*√n := by
      have R : (n:ℝ) = (√n)^2 := S.symm
      rw [show (n:ℝ)*δ = √n*(V.speed*√n+4*t) by rw [←E];nlinarith [congrArg (fun x => δ*x) S]]
      rw [show (n:ℝ)*V.speed = √n*(V.speed*√n) by nlinarith [congrArg (fun x => V.speed*x) S]]
      rw [mul_right_comm (V.speed-δ),sub_mul,E]
      linarith [congrArg (fun x => x*√n) s]
    exact le_of_mul_le_mul_right (by linarith : (V.speed-δ)*(tip w-n*δ)*√n ≤ -16*√n) N
  rw [div_le_iff₀ (by nlinarith [(abs_lt.mp H).1,(abs_lt.mp H).2])]
  nlinarith

end Tilt
end KiwiLean.S0009
