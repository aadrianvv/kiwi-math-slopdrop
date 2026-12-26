import KiwiLean.S0009.NearWitness
import KiwiLean.S0009.FarRestart

/-! Only moderate one-time prices are needed. Both input bounds will
be used in the region where the normalized level is logarithmic or
smaller in the horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

structure Costs (μ : Measure Path) (L U c : ℝ) : Prop where
  level : 10 ≤ L
  up : 0 < U
  cp : 0 < c
  upper : ∀ m n : ℕ, ∀ x : ℝ, L/2 ≤ x → x ≤ 2*log n →
    μ.real {w | shift w m ∈ MaxHit n (x*√n)} ≤ U*price x
  lower : ∀ n : ℕ, ∀ x : ℝ, L ≤ x → x ≤ log n → c*price x ≤ μ.real (Witness n x)

lemma far_log {m n : ℕ} (p : m < n) {y : ℝ} (yp : 2 ≤ y) (l : y ≤ log n)
    (h : 16*m*y^4 < (n:ℝ)) : y-1/y ≤ 2*log (↑(n-m:ℕ)) := by
  have P : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p
  have M : 0 ≤ (m:ℝ) := by positivity
  have T : 2*(m:ℝ) < n := by
    have B := one_le_pow₀ (n := 4) (by linarith : 1 ≤ y)
    nlinarith
  have H := log_le_log P (show (n:ℝ) ≤ 2*↑(n-m:ℕ) by rw [Nat.cast_sub p.le];linarith)
  rw [log_mul (by norm_num) (by rw [Nat.cast_sub p.le];linarith)] at H
  have Q : 0 < y := by linarith
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),one_div_pos.mpr Q]

namespace Costs
variable {μ : Measure Path} [IsProbabilityMeasure μ] {L U c : ℝ} (C : Costs μ L U c)
include C

lemma farmul (ind : iIndepFun coordinate μ)
    {m n : ℕ} (p : m < n) {x y : ℝ} (yp : L ≤ y) (q : x ≤ y) (l : y ≤ log n)
    (h : 16*m*y^4 < (n:ℝ)) :
    μ.real (Witness m x ∩ Witness n y) ≤
      (U*(8*exp 1)/c)*μ.real (Witness m x)*μ.real (Witness n y) := by
  have P : 2 ≤ y := by linarith [C.level]
  have K := C.upper m (n-m) (y-1/y) (by linarith [shift_half P]) (far_log p P l h)
  have L' := C.lower n y yp l
  apply (measureReal_mono (far_restart p P q h)).trans
  rw [witness_indep ind _ _ (maxHit_meas _ _),mul_comm _ (μ.real (Witness m x)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply (K.trans (mul_le_mul_of_nonneg_left (price_shift P) C.up.le)).trans
  have cp := C.cp
  have up := C.up
  rw [div_mul_eq_mul_div,le_div_iff₀ cp]
  linarith [mul_le_mul_of_nonneg_left L' (show 0 ≤ U*(8*exp 1) by positivity)]

end Costs
end KiwiLean.S0009
