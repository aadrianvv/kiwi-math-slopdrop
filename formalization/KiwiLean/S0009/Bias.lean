import KiwiLean.S0009.PassPrice
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A finite-word Chernoff inequality by comparison to a second
coin. Only the difference of the mean increments is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology
open scoped ENNReal

def bias (δ : ℝ) (p : |δ| < 1) : Coin where
  up := (1+δ)/2
  down := (1-δ)/2
  un := by linarith [(abs_lt.mp p).1]
  dn := by linarith [(abs_lt.mp p).2]
  total := by linarith

lemma bias_total (δ : ℝ) (p : |δ| < 1) : (bias δ p).up+(bias δ p).down = 1 := by
  simp only [bias];ring

namespace Tilt
variable (V : Tilt)

lemma drift_up : V.drift.up = (1+V.speed)/2 := by linarith [V.drift_eq,V.drift_diff]
lemma drift_down : V.drift.down = (1-V.speed)/2 := by linarith [V.drift_eq,V.drift_diff]

lemma bias_letter (δ : ℝ) (p : |δ| < 1) (b : Bool) :
    (if b then V.drift.up else V.drift.down) ≤
      exp ((V.speed-δ)*((step b:ℝ)-δ)/(1-δ^2))*
        (if b then (bias δ p).up else (bias δ p).down) := by
  have P : 0 < 1+δ := by linarith [(abs_lt.mp p).1]
  have Q : 0 < 1-δ := by linarith [(abs_lt.mp p).2]
  have R : 0 < 1-δ^2 := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
    (show 0 ≤ (if b then (bias δ p).up else (bias δ p).down) by
      split;exact (bias δ p).un;exact (bias δ p).dn))
  cases b <;> simp [drift_up,drift_down,bias,step] <;> field_simp <;> linarith

lemma bias_ticket (δ : ℝ) (p : |δ| < 1) (w : Word) :
    V.drift.ticket w ≤ exp ((V.speed-δ)*(tip w-w.length*δ)/(1-δ^2))*(bias δ p).ticket w := by
  induction w with
  | nil => simp
  | cons b w h =>
    rw [Coin.ticket_cons,Coin.ticket_cons]
    apply (mul_le_mul (V.bias_letter δ p b) h (V.drift.ticket_nn _)
      (mul_nonneg (exp_pos _).le (by split;exact (bias δ p).un;exact (bias δ p).dn))).trans
    rw [mul_mul_mul_comm,←exp_add,List.length_cons,tip_cons,Int.cast_add,Nat.cast_succ]
    exact le_of_eq (by congr 2;ring)

lemma bias_bound {A : Set Word} {k : ℕ} (a : A ⊆ duration k)
    (δ : ℝ) (p : |δ| < 1) (t : ℝ)
    (h : ∀ w ∈ A, (V.speed-δ)*(tip w-k*δ)/(1-δ^2) ≤ t) :
    V.drift.law.real A ≤ exp t := by
  have B : V.drift.law A ≤ ENNReal.ofReal (exp t) * (bias δ p).law A := by
    rw [Coin.full,Coin.full,←ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [←ENNReal.ofReal_mul (exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    apply (V.bias_ticket δ p w).trans
    rw [show w.val.length = k from a w.property]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (h _ w.property)) ((bias δ p).ticket_nn _)
  have D := B.trans (mul_le_of_le_one_right bot_le
    ((bias δ p).stop ((duration_stop k).subset a)))
  simpa only [measureReal_def,ENNReal.toReal_ofReal (exp_pos _).le]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top D

end Tilt
end KiwiLean.S0009
