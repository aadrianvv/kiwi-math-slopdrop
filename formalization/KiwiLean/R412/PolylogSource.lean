import KiwiLean.R412.PolylogRouting
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# R412: the logarithm is taken at the *original* source size

The clock used the augmented source with its auxiliary vertices. A
uniform bound on their count changes only the constant, even at n=2.
This step also changes integer ceiling levels to the natural logarithm.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing
open Perturbation
namespace Polylog

lemma levels_augment {n m h : ℕ} (hn : 2 ≤ n) (hm : m ≤ n + h) :
    levels m ≤ (h+1) * levels n := by
  have he : n + h ≤ n * (h+1) := by
    rw [Nat.mul_add,Nat.mul_one,add_comm]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left h (by omega)) _
  have hx : 2*m ≤ 2^(levels n + h) := by
    rw [pow_add]
    refine (Nat.mul_le_mul_left 2 (hm.trans he)).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) Nat.lt_two_pow_self
  exact (Nat.clog_le_of_le_pow hx).trans (by
    linarith only [Nat.le_mul_of_pos_right h (level_one hn)])

lemma levels_log {n : ℕ} (hn : 2 ≤ n) :
    (levels n:ℝ) ≤ (2 / Real.log 2) * Real.log (2*(n:ℝ)) := by
  have ha := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (x := 2*n) (by omega)
  have he : (2:ℝ)^(levels n - 1) ≤ 2*n := by exact_mod_cast ha.le
  have hx := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Nat.cast_sub (level_one hn),Nat.cast_one] at hx
  have hc : Real.log 2 ≤ Real.log (2*(n:ℝ)) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ 2*n by omega))
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith

def factor (h p : ℕ) : ℝ :=
  max 1 (route h) * (((h:ℝ)+1) * (2/Real.log 2))^(p+28)

lemma factor_pos (h p : ℕ) : 0 < factor h p :=
  mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (pow_pos (mul_pos (by positivity) (div_pos (by norm_num) (Real.log_pos (by norm_num)))) _)

end Polylog

namespace Scheme
open Polylog

variable {X J I E : Type*} {B Z : Type} [Fintype X] [Fintype E] [Fintype B]
  (R : Scheme X J I B Z E) {h p a n : ℕ}

theorem routeBudget_source (hn : 2 ≤ n) (hs : n ≤ Fintype.card X)
    (hu : Fintype.card X ≤ n + h) (hb : R.b ≤ h)
    (hΔ : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p)
    (ha : a ≤ Fintype.card B * Fintype.card E * (Fintype.card E+1)^2 *
      (levels (Fintype.card X)+1)) :
    R.routeBudget a ≤ factor h p * R.D * Real.log (2*(n:ℝ))^(p+28) := by
  have hh : (levels (Fintype.card X):ℝ) ≤ ((h:ℝ)+1)*levels n := by
    exact_mod_cast levels_augment hn hu
  have hl := hh.trans (mul_le_mul_of_nonneg_left (levels_log hn) (by positivity))
  rw [← mul_assoc] at hl
  refine (R.routeBudget_polylog (hn.trans hs) hb hΔ he ht hx hW ha).trans ?_
  have hp : 0 ≤ max 1 (route h) * R.D :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have hw := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (route h))
    (Nat.cast_nonneg R.D)) (pow_le_pow_left₀ (by positivity) hl (p+28)) (by positivity) hp
  exact hw.trans_eq (by unfold factor; rw [mul_pow]; ring)

#print axioms routeBudget_source
end Scheme
end KiwiLean.R412.Routing
