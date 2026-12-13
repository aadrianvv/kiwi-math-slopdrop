import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The exact clipped-reward amplification used in the planar lower
bound, after the independent bonus-event estimate. -/
namespace KiwiLean.P5e.Bonus
open Real

theorem one_step {p q δ D : ℝ} (_hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hD : 0 < D)
    (hD' : D ≤ 3*(1+δ)) (hp : 1/4 ≤ p)
    (h : (3*p + δ*(1-p))/D ≤ q) : 1/4 ≤ q := by
  apply le_trans _ h
  apply (le_div_iff₀ hD).mpr
  have hh := mul_nonneg (show 0 ≤ 3-δ by linarith) (show 0 ≤ p-1/4 by linarith)
  linarith

theorem clips_on_powers (p : ℕ → ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hε : (3:ℝ)^ε ≤ 1+δ) (h₁ : 1/4 ≤ p 1)
    (hstep : ∀ k : ℕ, 1/4 ≤ p k → (3*p k + δ*(1-p k))/(3:ℝ)^(1+ε) ≤ p (3*k)) :
    ∀ j : ℕ, 1/4 ≤ p (3^j) := by
  intro j
  induction j with
  | zero => simpa using h₁
  | succ j ih =>
    rw [pow_succ']
    apply one_step hδ hδ' (rpow_pos_of_pos (by norm_num) _) _ ih (hstep _ ih)
    rw [rpow_add (by norm_num : (0:ℝ)<3),rpow_one]
    exact mul_le_mul_of_nonneg_left hε (by norm_num)

/-- A positive exponent gain can be chosen uniformly once the bonus
probability is positive. -/
theorem exists_gain {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/10 ∧ (3:ℝ)^ε ≤ 1+δ := by
  let ε := min (1/10:ℝ) (log (1+δ)/log 3)
  have hl : 0 < log 3 := log_pos (by norm_num)
  have hu : 0 < log (1+δ) := log_pos (by linarith)
  refine ⟨ε,lt_min (by norm_num) (div_pos hu hl),min_le_left _ _,?_⟩
  refine (rpow_le_rpow_of_exponent_le (by norm_num) (min_le_right _ _)).trans_eq ?_
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<3),mul_comm (log 3),div_mul_cancel₀ _ hl.ne',exp_log (by linarith)]

#print axioms clips_on_powers
#print axioms exists_gain
end KiwiLean.P5e.Bonus
