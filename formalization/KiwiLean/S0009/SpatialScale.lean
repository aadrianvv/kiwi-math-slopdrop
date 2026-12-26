import Mathlib.Analysis.SpecialFunctions.Exp

/-! Numerical parameters for the spatial subdivision. At depth j,
cut each integer block into sixteen shorter intervals. Use a deficit
transform of size 12·4^j for a threshold increment of size d/2^(j+1). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real
open scoped Topology

def threshold (x d : ℝ) (j : ℕ) := x-d/2^j
def dual (j : ℕ) : ℝ := 12*4^j

lemma dual_pos (j : ℕ) : 0 < dual j := by unfold dual;positivity

lemma thresholds {x d : ℝ} (p : 0 ≤ d) (j : ℕ) :
    x-d ≤ threshold x d j ∧ threshold x d j ≤ x := by
  unfold threshold
  exact ⟨sub_le_sub_left (div_le_self p (one_le_pow₀ (by norm_num))) _,
    sub_le_self _ (by positivity)⟩

lemma threshold_diff (x d : ℝ) (j : ℕ) :
    dual j*(threshold x d (j+1)-threshold x d j) = 6*d*2^j := by
  unfold dual threshold
  rw [pow_succ,show (4:ℝ) = 2^2 by norm_num,←pow_mul,mul_comm (2:ℕ),pow_mul]
  field_simp
  ring

lemma threshold_gain {d : ℝ} (p : 1 ≤ d) (x : ℝ) (j : ℕ) :
    6*d+6*j ≤ dual j*(threshold x d (j+1)-threshold x d j) := by
  rw [threshold_diff]
  have H := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) j
  norm_num at H
  nlinarith [mul_nonneg (sub_nonneg.mpr p) (Nat.cast_nonneg (α := ℝ) j)]

lemma dual_quad (j : ℕ) : 3*dual j*(1+dual j) ≤ 512*16^j := by
  have E := one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 4)
  unfold dual
  rw [show (16:ℝ) = 4^2 by norm_num,←pow_mul,mul_comm (2:ℕ),pow_mul]
  nlinarith

lemma threshold_cost {δ x d : ℝ} (j : ℕ) (u : 1 ≤ x-d) (p : 1 ≤ d) (q : 0 ≤ δ)
    (b : 512*16^j*δ*x ≤ 1) :
    1-threshold x d (j+1)-dual j*(threshold x d (j+1)-threshold x d j) +
      3*δ*dual j*(1+dual j)*threshold x d (j+1) ≤ 2-x-5*d-6*j := by
  obtain ⟨a,c⟩ := thresholds (zero_le_one.trans p) (x := x) (j+1)
  have xp : 0 ≤ x := by linarith
  have H := dual_pos j
  have T : 3*δ*dual j*(1+dual j)*threshold x d (j+1) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left c (by positivity)).trans
    apply le_trans _ b
    linarith [mul_le_mul_of_nonneg_right (dual_quad j) (show 0 ≤ δ*x by positivity)]
  linarith [threshold_gain p x j]

lemma exp_six : 32*exp (-6) ≤ 1 := by
  rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
  have H : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) H 6
  rw [←Real.exp_nat_mul] at this
  norm_num at this
  linarith

end KiwiLean.S0009
