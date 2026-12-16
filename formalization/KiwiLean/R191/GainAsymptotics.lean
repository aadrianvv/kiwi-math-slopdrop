module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R191: scalar bounds for wet and deep expected volume gains

The positive constants, and hence the large-sample cutoffs, use only
the parameters of the local geometric estimates. The deep bound uses
a natural quotient, so that no fractional block is required.
-/

@[expose] public section

set_option autoImplicit false
open Filter

namespace KiwiLean.R191

private theorem avoid_uniform {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 2*C ≤ n) (k : ℕ) :
    Real.exp (-(2*C)) ≤ (1-C/n)^(n-k) := by
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hx : 0 ≤ C/n := by positivity
  have hx' : C/n ≤ 1/2 := by rw [div_le_div_iff₀ hn₀ (by norm_num)]; linarith
  have h : Real.exp (-(2*(C/n))) ≤ 1-C/n := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
    nlinarith
  calc
    _ = Real.exp (-(2*(C/n)))^n := by
      rw [← Real.exp_nat_mul,show (n:ℝ)*(-(2*(C/n))) = -(2*C) by field_simp]
    _ ≤ (1-C/n)^n := pow_le_pow_left₀ (Real.exp_pos _).le h _
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le n k)

/-- Uniform positive probability of occupying the k designated slots and
avoiding the exterior. No limits in the body parameter are involved. -/
theorem wet_asymptotic (k : ℕ) {β γ C : ℝ} (hb : 0 < β) (hg : 0 < γ) (hC : 0 < C) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      a ≤ β * (n.choose k : ℝ) * (γ/n)^k * (1-C/n)^(n-k) := by
  have hk : 0 < (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  refine ⟨β * (γ/2)^k / k.factorial * Real.exp (-(2*C)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*k),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*C))] with n hn hC'
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hc : ((n:ℝ)/2)^k / k.factorial ≤ (n.choose k : ℝ) := by
    refine le_trans ?_ (Nat.pow_le_choose k n)
    have h : (n:ℝ)/2 ≤ ((n+1-k:ℕ):ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      exact_mod_cast (show n ≤ (n+1-k)*2 by omega)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) hk.le
  refine mul_le_mul ?_ (avoid_uniform hC hC' k) (Real.exp_pos _).le (by positivity)
  calc
    _ = β * (((n:ℝ)/2)^k / k.factorial) * (γ/n)^k := by
      rw [mul_assoc,div_mul_eq_mul_div,← mul_pow,show ((n:ℝ)/2)*(γ/n) = γ/2 by field_simp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb.le) (by positivity)

/-- A positive chance on each independent complete block gives o(1/n). -/
theorem deep_asymptotic {k : ℕ} (hk : 0 < k) {δ a : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (1-δ)^(n/k) ≤ (a/2)/n := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hq : 0 ≤ 1-δ := by linarith
  have ht := tendsto_self_mul_const_pow_of_lt_one hq (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < (a/2)/(2*k) by positivity)))
  filter_upwards [eventually_ge_atTop ((N+1)*k)] with n hn
  have hm : N+1 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) hn)
  have he : n < (n/k+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have hle : (n:ℝ) ≤ (2*k)*((n/k:ℕ):ℝ) := by
    exact_mod_cast he.le.trans (show (n/k+1)*k ≤ (2*k)*(n/k) by
      rw [mul_comm (2*k),← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega))
  have hl := (lt_div_iff₀ (by positivity : 0 < 2*(k:ℝ))).mp (hN (n/k) (by omega))
  apply (le_div_iff₀ hn₀).mpr
  exact (mul_le_mul_of_nonneg_left hle (pow_nonneg hq _)).trans
    ((le_of_eq (by ring)).trans hl.le)

end KiwiLean.R191
