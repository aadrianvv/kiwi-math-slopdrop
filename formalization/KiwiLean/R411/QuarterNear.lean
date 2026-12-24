import KiwiLean.R411.CentralParameters
import KiwiLean.R411.NearMiddle

/-! # Near-region decay for 31 ≤ k ≤ n/4 -/
namespace KiwiLean.R411.Quarter
open NearMiddle NearLarge Real

variable {n k : ℕ} {t : ℝ}

theorem near_rate (hk : 31 ≤ k) (hu : 4*k ≤ n) : 0.09*k ≤ β n k * t₀ n k := by
  have hn : 0 < n := by omega
  have hk' : 31 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu' : 4*(k:ℝ) ≤ n := by exact_mod_cast hu
  have hm : 0.9*(n:ℝ)^2 ≤ (n:ℝ)^2-((k:ℝ)+1)^2 := by
    nlinarith [show (k:ℝ)+1 ≤ 0.3*n by linarith]
  have hb := Central.scale_pos (show k < n by omega)
  rw [β,t₀,←mul_assoc,div_mul_cancel₀ _ hb.ne',scale,d,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hk' (sq_nonneg (n:ℝ))]

theorem near_cost (hk : 31 ≤ k) (hu : 4*k ≤ n) (ht : t₀ n k < t) :
    near n k t ≤ 0.2 * Real.exp (-0.09*k) := by
  have hn : 0 < n := by omega
  have hk' : 31 ≤ (k:ℝ) := by exact_mod_cast hk
  have hb := Central.scale_pos (show k < n by omega)
  have ht0 : 0 < t₀ n k := by unfold t₀ d; have : 0 < k := (by omega); positivity
  have htp := ht0.trans ht
  have he := (div_lt_one htp).mpr ht
  rw [div_eq_mul_inv] at he
  have h₁ : exp (-(β n k - 1/t)*t₀ n k) ≤ 3 * exp (-0.09*k) := by
    refine le_trans (Real.exp_le_exp.mpr (show _ ≤ (1:ℝ)+ -0.09*k by
      rw [one_div]; linarith [near_rate hk hu])) ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
  have h₂ : (1+d n k) / (1-d n k) / (((n-k:ℕ):ℝ)*β n k) ≤ 0.04 := by
    have hd : d n k ≤ 0.25 := by
      have rat : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr
        (by exact_mod_cast (show k ≤ n by omega))
      unfold d
      nlinarith [show 0 ≤ (k:ℝ)/n by positivity]
    have hl : 0.72 ≤ β n k := Central.beta_min (n := n) (k := k) (by omega) (by omega)
    have hr : 93 ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast (show 93 ≤ n-k by omega)
    have rat : (1+d n k)/(1-d n k) ≤ 1.8 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hp : (0:ℝ) < ((n-k:ℕ):ℝ)*β n k := by nlinarith
    rw [div_le_iff₀ hp]
    nlinarith
  have h₃ : 2 / (2*(k:ℝ)+1) ≤ 0.04 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h₄ : -(β n k)*t₀ n k ≤ -0.09*k := by linarith [near_rate hk hu]
  unfold near
  rw [mul_div_right_comm ((1+d n k)/(1-d n k))]
  refine (add_le_add (mul_le_mul h₃ h₁ (by positivity) (by norm_num))
    (mul_le_mul h₂ (exp_le_exp.mpr h₄) (by positivity) (by norm_num))).trans ?_
  linarith [Real.exp_pos (-0.09*k)]

#print axioms near_cost
end KiwiLean.R411.Quarter
