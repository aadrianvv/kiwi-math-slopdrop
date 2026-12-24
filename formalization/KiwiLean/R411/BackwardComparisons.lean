import KiwiLean.R411.CentralParameters
import KiwiLean.R411.NearMiddle

/-! # The interior bounds when k ≥ n/2 and n−k ≥ 26 -/
namespace KiwiLean.R411.Backward
open Real Middle NearMiddle NearLarge

variable {n k : ℕ} {t : ℝ}

theorem height (hn : 100 ≤ n) (hk : n ≤ 2*k) (hr : 26 ≤ n-k) : 26 ≤ H n k := by
  have hn0 : 0 < n := by omega
  by_cases h : 35 ≤ n-k
  · have he := H_lower hn0 (show k ≤ n by omega)
    rw [min_eq_right (by omega : n-k ≤ k)] at he
    linarith [show (35:ℝ) ≤ ((n-k:ℕ):ℝ) by exact_mod_cast h]
  have he := H_reverse hn0 (show n-k ≤ n by omega)
  rw [Nat.sub_sub_self (show k ≤ n by omega)] at he
  rw [he]
  have hx : ((n-k:ℕ):ℝ)/n ≤ 0.34 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show 100 ≤ (n:ℝ) by exact_mod_cast hn,
      show ((n-k:ℕ):ℝ) ≤ 34 by exact_mod_cast (show n-k ≤ 34 by omega)]
  refine le_trans (show (26:ℝ) ≤ ((n-k:ℕ):ℝ) by exact_mod_cast hr) ?_
  exact le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (((n-k:ℕ):ℝ)/n-0.34)])

theorem central_cost (hn : 100 ≤ n) (hk : n ≤ 2*k) (hr : 26 ≤ n-k) :
    Central.bound n k ≤ 0.34 * Real.exp (-0.11*H n k) := by
  have hh := height hn hk hr
  have he : 8 ≤ Real.exp 2.12 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hs : 7 ≤ √(k:ℝ) := Real.le_sqrt_of_sq_le (by
    linarith [show (50:ℝ) ≤ k by exact_mod_cast (show 50 ≤ k by omega)])
  have ht := he.trans (Real.exp_le_exp.mpr (show
    2.12 ≤ -0.11*H n k-(1-0.23*H n k) by linarith))
  rw [Real.exp_sub,le_div_iff₀ (by positivity)] at ht
  refine (Central.bound_from26 (by omega) hr (by linarith)).trans ?_
  have h1 : 17/√(k:ℝ) ≤ 2.72 := by rw [div_le_iff₀ (by linarith)]; linarith
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (by linarith)

theorem near_cost (hn : 100 ≤ n) (hk : n ≤ 2*k) (hr : 26 ≤ n-k) (ht : t₀ n k < t) :
    near n k t ≤ 0.34 * Real.exp (-0.11*H n k) := by
  have hn0 : 0 < n := by omega
  have hk' : 50 ≤ (k:ℝ) := by exact_mod_cast (show 50 ≤ k by omega)
  have hb := Central.scale_pos (show k < n by omega)
  have ht0 : 0 < t₀ n k := by unfold t₀ d; have : 0 < k := (by omega); positivity
  have htp := ht0.trans ht
  have he := (div_lt_one htp).mpr ht
  rw [div_eq_mul_inv] at he
  have hl : 0.92 ≤ β n k := (Central.beta_bounds (by omega) hr).1
  have hH := height hn hk hr
  have rate : 0.11*H n k ≤ β n k*t₀ n k := by
    have hh : t₀ n k = (0.25*(k:ℝ)/(2*(k:ℝ)+1)) * H n k := by
      unfold t₀ scale d H
      field_simp
    rw [hh,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith
  have h₁ : exp (-(β n k - 1/t)*t₀ n k) ≤ 3 * exp (-0.11*H n k) := by
    refine le_trans (Real.exp_le_exp.mpr (show _ ≤ 1+-0.11*H n k by rw [one_div]; linarith)) ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
  have h₂ : (1+d n k) / (1-d n k) / (((n-k:ℕ):ℝ)*β n k) ≤ 0.08 := by
    have hd : d n k ≤ 0.25 := by
      have rat : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr
        (by exact_mod_cast (show k ≤ n by omega))
      unfold d
      nlinarith [show 0 ≤ (k:ℝ)/n by positivity]
    have hr' : 26 ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast hr
    have rat : (1+d n k)/(1-d n k) ≤ 1.8 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hp : (0:ℝ) < ((n-k:ℕ):ℝ)*β n k := by nlinarith
    rw [div_le_iff₀ hp]
    nlinarith
  have h₃ : 2 / (2*(k:ℝ)+1) ≤ 0.02 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h₄ : -(β n k)*t₀ n k ≤ -0.11*H n k := by linarith
  unfold near
  rw [mul_div_right_comm ((1+d n k)/(1-d n k))]
  refine (add_le_add (mul_le_mul h₃ h₁ (by positivity) (by norm_num))
    (mul_le_mul h₂ (exp_le_exp.mpr h₄) (by positivity) (by norm_num))).trans ?_
  linarith [Real.exp_pos (-0.11*H n k)]

#print axioms near_cost
#print axioms central_cost
end KiwiLean.R411.Backward
