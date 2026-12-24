import KiwiLean.R411.CentralParameters
import KiwiLean.R411.NearMiddle

/-! # Near-region decay for 26 ≤ k ≤ n/2 -/
namespace KiwiLean.R411.Half
open Middle NearMiddle NearLarge Real

variable {n k : ℕ} {t : ℝ}

theorem near_rate (hn0 : 100 ≤ n) (hk : 26 ≤ k) (hu : 2*k ≤ n) : 0.083*k ≤ β n k * t₀ n k := by
  have hn : 0 < n := by omega
  have hk' : 26 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu' : 2*(k:ℝ) ≤ n := by exact_mod_cast hu
  have hm : 0.73*(n:ℝ)^2 ≤ (n:ℝ)^2-((k:ℝ)+1)^2 := by
    nlinarith [show (k:ℝ)+1 ≤ 0.51*n by linarith [show (100:ℝ) ≤ n by exact_mod_cast hn0]]
  have hb := Central.scale_pos (show k < n by omega)
  rw [β,t₀,←mul_assoc,div_mul_cancel₀ _ hb.ne',scale,d,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hk' (sq_nonneg (n:ℝ))]

theorem near_cost (hn0 : 100 ≤ n) (hk : 26 ≤ k) (hu : 2*k ≤ n) (ht : t₀ n k < t) :
    near n k t ≤ 0.2 * Real.exp (-0.083*k) := by
  have hn : 0 < n := by omega
  have hk' : 26 ≤ (k:ℝ) := by exact_mod_cast hk
  have hb := Central.scale_pos (show k < n by omega)
  have ht0 : 0 < t₀ n k := by unfold t₀ d; have : 0 < k := (by omega); positivity
  have htp := ht0.trans ht
  have he := (div_lt_one htp).mpr ht
  rw [div_eq_mul_inv] at he
  have h₁ : exp (-(β n k - 1/t)*t₀ n k) ≤ 3 * exp (-0.083*k) := by
    refine le_trans (Real.exp_le_exp.mpr (show _ ≤ (1:ℝ)+ -0.083*k by
      rw [one_div]; linarith [near_rate hn0 hk hu])) ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
  have h₂ : (1+d n k) / (1-d n k) / (((n-k:ℕ):ℝ)*β n k) ≤ 0.05 := by
    have hd : d n k ≤ 0.25 := by
      have rat : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr
        (by exact_mod_cast (show k ≤ n by omega))
      unfold d
      nlinarith [show 0 ≤ (k:ℝ)/n by positivity]
    have hl : 0.72 ≤ β n k := Central.beta_min (n := n) (k := k) (by omega) (by omega)
    have hr : 50 ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast (show 50 ≤ n-k by omega)
    have rat : (1+d n k)/(1-d n k) ≤ 1.8 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hp : (0:ℝ) < ((n-k:ℕ):ℝ)*β n k := by nlinarith
    rw [div_le_iff₀ hp]
    nlinarith
  have h₃ : 2 / (2*(k:ℝ)+1) ≤ 0.05 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h₄ : -(β n k)*t₀ n k ≤ -0.083*k := by linarith [near_rate hn0 hk hu]
  unfold near
  rw [mul_div_right_comm ((1+d n k)/(1-d n k))]
  refine (add_le_add (mul_le_mul h₃ h₁ (by positivity) (by norm_num))
    (mul_le_mul h₂ (exp_le_exp.mpr h₄) (by positivity) (by norm_num))).trans ?_
  linarith [Real.exp_pos (-0.083*k)]

theorem height (hn : 100 ≤ n) (hk : 26 ≤ k) (hu : 2*k ≤ n) :
    23 ≤ H n k ∧ 3.32+0.083*k ≤ 0.23 * H n k := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < n := by omega
  have hk' : 26 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu' : 2*(k:ℝ) ≤ n := by exact_mod_cast hu
  have hh (a : ℝ) (ha : (k:ℝ) ≤ a*n) : (1-a^2)*(k:ℝ) ≤ H n k := by
    have hr := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr ha
    rw [H,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ (k:ℝ)/n by positivity]) (by positivity)
  by_cases hs : (k:ℝ) ≤ 28
  · constructor <;> linarith [hh 0.28 (by linarith)]
  by_cases h : (k:ℝ) ≤ 35
  · constructor <;> linarith [hh 0.35 (by linarith)]
  by_cases h' : (k:ℝ) ≤ 40
  · constructor <;> linarith [hh 0.4 (by linarith)]
  constructor <;> linarith [hh 0.5 (by linarith)]

theorem central_cost (hn : 100 ≤ n) (hk : 26 ≤ k) (hu : 2*k ≤ n) :
    Central.bound n k ≤ 0.34 * Real.exp (-0.083*k) := by
  obtain ⟨hl,hh⟩ := height hn hk hu
  have he : 10 ≤ Real.exp 2.32 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hs : 5 ≤ √(k:ℝ) := Real.le_sqrt_of_sq_le (by
    linarith [show (26:ℝ) ≤ k by exact_mod_cast hk])
  have ht := he.trans (Real.exp_le_exp.mpr (show 2.32 ≤ -0.083*k-(1-0.23*H n k) by linarith))
  rw [Real.exp_sub,le_div_iff₀ (by positivity)] at ht
  refine (Central.bound_from26 hk (by omega) hl).trans ?_
  have h1 : 17/√(k:ℝ) ≤ 3.4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (by linarith)

#print axioms near_cost
#print axioms central_cost
end KiwiLean.R411.Half
