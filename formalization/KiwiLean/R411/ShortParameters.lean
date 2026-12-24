import KiwiLean.R411.ShortChecks
import KiwiLean.R411.KarlinBackward

/-! # Explicit parameters for the terminal derivative orders -/
namespace KiwiLean.R411.Short
open NearLarge Central Backward Real

variable {n k : ℕ}

theorem scale_bounds (hn : 100 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 25) :
    let r : ℝ := ((n-k:ℕ):ℝ)
    r ≤ scale n k ∧ scale n k ≤ (1+(r-1)/151)*r ∧
    r-1 ≤ beta n k * scale n k ∧ beta n k ≤ 1 ∧
    1-beta n k-1/r ≤ 1/k := by
  let r : ℝ := ((n-k:ℕ):ℝ)
  have he : r = (n:ℝ)-k := Nat.cast_sub (by omega)
  have hr : 4 ≤ r := by unfold r; exact_mod_cast hl
  have hk : (75:ℝ) ≤ k := by exact_mod_cast (show 75 ≤ k by omega)
  have hp := scale_pos (show k < n by omega)
  have hb : beta n k ≤ 1 := by
    rw [beta,div_le_one hp,scale,scale,Nat.cast_add,Nat.cast_one]
    exact div_le_div₀ (by nlinarith) (by nlinarith) (by positivity) (by linarith)
  change r ≤ _ ∧ _ ≤ (1+(r-1)/151)*r ∧ r-1 ≤ _ ∧ _ ∧ 1-beta n k-1/r ≤ _
  refine ⟨?_,?_,?_,hb,?_⟩
  · rw [scale,le_div_iff₀ (by positivity)]
    nlinarith [show r^2 ≥ r by nlinarith]
  · have hs : scale n k = (1+(r-1)/(2*(k:ℝ)+1))*r := by
      rw [scale,he]
      field_simp
      ring
    rw [hs]
    gcongr <;> linarith
  · rw [beta,div_mul_cancel₀ _ hp.ne',scale,Nat.cast_add,Nat.cast_one,le_div_iff₀ (by positivity)]
    nlinarith [show r^2 ≥ 3*r by nlinarith]
  rw [←grid_weight_sum (by omega : k < n),div_le_div_iff₀ (by positivity)
    (by have : 0 < k := (by omega); positivity)]
  nlinarith [show 0 ≤ ((n-k-1:ℕ):ℝ)/scale n k by positivity,
    mul_nonneg (show 0 ≤ ((n-k-1:ℕ):ℝ)/scale n k by positivity) (Nat.cast_nonneg (α := ℝ) k)]

theorem radius_bounds (hn : 100 ≤ n) (hl : 4 ≤ n-k) (hr : n-k ≤ 25) :
    lower (n-k) ≤ radius n k ∧ radius n k ≤ 1 := by
  have hn0 : 0 < n := by omega
  have hu : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr
    (by exact_mod_cast (show k ≤ n by omega))
  have hs : 1-((n-k:ℕ):ℝ)/100 ≤ (k:ℝ)/n := by
    rw [sub_le_comm,show 1-(k:ℝ)/n = ((n-k:ℕ):ℝ)/n by
      rw [Nat.cast_sub (by omega : k ≤ n),sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hn)
  unfold lower radius
  constructor
  · have h' : ((n-k:ℕ):ℝ) ≤ 25 := by exact_mod_cast hr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hs 2) (by norm_num)
  nlinarith [show 0 ≤ (k:ℝ)/n by positivity]

#print axioms scale_bounds
end KiwiLean.R411.Short
