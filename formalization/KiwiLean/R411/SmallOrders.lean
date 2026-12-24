import KiwiLean.R411.SmallFractional
import KiwiLean.R411.FourKnotWitness

/-! # The uniform lower bound in §6.2

The direct coefficient estimate proves the desired exponential inequality
without evaluating any logarithmic integrals. It also beats both comparison
values in (6) through order 37.
-/

namespace KiwiLean.R411
open Real Spline

variable {n k : ℕ}

set_option maxHeartbeats 1000000 in
private theorem small_scale_checks :
    ∀ i : Fin 50, 3 ≤ i.val →
      ((0.543 * 0.926^i.val : ℚ)^2 < smallScale i.val ^ 2 * i.val ∧
        (i.val ≤ 37 → (3 / (2*i.val+1) : ℚ)^2 < smallScale i.val ^ 2 * i.val)) := by
  decide +kernel

private theorem scale_gt {q : ℚ} (h : q^2 < smallScale k ^ 2 * k) :
    (q:ℝ) < (smallScale k : ℝ) * √(k:ℝ) := by
  have hh : (q:ℝ)^2 < ((smallScale k : ℝ) * √(k:ℝ))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast h
  have := smallScale_pos k
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hh

theorem small_scale_exponential (hl : 3 ≤ k) (hu : k ≤ 49) :
    0.543 * Real.exp (-0.077 * k) < (smallScale k : ℝ) * √(k:ℝ) := by
  have h := scale_gt (small_scale_checks ⟨k,by omega⟩ hl).1
  dsimp only at h
  push_cast at h
  have he : Real.exp (-0.077) ≤ 0.926 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.077)]
  rw [mul_comm (-0.077:ℝ), Real.exp_nat_mul]
  refine lt_of_le_of_lt ?_ h
  gcongr

theorem small_scale_central (hl : 3 ≤ k) (hu : k ≤ 37) :
    3 / ((2*k+1:ℕ):ℝ) < (smallScale k : ℝ) * √(k:ℝ) := by
  have h := scale_gt ((small_scale_checks ⟨k,by omega⟩ hl).2 hu)
  dsimp only at h
  push_cast at h ⊢
  exact h

theorem small_near_le_central (hn : 256 ≤ n) (hk : k ≤ 49) :
    (nearPref n k : ℝ) * ((nearBase n k : ℝ) ^ ((k:ℝ)/n)) ≤ 3 / ((2*k+1:ℕ):ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : (k:ℝ)/n ≤ 1/5 := by
    rw [div_le_div_iff₀ hn' (by norm_num)]
    have hu : (k:ℝ) ≤ 49 := by exact_mod_cast hk
    have hl : 256 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hb : (nearBase n k : ℝ) ≤ 5 := by
    unfold nearBase
    push_cast
    have hp : (0:ℝ) < (↑(n-k-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-k-1 by omega)
    rw [← le_sub_iff_add_le', div_le_iff₀ hp]
    have h : (2:ℝ)*(k+1) ≤ (↑(n-k-1:ℕ):ℝ) := by
      exact_mod_cast (show 2*(k+1) ≤ n-k-1 by omega)
    linarith
  have hf : (nearBase n k : ℝ) ^ ((k:ℝ)/n) ≤ 1.5 := by
    have hp : 0 ≤ (nearBase n k : ℝ) := by unfold nearBase; positivity
    refine le_trans (b := (5:ℝ)^(1/5:ℝ)) ?_ ?_
    · exact (Real.rpow_le_rpow hp hb (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
    · apply le_of_pow_le_pow_left₀ (show (5:ℕ) ≠ 0 by decide) (by norm_num)
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
  have ha : (nearPref n k : ℝ) ≤ 1/((k:ℝ)+1) := by
    unfold nearPref
    push_cast
    have hp : (0:ℝ) < (↑(n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine le_trans (b := 1/((k:ℝ)+1)*1.5) ?_ ?_
  · exact mul_le_mul ha hf (by unfold nearBase; positivity) (by positivity)
  · push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- An admissible test beats the uniform exponential lower bound in §6.2. -/
theorem small_orders_exponential (hn : 256 ≤ n) (hl : 3 ≤ k) (hu : k ≤ 49) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 0.543 * Real.exp (-0.077*k) <
      |iteratedDeriv k f 0| /
        iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  obtain ⟨f,hf,he⟩ := second_test_theorem (n := n) (k := k) (z := 0.1)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  exact ⟨f,hf,(small_scale_exponential hl hu).trans_le
    ((small_fractional_bound hn hu (by omega)).trans he)⟩

/-- For these orders both estimates in (6) are strictly below the endpoint. -/
theorem small_orders_coarse (hn : 256 ≤ n) (hl : 3 ≤ k) (hu : k ≤ 37) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ Spline.Four.coarse n k <
      |iteratedDeriv k f 0| /
        iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  obtain ⟨f,hf,he⟩ := second_test_theorem (n := n) (k := k) (z := 0.1)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have hk : k ≤ 49 := by omega
  rw [Spline.Four.coarse,max_eq_left (small_near_le_central hn hk)]
  exact ⟨f,hf,(small_scale_central hl hu).trans_le
    ((small_fractional_bound hn hk (by omega)).trans he)⟩

#print axioms small_orders_exponential
#print axioms small_orders_coarse

end KiwiLean.R411
