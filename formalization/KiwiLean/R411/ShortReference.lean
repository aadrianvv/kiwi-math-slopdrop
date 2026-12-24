import KiwiLean.R411.BackwardReference

/-! # A rational endpoint lower bound for small complementary orders -/
namespace KiwiLean.R411.Short
open Real Middle Spline
variable {n k r : ℕ}

theorem reference_lower (hn : 100 ≤ n) (hr : 2*r ≤ n) (hl : 4 ≤ r) :
    (0.84:ℝ)^r ≤ reference n (n-r) := by
  have hn0 : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have he : (0.84:ℝ)^r * sigma n ^ ((r:ℝ)/n) ≤ (2*n/π)^r := by
    have hh := Real.rpow_le_rpow hs.le (Backward.sigma_upper hn) (show 0 ≤ (r:ℝ)/n by positivity)
    rw [←Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      Real.rpow_natCast] at hh
    refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_lt_d4,show 0 < (n:ℝ) by positivity]
  have hv : 0 ≤ rev n r := by
    have ha := ratio_half hn0 hr
    have hh : 0 ≤ (r:ℝ)/n := by positivity
    have hr' : 4 ≤ (r:ℝ) := by exact_mod_cast hl
    unfold rev
    linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ (r:ℝ)*(r/n:ℝ) by positivity),
      mul_le_mul_of_nonneg_right hr' hh,hh]
  have hs' : sigma n ^ (((n-r:ℕ):ℝ)/n) * sigma n ^ ((r:ℝ)/n) = sigma n := by
    rw [←Real.rpow_add hs,←add_div,Nat.cast_sub (show r ≤ n by omega),sub_add_cancel,
      div_self (by positivity : (n:ℝ) ≠ 0),Real.rpow_one]
  rw [reference,mul_div_right_comm]
  change _ ≤ Middle.weight n (n-r) * _
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hs ((r:ℝ)/n))).mp
  rw [mul_assoc (Middle.weight n (n-r)),hs']
  refine he.trans (le_trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hv)) ?_)
  exact (div_le_iff₀ hs).mp (backward_product hn0 hr)

theorem test (hn : 100 ≤ n) (hk : n ≤ 2*k) (hr : 4 ≤ n-k) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 0.39*0.84^(n-k) ≤ |iteratedDeriv k f 0| / D n k := by
  obtain ⟨f,hf,he⟩ := first_test_rational (n := n) (k := k) (by omega) (by omega)
  have href := reference_lower hn (by omega) hr
  rw [Nat.sub_sub_self (by omega : k ≤ n)] at href
  have hrf : 0.39 ≤ (rationalFactor k (n-k) : ℝ) := by
    have hk' : (50:ℝ) ≤ k := by exact_mod_cast (show 50 ≤ k by omega)
    have hr' : (4:ℝ) ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast hr
    unfold rationalFactor
    push_cast
    refine le_trans (b := (36/25:ℝ) * (1/(1+(1+1/50)*(1+1/4)/2)-1/3)) (by norm_num) ?_
    gcongr
  refine ⟨f,hf,le_trans ?_ he⟩
  rw [mul_comm]
  exact mul_le_mul href hrf (by norm_num) (reference_pos (by omega) (by omega)).le

#print axioms test
end KiwiLean.R411.Short
