import KiwiLean.R411.MiddleOrders

/-! # Backward reference bound and the first test for n ≥ 100 -/
namespace KiwiLean.R411.Backward
open Real Middle Spline
variable {n k r : ℕ}

private theorem sigma_growth (hn : 100 ≤ n) :
    2 * (n:ℝ)^n ≤ 0.755 * ((n:ℝ)+1)^n := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl : 0.99 ≤ (n:ℝ) * Real.log (((n:ℝ)+1)/n) := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hh ⊢
    have hx : 0.99 ≤ (n:ℝ)/(n+1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have he : (n:ℝ) / (n+1) = n * (1 - (n:ℝ)/(n+1)) := by field_simp; ring
    exact hx.trans (he.le.trans (mul_le_mul_of_nonneg_left (by linarith) hn0.le))
  have he : (2:ℝ) / 0.755 ≤ Real.exp 0.99 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hu := he.trans (Real.exp_le_exp.mpr hl)
  rw [Real.exp_nat_mul, Real.exp_log (by positivity), div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)] at hu
  exact hu.trans_eq (mul_comm _ _)

theorem sigma_upper (hn : 100 ≤ n) : sigma n ≤ (0.755 * (n:ℝ))^n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : (2:ℚ)^(100-1:ℕ) * (Nat.factorial 100 : ℚ) ≤ (0.755 * (100:ℚ))^100 := by
      decide +kernel
    have he := (Rat.cast_le (K := ℝ)).mpr h
    unfold sigma
    push_cast at he ⊢
    exact he
  | succ n hn ih =>
    have hs : sigma (n+1) = sigma n * (2*(n+1:ℝ)) := by
      unfold sigma
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]]
      ring
    rw [hs, Nat.cast_add, Nat.cast_one]
    refine le_trans (mul_le_mul_of_nonneg_right ih (by positivity)) ?_
    rw [pow_succ, mul_pow, mul_pow]
    linear_combination (0.755^n * ((n:ℝ)+1)) * sigma_growth hn

theorem reference_lower (hn : 100 ≤ n) (hr : 2*r ≤ n) :
    0.88 * Real.exp (-0.11*H n (n-r)) ≤ reference n (n-r) := by
  have hn0 : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have he : Real.exp (-0.172*r) * sigma n ^ ((r:ℝ)/n) ≤ (2*n/π)^r := by
    have hh := Real.rpow_le_rpow hs.le (sigma_upper hn) (show 0 ≤ (r:ℝ)/n by positivity)
    rw [←Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      Real.rpow_natCast] at hh
    refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
    rw [mul_comm (-0.172:ℝ),Real.exp_nat_mul,←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [Real.exp_neg,inv_mul_eq_div,div_le_div_iff₀ (by positivity) Real.pi_pos]
    have hl := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.172) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at hl
    nlinarith [Real.pi_lt_d4]
  have h : 0.88 * Real.exp (-0.11*H n (n-r)) ≤ Real.exp (-0.172*r)*Real.exp (rev n r) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show 0.88 ≤ Real.exp (-0.12) by linarith [Real.add_one_le_exp (-0.12)])
      (by positivity)) ?_
    have ha := ratio_half hn0 hr
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp,H_reverse hn0 (by omega),rev]
    linarith only [ha,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) r),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg ((r:ℝ)/n)),
      Nat.cast_nonneg (α := ℝ) r]
  have hs' : sigma n ^ (((n-r:ℕ):ℝ)/n) * sigma n ^ ((r:ℝ)/n) = sigma n := by
    rw [←Real.rpow_add hs,←add_div,Nat.cast_sub (show r ≤ n by omega),sub_add_cancel,
      div_self (by positivity : (n:ℝ) ≠ 0),Real.rpow_one]
  rw [reference,mul_div_right_comm]
  change _ ≤ Middle.weight n (n-r) * _
  refine h.trans ?_
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hs ((r:ℝ)/n))).mp
  calc
    _ = Real.exp (-0.172*r) * sigma n ^ ((r:ℝ)/n) * Real.exp (rev n r) := by ring
    _ ≤ (2*n/π)^r * Real.exp (rev n r) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = ((2*n/π)^r * Real.exp (rev n r) / sigma n) * sigma n := by field_simp
    _ ≤ Middle.weight n (n-r) * sigma n :=
      mul_le_mul_of_nonneg_right (backward_product hn0 hr) hs.le
    _ = _ := by rw [mul_assoc,hs']

theorem test (hn : 100 ≤ n) (hk : n ≤ 2*k) (hr : 4 ≤ n-k) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 0.34*Real.exp (-0.11*H n k) ≤
      |iteratedDeriv k f 0| / D n k := by
  obtain ⟨f,hf,he⟩ := first_test_rational (n := n) (k := k) (by omega) (by omega)
  have href := reference_lower (r := n-k) hn (by omega)
  rw [Nat.sub_sub_self (by omega : k ≤ n)] at href
  have hrf : 0.39 ≤ (rationalFactor k (n-k) : ℝ) := by
    have hk' : (50:ℝ) ≤ k := by exact_mod_cast (show 50 ≤ k by omega)
    have hr' : (4:ℝ) ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast hr
    unfold rationalFactor
    push_cast
    refine le_trans (b := (36/25:ℝ) * (1/(1+(1+1/50)*(1+1/4)/2)-1/3)) (by norm_num) ?_
    gcongr
  refine ⟨f,hf,le_trans ?_ he⟩
  refine le_trans ?_ (mul_le_mul href hrf (by norm_num) (reference_pos (by omega) (by omega)).le)
  linarith [Real.exp_pos (-0.11 * H n k)]

#print axioms test
end KiwiLean.R411.Backward
