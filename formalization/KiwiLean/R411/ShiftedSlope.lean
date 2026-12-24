import KiwiLean.R411.ShiftedPerturbation

/-! # The shifted stationary comparison at the first derivative

Place the last retained extremum at the candidate, and choose c so
that the second derivative vanishes there. The first derivative is
then determined exactly by the Chebyshev differential equation.
-/
namespace KiwiLean.R411.Alternation
open Set Polynomial Polynomial.Chebyshev Real

variable {n : ℕ} {x s ξ : ℝ} {F : ℝ → ℝ}

theorem last_node (hn : 256 ≤ n) :
    0.99 ≤ node n (n-1) ∧ 1 - 8/(n:ℝ)^2 ≤ node n (n-1) ∧ node n (n-1) < 1 := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha : angle n (n-1) = π-π/n := by
    rw [angle,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    field_simp
  have h : 1 - 8/(n:ℝ)^2 ≤ node n (n-1) := by
    rw [node,ha,cos_pi_sub,neg_neg]
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    field_simp
    nlinarith [pi_lt_four,pi_pos]
  have hu := node_step (show n-1 < n by omega)
  exact ⟨le_trans (by rw [le_sub_comm,div_le_iff₀ (by positivity)]; nlinarith) h,h,
    hu.trans_le (node_mem _ _).2⟩

theorem affine_choice (hn : 256 ≤ n) (hx : x ∈ Icc (0.5:ℝ) 1) :
    ∃ s : ℝ, 0 < s ∧ 0.98 ≤ s^n ∧ s ≤ 4/3 ∧ s-1+s*x = node n (n-1) := by
  obtain ⟨hξ,hl,hu⟩ := last_node hn
  let s := (1+node n (n-1))/(1+x)
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx' : 0 < x := by linarith [hx.1]
  have hs : 0 < s := div_pos (by linarith) (by linarith)
  have he : s-1+s*x = node n (n-1) := by unfold s; field_simp; ring
  refine ⟨s,hs,?_,by nlinarith [hx.1],he⟩
  have h : 1 - 4/(n:ℝ)^2 ≤ s := by
    rw [sub_le_comm,le_div_iff₀ (by positivity)]
    rw [sub_le_comm,le_div_iff₀ (by positivity)] at hl
    linarith [mul_le_mul_of_nonneg_right (show 1-node n (n-1) ≥ 2*(1-s) by nlinarith [hx.2]) (sq_nonneg (n:ℝ))]
  have h1 := one_add_mul_le_pow (show -2 ≤ s-1 by linarith) n
  rw [add_sub_cancel] at h1
  refine le_trans ?_ h1
  have h2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_sub,mul_one,show (n:ℝ)*(4/(n:ℝ)^2) = 4/n by field_simp] at h2
  linarith [(div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (by linarith : 4 ≤ 0.02*(n:ℝ))]

theorem shifted_stationary (hn : 256 ≤ n) (he : s-1+s*x = node n (n-1))
    (hξ : ξ = node n (n-1)) :
    iteratedDeriv 1 (shifted n s (-(1-ξ^2)/(3*ξ))) x = -s*(n:ℝ)^2/(3*ξ) ∧
    iteratedDeriv 2 (shifted n s (-(1-ξ^2)/(3*ξ))) x = 0 := by
  have hξ' : 0 < ξ := by rw [hξ]; linarith [(last_node hn).1]
  have h0 : (T ℝ n).eval ξ = -1 := by
    rw [hξ,node_value (by omega)]
    conv => lhs; lhs; rw [show n = (n-1)+1 by omega,pow_succ]
    rcases neg_one_pow_eq_or ℝ (n-1) with h|h <;> rw [h] <;> norm_num
  have h1 : (derivative^[1] (T ℝ n)).eval ξ = 0 := by
    rw [hξ]; exact node_derivative (by omega) (by omega)
  have h2 := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) n 0 ξ
  have h3 := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) n 1 ξ
  rw [h1,Function.iterate_zero_apply,h0] at h2
  rw [h1] at h3
  norm_num at h2 h3
  rw [shifted_jet (by omega),shifted_jet (by omega),he,←hξ,h1,zero_add]
  constructor
  · norm_num
    field_simp
    linarith only [congrArg (s*·) h2]
  norm_num
  field_simp
  right
  linarith only [h3]

#print axioms shifted_stationary

theorem near_slope (hn : 256 ≤ n) (hf : IntervalAdmissible n (-1) 1 F)
    (hx : x ∈ Icc (0.5:ℝ) 1) (hz : iteratedDeriv 2 F x = 0) :
    |iteratedDeriv 1 F x| ≤ 0.47 * (n:ℝ)^2 := by
  by_contra! h
  obtain ⟨s,hs,hp,hu,he⟩ := affine_choice hn hx
  let ξ := node n (n-1)
  have hl : 0.99 ≤ ξ := (last_node hn).1
  have hξ : 0 < ξ := by linarith
  let c := -(1-ξ^2)/(3*ξ)
  have hc : c ≤ 0 := by
    have hh : ξ < 1 := (last_node hn).2.2
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have h0 := shifted_stationary hn he (show ξ = node n (n-1) by rfl)
  let r := (-s*(n:ℝ)^2/(3*ξ)) / iteratedDeriv 1 F x
  have ht := lt_trans (by positivity : 0 < 0.47*(n:ℝ)^2) h
  have hr : |r| < 0.98 := by
    unfold r
    rw [abs_div,abs_div,abs_mul,abs_neg,abs_of_pos hs,abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by positivity : 0 < 3*ξ),div_lt_iff₀ ht,div_lt_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_left hl ht.le,h,ht]
  have h1 : r * iteratedDeriv 1 F x = -s*(n:ℝ)^2/(3*ξ) :=
    div_mul_cancel₀ _ (abs_pos.mp ht)
  apply excludes_double (k := 1) (difference_samples (by omega) hf hs
    (by linarith : |r| < 1) hc hx.2 he) (smooth_difference hf s c r) (by omega)
    (difference_top (by omega) hf hs (hr.le.trans hp) c) ⟨by linarith [hx.1],hx.2⟩
  · rw [difference_jet hf (by omega),h1,h0.1,sub_self]
  rw [difference_jet hf (by omega),hz,mul_zero,sub_zero]
  exact h0.2

#print axioms near_slope
end KiwiLean.R411.Alternation
