import KiwiLean.R411.NarrowGaps
import KiwiLean.R411.ShiftedPerturbation

/-! # A shifted comparison beyond x = 0.7 for the first derivative -/
namespace KiwiLean.R411.Narrow
open Alternation Set Polynomial Polynomial.Chebyshev Real NearLarge Central
open Spline (D D_eval)
variable {n : ℕ} {x s ξ y : ℝ} {F : ℝ → ℝ}

theorem last_node (hn : 100 ≤ n) :
    0.99 ≤ node n (n-1) ∧ 1 - 8/(n:ℝ)^2 ≤ node n (n-1) ∧ node n (n-1) < 1 := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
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

theorem affine_choice (hn : 100 ≤ n) (hx : x ∈ Icc (0.7:ℝ) 1) :
    ∃ s : ℝ, 0 < s ∧ 0.96 ≤ s^n ∧ s ≤ 1.18 ∧ s-1+s*x = node n (n-1) := by
  obtain ⟨hξ,hl,hu⟩ := last_node hn
  let s := (1+node n (n-1))/(1+x)
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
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
    (by linarith : 4 ≤ 0.04*(n:ℝ))]

theorem shifted_stationary (hn : 100 ≤ n) (he : s-1+s*x = node n (n-1))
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

theorem near_slope (hn : 100 ≤ n) (hf : IntervalAdmissible n (-1) 1 F)
    (hx : x ∈ Icc (0.7:ℝ) 1) (hz : iteratedDeriv 2 F x = 0) :
    |iteratedDeriv 1 F x| ≤ 0.44 * (n:ℝ)^2 := by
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
  have ht := lt_trans (by positivity : 0 < 0.44*(n:ℝ)^2) h
  have hr : |r| < 0.96 := by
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

theorem slope_cos_bound (n : ℕ) (hy : y ∈ Icc (0:ℝ) 0.8) :
    |(derivative (T ℝ n)).eval y| ≤ 2*n := by
  let a := Real.arccos y
  have ha : Real.cos a = y := Real.cos_arccos (by linarith [hy.1]) (by linarith [hy.2])
  have hd := ((T ℝ n).hasDerivAt (Real.cos a)).comp a (Real.hasDerivAt_cos a)
  change HasDerivAt (fun x => (T ℝ n).eval (Real.cos x))
    ((derivative (T ℝ n)).eval (Real.cos a) * -Real.sin a) a at hd
  have he : (fun x => (T ℝ n).eval (Real.cos x)) = (fun x => Real.cos (n*x)) := by
    funext x
    rw [T_real_cos,Int.cast_natCast]
  rw [he] at hd
  have hh := congrArg abs (hd.unique ((hasDerivAt_id' a).const_mul (n:ℝ)).cos)
  rw [ha,abs_mul,abs_neg,abs_mul,abs_neg,mul_one,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hh
  have hs : 0.5 ≤ |Real.sin a| := by
    have h := Real.sin_sq_add_cos_sq a
    rw [ha,←sq_abs] at h
    nlinarith [hy.1,hy.2,abs_nonneg (Real.sin a)]
  linarith only [hh,mul_le_mul_of_nonneg_left hs (abs_nonneg ((derivative (T ℝ n)).eval y)),
    mul_le_mul_of_nonneg_right (Real.abs_sin_le_one ((n:ℝ)*a)) (Nat.cast_nonneg (α := ℝ) n)]

theorem central_slope (hn : 100 ≤ n) (hf : IntervalAdmissible n (-1) 1 F)
    (hx : x ∈ Icc (0:ℝ) 0.7) :
    |iteratedDeriv 1 F x| ≤ 0.44 * (n:ℝ)^2 := by
  have hb := scale_pos (show 1 < n by omega)
  let t := scale n 1*(1-x)
  have ht : t ∈ Icc (0.08*scale n 1) (scale n 1) := by
    unfold t
    exact ⟨by nlinarith [hx.2],by nlinarith [hx.1]⟩
  obtain ⟨u,i,grid,_,hq⟩ := chebyshev_nodes (show 1+1 < n by omega)
  obtain ⟨s,hs,hz⟩ := nearby hn (by decide : 1 ≤ 3) ht grid.equation
  let y := coord (scale n 1) s
  have he : x ≤ y := by
    unfold y coord
    rw [le_sub_comm,div_le_iff₀ hb]
    exact hs.2.trans_eq (mul_comm _ _)
  have hδ : y-x ≤ 0.046 := by
    unfold y coord
    have := hs.1
    unfold t at this
    field_simp
    linarith
  have hy : y ∈ Icc (0:ℝ) 0.8 := ⟨hx.1.trans he,by linarith [hx.2]⟩
  have hd : 0 < D n (1+1) := by have : 0 < n := (by omega); unfold D; positivity
  rw [hq] at hz
  have h := node_dilation (by omega : 1 < n) hf hx.1 he (by linarith [hy.2]) (by linarith)
    ((div_eq_zero_iff.mp hz).resolve_right hd.ne')
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : Real.exp (0.07*(1:ℕ)) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (0.07:ℝ)*(1:ℕ) ≤ 1)).trans exp_one_lt_three.le
  exact h.trans ((mul_le_mul hr (slope_cos_bound n hy) (abs_nonneg _) (by norm_num)).trans
    (by nlinarith))

theorem first_stationary (hn : 100 ≤ n) (hf : IntervalAdmissible n (-1) 1 F)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : iteratedDeriv 2 F x = 0) :
    |iteratedDeriv 1 F x| / D n 1 ≤ 0.44 := by
  have hn' : 0 < n := by omega
  have hD : D n 1 = (n:ℝ)^2 := by
    rw [←D_eval hn' (by omega : 1 ≤ n),Function.iterate_one,Polynomial.Chebyshev.derivative_T_eval_one]
    norm_num
  rw [hD,div_le_iff₀ (by positivity)]
  rcases le_total x 0.7 with h|h
  · exact central_slope hn hf ⟨hx.1,h⟩
  exact near_slope hn hf ⟨h,hx.2⟩ hz

#print axioms first_stationary
end KiwiLean.R411.Narrow
