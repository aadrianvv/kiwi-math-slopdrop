import KiwiLean.R411.QuadraticMean

/-! # An exact quadratic correction at Chebyshev extrema

At the extrema of Tₘ, the two modes Tₘ₊ⱼ and Tₘ₋ⱼ coincide. Their
difference gives the desired linear and quadratic corrections without
any loss in amplitude on the alternating sample.
-/
namespace KiwiLean.R411.Terminal
open Collar Alternation Set Polynomial Polynomial.Chebyshev
open Spline (sigma eval_iterated_deriv)

variable {m j : ℕ} {a b c M : ℝ} {F : ℝ → ℝ}

theorem sample_mirror (hm : 0 < m) (hj : j ≤ m) (i : ℕ) :
    (T ℝ (m+j:ℕ)).eval (node m i) = (T ℝ (m-j:ℕ)).eval (node m i) := by
  rw [node,T_eval_neg,T_eval_neg,Int.cast_negOnePow_natCast,Int.cast_negOnePow_natCast,
    T_real_cos,T_real_cos,Int.cast_natCast,Int.cast_natCast,Nat.cast_add,Nat.cast_sub hj,
    add_mul,sub_mul,Real.cos_add,Real.cos_sub,angle,
    mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),Real.sin_nat_mul_pi]
  rw [show (m+j:ℕ) = m-j+j*2 by omega,pow_add,pow_mul,←pow_mul, mul_comm j 2,pow_mul]
  norm_num

theorem sample_mean_lt (hm : 0 < m) (hf : ContDiff ℝ m F)
    (hu : ∀ i, |F (node m i)| < a) :
    ∃ t ∈ Icc (-1:ℝ) 1, iteratedDeriv m F t < a*sigma m := by
  let G := fun t => a*(T ℝ m).eval t
  have hg : ContDiff ℝ m G := contDiff_const.mul (smooth_eval _ _)
  have h : Signs (G-F) (-1) 1 ((-1)^m) (m+1) := by
    refine ⟨node m,fun _ _ => node_mem _ _,fun i hi => node_step (by omega),?_⟩
    intro i _
    rw [←node_value hm i,Pi.sub_apply]
    have ht : |(T ℝ m).eval (node m i)| = 1 := by simp [node_value hm,abs_mul]
    have he : (T ℝ m).eval (node m i)*(T ℝ m).eval (node m i) = 1 := by
      rw [←sq,←sq_abs,ht,one_pow]
    have hb : (T ℝ m).eval (node m i)*F (node m i) < a := by
      refine lt_of_le_of_lt (le_abs_self _) ?_
      rw [abs_mul,ht,one_mul]
      exact hu i
    unfold G
    linarith only [hb,congrArg (a*·) he]
  obtain ⟨t,ht,he⟩ := signed_top (hg.sub hf) h
  erw [iteratedDeriv_sub hg.contDiffAt hf.contDiffAt] at he
  unfold G at he
  rw [iteratedDeriv_const_mul_field,eval_iterated_deriv] at he
  dsimp only at he
  rw [top hm] at he
  exact ⟨t,ht,by linarith⟩

theorem sample_mean (hm : 0 < m) (hf : ContDiff ℝ m F)
    (hu : ∀ i, |F (node m i)| ≤ a) :
    ∃ t ∈ Icc (-1:ℝ) 1, iteratedDeriv m F t ≤ a*sigma m := by
  have hc := (contDiff_nat_iff_iteratedDeriv.mp hf).1 m le_rfl
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) hc.continuousOn
  have hp : 0 < sigma m := by unfold sigma; positivity
  refine ⟨x,hx,?_⟩
  by_contra! h
  have hs : a < iteratedDeriv m F x / sigma m := (lt_div_iff₀ hp).mpr h
  obtain ⟨t,ht,he⟩ := sample_mean_lt hm hf (fun i => (hu i).trans_lt hs)
  rw [div_mul_cancel₀ _ hp.ne'] at he
  exact he.not_ge (hmin ht)

theorem mirror_jet (hj : 0 < j) (hu : j ≤ m) (x : ℝ) :
    iteratedDeriv m (fun t => (T ℝ (m+j:ℕ)).eval t - (T ℝ (m-j:ℕ)).eval t) x =
      (derivative^[m] (T ℝ (m+j:ℕ))).eval x := by
  have hh (k : ℕ) : ContDiff ℝ m (fun t => (T ℝ k).eval t) := smooth_eval _ _
  erw [iteratedDeriv_sub (hh (m+j)).contDiffAt (hh (m-j)).contDiffAt,
    eval_iterated_deriv,eval_iterated_deriv]
  have hd : (T ℝ (m-j:ℕ)).natDegree < m := by
    rw [natDegree_T,Int.natAbs_natCast]
    omega
  simp [iterate_derivative_eq_zero hd]

theorem exact_quadratic_mean (hm : 2 ≤ m) (hf : ContDiff ℝ m F)
    (hu : ∀ t ∈ Icc (-1:ℝ) 1, |F t| ≤ 1)
    (hv : ∀ t ∈ Icc (-1:ℝ) 1, M ≤ iteratedDeriv m F t + b*t^2 + c*t) :
    M ≤ sigma m + b/(2*((m:ℝ)+1)) := by
  let G := fun t => (2*b/sigma (m+2))*((T ℝ (m+2:ℕ)).eval t - (T ℝ (m-2:ℕ)).eval t)
  let H := fun t => (c/sigma (m+1))*((T ℝ (m+1:ℕ)).eval t - (T ℝ (m-1:ℕ)).eval t)
  have hs1 : 0 < sigma (m+1) := by unfold sigma; positivity
  have hs2 : 0 < sigma (m+2) := by unfold sigma; positivity
  have hg : ContDiff ℝ m G := contDiff_const.mul ((smooth_eval _ _).sub (smooth_eval _ _))
  have hh : ContDiff ℝ m H := contDiff_const.mul ((smooth_eval _ _).sub (smooth_eval _ _))
  have hbound (i : ℕ) : |F (node m i) + G (node m i) + H (node m i)| ≤ 1 := by
    unfold G H
    rw [sample_mirror (by omega) hm,sample_mirror (by omega) (by omega : 1 ≤ m)]
    simpa using hu _ (node_mem m i)
  obtain ⟨t,ht,ht'⟩ := sample_mean (by omega) ((hf.add hg).add hh) hbound
  erw [iteratedDeriv_add (hf.add hg).contDiffAt hh.contDiffAt] at ht'
  erw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt] at ht'
  unfold G H at ht'
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,mirror_jet (by omega) hm,
    mirror_jet (by omega) (by omega : 1 ≤ m)] at ht'
  have h1 : (derivative^[m] (T ℝ (m+2:ℕ))).eval t =
      sigma (m+2)*(t^2/2 - 1/(4*((m:ℝ)+1))) := by
    have hh := quadratic_eval (show 0 < m+1 by omega) t
    rw [show ((m+1:ℕ):ℝ) = (m:ℝ)+1 by simp] at hh
    exact hh
  have h2 : (derivative^[m] (T ℝ (m+1:ℕ))).eval t = sigma (m+1)*t :=
    penultimate_eval (Nat.succ_pos m) t
  rw [h1,h2,show 2*b/sigma (m+2)*(sigma (m+2)*(t^2/2 - 1/(4*((m:ℝ)+1)))) =
    b*t^2 - b/(2*(m+1)) by field_simp; ring,
    show c/sigma (m+1)*(sigma (m+1)*t) = c*t by field_simp] at ht'
  linarith only [hv _ ht,ht']

#print axioms exact_quadratic_mean
end KiwiLean.R411.Terminal
