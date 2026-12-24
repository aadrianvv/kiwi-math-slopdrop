import KiwiLean.R411.TerminalSplice
import KiwiLean.R411.CollarSigns

/-! # Low-degree Chebyshev jets and a mean-value bound

A function bounded by A on the unit interval has an mth derivative
at most A σₘ somewhere. The conclusion follows by differentiating
a run of alternating signs m times.
-/
namespace KiwiLean.R411.Terminal
open Collar Alternation Set Polynomial Polynomial.Chebyshev
open Spline (sigma D D_eval eval_iterated_deriv)

variable {n m : ℕ} {a x : ℝ} {F : ℝ → ℝ}

theorem sigma_step (hn : 0 < n) :
    sigma (n+1) = 2*((n:ℝ)+1)*sigma n := by
  rw [sigma,sigma,Nat.factorial_succ,Nat.add_sub_cancel,
    show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hn]]
  push_cast
  ring

theorem sigma_prev (hn : 2 ≤ n) : sigma (n-1) = sigma n/(2*n) := by
  have hh := sigma_step (show 0 < n-1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one,sub_add_cancel] at hh
  have hn' : 0 < n := by omega
  rw [eq_div_iff (by positivity),mul_comm]
  exact hh.symm

theorem penultimate_eval (hn : 0 < n) (x : ℝ) :
    (derivative^[n-1] (T ℝ n)).eval x = sigma n*x := by
  have he : (derivative^[n-1] (T ℝ n)).eval 1 = sigma n := by
    rw [D_eval hn (by omega),penultimate_D hn]
  rcases lt_trichotomy x 1 with h|rfl|h
  · linarith only [top_slope hn h,he]
  · rwa [mul_one]
  linarith only [top_slope hn h,he]

theorem quadratic_eval (hn : 0 < n) (x : ℝ) :
    (derivative^[n-1] (T ℝ (n+1:ℕ))).eval x =
      sigma (n+1)*(x^2/2 - 1/(4*n)) := by
  have h := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (n+1:ℕ) (n-1) x
  rw [show n-1+2 = n+1 by omega,Nat.sub_add_cancel hn,top (Nat.succ_pos n),
    show (derivative^[n] (T ℝ (n+1:ℕ))).eval x = sigma (n+1)*x from
      penultimate_eval (Nat.succ_pos n) x] at h
  push_cast [Nat.cast_sub hn] at h ⊢
  field_simp
  linarith only [h]

theorem signed_top (hf : ContDiff ℝ m F) (h : Signs F (-1) 1 ((-1)^m) (m+1)) :
    ∃ t ∈ Icc (-1:ℝ) 1, 0 < iteratedDeriv m F t := by
  induction m generalizing F with
  | zero =>
    obtain ⟨v,hv,_,hh⟩ := h
    exact ⟨v 0,hv 0 (by decide),by simpa using hh 0 (by decide)⟩
  | succ m ih =>
    have h' := h.slopes.signs (smooth_succ.mp hf).1
    rw [pow_succ,mul_neg_one,neg_neg] at h'
    rw [iteratedDeriv_succ']
    exact ih (smooth_succ.mp hf).2 h'

theorem mean_bound (hm : 0 < m) (hf : ContDiff ℝ m F)
    (hu : ∀ t ∈ Icc (-1:ℝ) 1, |F t| < a) :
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
      exact hu _ (node_mem _ _)
    unfold G
    linarith only [hb,congrArg (a*·) he]
  obtain ⟨t,ht,he⟩ := signed_top (hg.sub hf) h
  erw [iteratedDeriv_sub hg.contDiffAt hf.contDiffAt] at he
  unfold G at he
  rw [iteratedDeriv_const_mul_field,eval_iterated_deriv] at he
  dsimp only at he
  rw [top hm] at he
  exact ⟨t,ht,by linarith⟩

theorem mean_le (hm : 0 < m) (hf : ContDiff ℝ m F)
    (hu : ∀ t ∈ Icc (-1:ℝ) 1, |F t| ≤ a) :
    ∃ t ∈ Icc (-1:ℝ) 1, iteratedDeriv m F t ≤ a*sigma m := by
  have hc := (contDiff_nat_iff_iteratedDeriv.mp hf).1 m le_rfl
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) hc.continuousOn
  have hp : 0 < sigma m := by unfold sigma; positivity
  refine ⟨x,hx,?_⟩
  by_contra! h
  have hs : a < iteratedDeriv m F x / sigma m := (lt_div_iff₀ hp).mpr h
  obtain ⟨t,ht,he⟩ := mean_bound hm hf (fun t ht => (hu t ht).trans_lt hs)
  rw [div_mul_cancel₀ _ hp.ne'] at he
  exact he.not_ge (hmin ht)

#print axioms quadratic_eval
#print axioms mean_le
end KiwiLean.R411.Terminal
