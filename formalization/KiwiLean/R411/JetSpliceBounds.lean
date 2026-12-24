import KiwiLean.R411.JetSplice

/-! # Exact and absolute errors for a splice

An affine extension of a constant top jet gives exactly one signed
monomial correction. Freezing a Lipschitz jet gives the same monomial
as an upper bound for the error.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set MeasureTheory intervalIntegral

def loss (n : ℕ) (σ t : ℝ) := σ * t^n / n.factorial

variable {m : ℕ} {a b x σ : ℝ} {F : ℝ → ℝ}

theorem integral_loss (m : ℕ) (σ b x : ℝ) :
    (∫ t in x..b, loss m σ (b-t)) = loss (m+1) σ (b-x) := by
  rw [integral_comp_sub_left (loss m σ) b]
  simp only [loss]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow,
    sub_self,zero_pow (Nat.succ_ne_zero m),sub_zero,Nat.factorial_succ]
  push_cast
  field_simp

theorem splice_difference (hf : ContDiff ℝ (↑(m+1:ℕ)) F) (a b x : ℝ) :
    splice (m+1) b a F x - F x = -(∫ t in x..b, splice m b a (deriv F) t - deriv F t) := by
  obtain ⟨hd,hg⟩ := smooth_succ.mp hf
  rw [splice,integral_symm,intervalIntegral.integral_sub
    ((smooth_splice hg b a).continuous.intervalIntegrable x b)
    (hg.continuous.intervalIntegrable x b),integral_eq_sub_of_hasDerivAt
    (fun t _ => (hd t).hasDerivAt) (hg.continuous.intervalIntegrable x b)]
  ring

theorem splice_bound (hf : ContDiff ℝ m F) (hx : x ∈ Icc 0 b)
    (hl : ∀ t ∈ Icc 0 b, |iteratedDeriv m F b - iteratedDeriv m F t| ≤ σ * (b-t)) :
    |splice m b 0 F x - F x| ≤ loss (m+1) σ (b-x) := by
  induction m generalizing F x with
  | zero =>
    simpa [splice,loss,max_eq_left hx.2] using hl x hx
  | succ m ih =>
    rw [splice_difference hf,abs_neg,←integral_loss,←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hx.2
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Real.norm_eq_abs]
      simp only [iteratedDeriv_succ'] at hl
      exact ih (smooth_succ.mp hf).2 ⟨hx.1.trans ht.1.le,ht.2⟩ hl
    · exact (show Continuous (fun t => loss (m+1) σ (b-t)) by unfold loss; fun_prop).intervalIntegrable _ _

theorem splice_exact (hf : ContDiff ℝ m F) (hx : x ∈ Icc 0 b)
    (hl : ∀ t ∈ Icc 0 b, iteratedDeriv m F t = iteratedDeriv m F b) (a : ℝ) :
    splice m b a F x - F x = (-1:ℝ)^m * loss (m+1) a (b-x) := by
  induction m generalizing F x with
  | zero =>
    have he : F x = F b := by simpa using hl x hx
    simp [splice,loss,max_eq_left hx.2,max_eq_left (sub_nonneg.mpr hx.2),he]
  | succ m ih =>
    rw [splice_difference hf]
    have he : (∫ t in x..b, splice m b a (deriv F) t - deriv F t) =
        ∫ t in x..b, (-1:ℝ)^m * loss (m+1) a (b-t) := by
      apply integral_congr
      rw [uIcc_of_le hx.2]
      simp only [iteratedDeriv_succ'] at hl
      exact fun _ ht => ih (smooth_succ.mp hf).2 ⟨hx.1.trans ht.1,ht.2⟩ hl
    rw [he,intervalIntegral.integral_const_mul,integral_loss,pow_succ]
    ring

theorem abs_splice_exact (hf : ContDiff ℝ m F) (hx : x ∈ Icc 0 b)
    (hl : ∀ t ∈ Icc 0 b, iteratedDeriv m F t = iteratedDeriv m F b) (a : ℝ) :
    |splice m b a F x - F x| = loss (m+1) |a| (b-x) := by
  rw [splice_exact hf hx hl,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,loss,loss,
    abs_div,abs_mul,abs_pow,abs_of_nonneg (sub_nonneg.mpr hx.2),
    abs_of_nonneg (by positivity : 0 ≤ ((m+1).factorial:ℝ))]

theorem loss_mono (m : ℕ) (hσ : 0 ≤ σ) (hx : x ∈ Icc 0 b) :
    loss m σ (b-x) ≤ loss m σ b := by
  unfold loss
  have hh : 0 ≤ b-x := sub_nonneg.mpr hx.2
  gcongr
  exact sub_le_self _ hx.1

#print axioms splice_exact
#print axioms splice_bound
end KiwiLean.R411.Collar
