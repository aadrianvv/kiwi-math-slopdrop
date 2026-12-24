import KiwiLean.R411.CollarAlternant

/-! # Weak alternation under a strict contraction -/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Polynomial Polynomial.Chebyshev
open Spline (sigma)
open Alternation (smooth_eval top_slope)

def Weak (F : ℝ → ℝ) (m : ℕ) :=
  ∃ (s : ℝ) (x : ℕ → ℝ), |s| = 1 ∧ (∀ i < m, x i ∈ Icc (-1:ℝ) 1) ∧
    (∀ i, i+1 < m → x i < x (i+1)) ∧ ∀ i < m, 0 ≤ s*(-1)^i*F (x i)

variable {F : ℝ → ℝ} {m n : ℕ} {σ : ℝ}

theorem Weak.step (h : Weak F (m+1)) (hd : Differentiable ℝ F) :
    Weak (deriv F) m := by
  obtain ⟨s,x,hε,hm,ho,hs⟩ := h
  have he (i : ℕ) : ∃ t, i < m →
      t ∈ Ioo (x i) (x (i+1)) ∧ 0 ≤ -s*(-1)^i*deriv F t := by
    by_cases hi : i < m
    · have hp := ho i (by omega)
      obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope F hp hd.continuous.continuousOn hd.differentiableOn
      refine ⟨t,fun _ => ⟨ht,?_⟩⟩
      rw [he,←mul_div_assoc]
      apply div_nonneg _ (sub_nonneg.mpr hp.le)
      have hh := hs (i+1) (by omega)
      rw [pow_succ] at hh
      linarith only [hh,hs i (by omega)]
    · exact ⟨0,fun h => (hi h).elim⟩
  choose t ht using he
  refine ⟨-s,t,by rwa [abs_neg],?_,?_,fun i hi => (ht i hi).2⟩
  · intro i hi
    exact ⟨(hm i (by omega)).1.trans (ht i hi).1.1.le,
      (ht i hi).1.2.le.trans (hm (i+1) (by omega)).2⟩
  · intro i hi
    exact (ht i (by omega)).1.2.trans (ht (i+1) hi).1.1

theorem Weak.impossible (h : Weak F (m+3)) (hf : ContDiff ℝ m F)
    (ht : StrictMonoOn (iteratedDeriv m F) (Icc (-1) 1)) : False := by
  induction m generalizing F with
  | zero =>
    rw [iteratedDeriv_zero] at ht
    obtain ⟨s,x,hε,hm,ho,hs⟩ := h
    have h₀ := hs 0 (by decide)
    have h₁ := hs 1 (by decide)
    have h₂ := hs 2 (by decide)
    norm_num at h₀ h₁ h₂
    have hpos := abs_pos.mp (hε.symm ▸ (by norm_num : (0:ℝ) < 1) : 0 < |s|)
    rcases lt_or_gt_of_ne hpos with h|h
    · have hh := ht (hm 1 (by decide)) (hm 2 (by decide)) (ho 1 (by decide))
      linarith only [h₁,h₂,mul_lt_mul_of_neg_left hh h]
    · have hh := ht (hm 0 (by decide)) (hm 1 (by decide)) (ho 0 (by decide))
      linarith only [h₀,h₁,mul_lt_mul_of_pos_left hh h]
  | succ m ih =>
    rw [iteratedDeriv_succ'] at ht
    obtain ⟨hd,hf'⟩ := smooth_succ.mp hf
    rw [show m+1+3 = (m+3)+1 by omega] at h
    exact ih (h.step hd) hf' ht

def diff (n : ℕ) (F : ℝ → ℝ) :=
  (fun t => (T ℝ n).eval t) - fun t => (-1:ℝ)^n * F t

theorem no_weak (hn : 0 < n) (hf : JetClass n σ (-1) 1 F) (hs : σ < sigma n) :
    ¬ Weak (diff n F) (n+2) := by
  have h₁ := smooth_eval (T ℝ n) (n-1)
  have h₂ : ContDiff ℝ (n-1:ℕ) (fun t => (-1:ℝ)^n * F t) := contDiff_const.mul hf.1
  have hh : ContDiff ℝ (n-1:ℕ) (diff n F) := h₁.sub h₂
  intro h
  rw [show n+2 = n-1+3 by omega] at h
  apply h.impossible hh
  intro x hx y hy hxy
  have he := hf.2.2 y hy x hx
  rw [abs_of_pos (sub_pos.mpr hxy)] at he
  have hv := he.trans_lt (mul_lt_mul_of_pos_right hs (sub_pos.mpr hxy))
  have hu : (-1:ℝ)^n * (iteratedDeriv (n-1) F y - iteratedDeriv (n-1) F x) <
      sigma n*(y-x) := by
    apply lt_of_le_of_lt (le_abs_self _)
    rwa [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [diff,iteratedDeriv_sub h₁.contDiffAt h₂.contDiffAt,iteratedDeriv_const_mul_field,
    iteratedDeriv_sub h₁.contDiffAt h₂.contDiffAt,iteratedDeriv_const_mul_field,
    Spline.eval_iterated_deriv]
  linarith only [hu,top_slope hn hxy]

#print axioms no_weak
end KiwiLean.R411.Collar
