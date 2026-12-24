import KiwiLean.P4a.LampertiLoad
import KiwiLean.P4a.IsonormalProcess

/-! A concrete realization of the stationary output and the original
fractional Brownian covariance, at arbitrary real (respectively nonnegative)
times. These statements are at the process level, prior to modification. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real ProbabilityTheory
open scoped NNReal RealInnerProductSpace
noncomputable section

variable {H : ℝ} (h₀ : 0 < H) (h₁ : H < 1)

theorem corr_gram (s t : ℝ) :
    ⟪lampertiLoad h₀ h₁ s,lampertiLoad h₀ h₁ t⟫ = corr H |s-t| := by
  wlog h : t ≤ s generalizing s t
  · rw [real_inner_comm,abs_sub_comm]
    exact this t s (le_of_not_ge h)
  simpa only [abs_of_nonneg (sub_nonneg.mpr h),add_sub_cancel] using
    (lamperti_gram h₀ h₁ t (sub_nonneg.mpr h))

def fbmLoad (s : ℝ) : Paired :=
  if s = 0 then 0 else exp (H*log s) • lampertiLoad h₀ h₁ (log s)

theorem fbmLoad_exp (s : ℝ) :
    fbmLoad h₀ h₁ (exp s) = exp (H*s) • lampertiLoad h₀ h₁ s := by
  simp [fbmLoad,exp_ne_zero]

theorem fbm_gram {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ⟪fbmLoad h₀ h₁ s,fbmLoad h₀ h₁ t⟫ = fbmCov H s t := by
  wlog h : t ≤ s generalizing s t
  · rw [real_inner_comm,this ht hs (le_of_not_ge h)]
    simp only [fbmCov,abs_sub_comm t s,add_comm]
  rcases ht.eq_or_lt with rfl|hp
  · simp [fbmLoad,fbmCov,abs_of_nonneg hs,Real.zero_rpow (show 2*H ≠ 0 by positivity)]
  have hs' := hp.trans_le h
  have he := lamperti_covariance H (log t) (sub_nonneg.mpr (Real.log_le_log hp h))
  rw [add_sub_cancel,exp_log hs',exp_log hp] at he
  rw [fbmLoad,fbmLoad,ite_eq_right hs'.ne',ite_eq_right hp.ne',real_inner_smul_left,
    real_inner_smul_right,corr_gram,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp h)),← he,
    neg_mul,neg_mul,exp_neg,exp_neg]
  field_simp

include h₀ h₁

theorem lamperti_process :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ Y : ℝ → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ IsGaussianProcess Y P ∧
        (∀ t, (∫ ω, Y t ω ∂P) = 0) ∧
        ∀ s t, (∫ ω, Y s ω * Y t ω ∂P) = corr H |s-t| := by
  obtain ⟨Ω,m,P,hP,Y,hm,hg,hz,hc⟩ :=
    Isonormal.exists_gaussian_family (lampertiLoad h₀ h₁)
  exact ⟨Ω,m,P,hP,Y,hm,hg,hz,fun s t ↦ (hc s t).trans (corr_gram h₀ h₁ s t)⟩

theorem fbm_process :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ B : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (B t)) ∧ IsGaussianProcess B P ∧
        (∀ t, (∫ ω, B t ω ∂P) = 0) ∧
        ∀ s t, (∫ ω, B s ω * B t ω ∂P) = fbmCov H s t := by
  obtain ⟨Ω,m,P,hP,B,hm,hg,hz,hc⟩ :=
    Isonormal.exists_gaussian_family (fun s : ℝ≥0 ↦ fbmLoad h₀ h₁ s)
  exact ⟨Ω,m,P,hP,B,hm,hg,hz,fun s t ↦ (hc s t).trans (fbm_gram h₀ h₁ s.2 t.2)⟩

#print axioms fbm_gram
#print axioms lamperti_process
#print axioms fbm_process
end
end KiwiLean.P4a
