import KiwiLean.P4a.LampertiNoise
import KiwiLean.P4b.FBMProcess
import Mathlib.Probability.Moments.Variance

/-! The concrete paired-load realization on [0,∞), extended constantly
to negative times before applying the continuity theorem. -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section

universe u
variable {h : ℝ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}

theorem clamped_variance (hh : 0 < h) (hg : IsGaussianProcess X P)
    (hz : ∀ t, (∫ ω, X t ω ∂P) = 0)
    (hc : ∀ s t, (∫ ω, X s ω * X t ω ∂P) = fractionalCov h (max s 0) (max t 0))
    (s t : ℝ) :
    Var[fun ω ↦ X s ω - X t ω; P] ≤ |s-t|^(2*h) := by
  have := hg.isProbabilityMeasure
  have he (u v : ℝ) : cov[X u,X v;P] = fractionalCov h (max u 0) (max v 0) := by
    simp only [covariance,hz,sub_zero,hc]
  have hv (u : ℝ) : Var[X u;P] = (max u 0)^(2*h) := by
    rw [← covariance_self (hg.aemeasurable u),he,fractionalCov,sub_self,abs_zero,
      Real.zero_rpow (by positivity)]
    ring
  rw [variance_fun_sub (hg.hasGaussianLaw_eval s).memLp_two
    (hg.hasGaussianLaw_eval t).memLp_two,hv,hv,he,fractionalCov]
  refine le_trans (le_of_eq ?_)
    (Real.rpow_le_rpow (abs_nonneg _) (abs_max_sub_max_le_abs s t 0) (by positivity : 0 ≤ 2*h))
  ring

theorem raw_exists (hh : 0 < h) (hh' : h < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ X : ℝ → Ω → ℝ, (∀ t, Measurable (X t)) ∧ IsGaussianProcess X P ∧
        (∀ t, (∫ ω, X t ω ∂P) = 0) ∧
        (∀ s t, (∫ ω, X s ω * X t ω ∂P) = fractionalCov h (max s 0) (max t 0)) ∧
        ∀ s t, Var[fun ω ↦ X s ω - X t ω; P] ≤ |s-t|^(2*h) := by
  obtain ⟨Ω,m,P,hP,B,hm,hg,hz,hc⟩ := KiwiLean.P4a.fbm_process hh hh'
  let X := B ∘ Real.toNNReal
  have hk (s t : ℝ) : (∫ ω, X s ω * X t ω ∂P) = fractionalCov h (max s 0) (max t 0) := by
    simpa only [X,Function.comp_apply,Real.coe_toNNReal',KiwiLean.P4a.fbmCov,fractionalCov] using hc s.toNNReal t.toNNReal
  have hX : IsGaussianProcess X P := hg.comp_right Real.toNNReal
  have h0 (t : ℝ) : (∫ ω, X t ω ∂P) = 0 := hz t.toNNReal
  exact ⟨Ω,m,P,hP,X,fun t ↦ hm t.toNNReal,hX,h0,hk,clamped_variance hh hX h0 hk⟩

theorem of_version [IsProbabilityMeasure P] (hg : IsGaussianProcess X P)
    (hz : ∀ t, (∫ ω, X t ω ∂P) = 0)
    (hc : ∀ s t, (∫ ω, X s ω * X t ω ∂P) = fractionalCov h (max s 0) (max t 0))
    {B : ℝ → Ω → ℝ} (hm : ∀ t, Measurable (B t))
    (hpath : ∀ ω, Continuous (fun t ↦ B t ω)) (heq : ∀ t, X t =ᵐ[P] B t) :
    Nonempty (FBM.{u} h) := by
  refine ⟨⟨Ω,P,B,hm,hpath,hg.congr heq,fun t ↦ ?_,fun s t hs ht ↦ ?_⟩⟩
  · exact (integral_congr_ae (heq t).symm).trans (hz t)
  · have hh := hc s t
    rw [max_eq_left hs,max_eq_left ht] at hh
    exact (integral_congr_ae ((heq s).mul (heq t)).symm).trans hh

#print axioms raw_exists
#print axioms of_version
end
end KiwiLean.P4b.FBM
