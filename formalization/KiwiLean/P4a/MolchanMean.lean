import KiwiLean.P4b.FBMProcess

/-! The one-point positive part already forces a strictly positive
expectation for the unit-time running maximum. -/
namespace KiwiLean.P4a.Molchan
open MeasureTheory ProbabilityTheory Filter KiwiLean.P4b

theorem mean_nonzero {h : ℝ} (F : FBM h) (hh : 0 < h) :
    0 < ∫ ω, max 0 (F.B 1 ω) ∂F.μ := by
  let f := F.B 1
  let g (ω : F.Ω) := max 0 (f ω)
  have hf : Integrable f F.μ := (F.gaussian.hasGaussianLaw_eval 1).integrable
  have hg : Integrable g F.μ := (integrable_const (0:ℝ)).sup hf
  have h₀ : 0 ≤ g := fun _ ↦ le_max_left _ _
  refine lt_of_le_of_ne (integral_nonneg h₀) ?_
  intro he
  have he₁ : g =ᵐ[F.μ] 0 := (integral_eq_zero_iff_of_nonneg h₀ hg).mp he.symm
  have he₂ : f =ᵐ[F.μ] g :=
    (integral_eq_iff_of_ae_le hf hg (Eventually.of_forall fun _ ↦ le_max_right _ _)).mp
      ((F.centered 1).trans he)
  have hz := he₂.trans he₁
  have hz' : (∫ ω, F.B 1 ω * F.B 1 ω ∂F.μ) = 0 := by
    simpa only [f,Pi.mul_apply,Pi.zero_apply,mul_zero,integral_zero] using integral_congr_ae (hz.mul hz)
  rw [F.second _ _ zero_le_one zero_le_one,fractionalCov,sub_self,abs_zero,
    Real.zero_rpow (by positivity)] at hz'
  norm_num at hz'

#print axioms mean_nonzero
end KiwiLean.P4a.Molchan
