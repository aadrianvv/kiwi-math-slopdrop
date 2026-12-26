import KiwiLean.R033.NoiseProcess
import KiwiLean.P4b.FBMContinuous
/-! Genuine continuous Gaussian process with the stationary Kac covariance;
the regularity is deduced from its actual covariance, not assumed as a
replacement for finite-dimensional Gaussianity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal ProbabilityTheory Topology
def ContinuousReference (G:ℝ→ℝ→ℝ):Prop :=
  ∃ (Ω:Type) (_:MeasurableSpace Ω) (μ:Measure Ω), IsProbabilityMeasure μ ∧
    ∃ Z:ℝ→Ω→ℝ,(∀t,Measurable (Z t)) ∧ (∀ω,Continuous (fun t=>Z t ω)) ∧ IsGaussianProcess Z μ ∧
      (∀t,(∫ω,Z t ω ∂μ)=0) ∧ (∀s t,cov[Z s,Z t;μ]=G s t)

theorem sech_increment (s t:ℝ):2*(1-stationary s t)≤|s-t|:=by
  let u:=(s-t)/2
  have C:cosh u ≤ exp |u|:=by
    rw [cosh_eq];linarith [(exp_le_exp.mpr (le_abs_self u)),(exp_le_exp.mpr (neg_le_abs u))]
  have E:exp (-|u|) ≤ stationary s t:=by
    rw [exp_neg];exact inv_anti₀ (cosh_pos u) C
  have H:=add_one_le_exp (-|u|)
  have T:|u|=|s-t|/2:=by simp [u,abs_div]
  linarith

theorem continuous_of_increment (G:ℝ→ℝ→ℝ) (Z:GaussianReference G)
    (bound:∀s t,G s s-2*G s t+G t t≤|s-t|) : ContinuousReference G := by
  obtain ⟨Ω,ms,μ,prob,X,m,g,mean,gram⟩:=Z
  let : IsProbabilityMeasure μ := prob
  have C (s t:ℝ):cov[X s,X t;μ]=G s t:=by simpa only [covariance,mean,sub_zero] using gram s t
  have V (t:ℝ) : Var[X t;μ]=G t t:=(covariance_self (m t).aemeasurable).symm.trans (C t t)
  have D (s t:ℝ):Var[fun ω=>X s ω-X t ω;μ]≤|s-t|^(2*(1/2:ℝ)):=by
    rw [variance_fun_sub (g.hasGaussianLaw_eval s).memLp_two (g.hasGaussianLaw_eval t).memLp_two,
      V,V,C,show 2*(1/2:ℝ)=1 by norm_num,rpow_one]
    exact bound s t
  obtain ⟨Y,meas,cont,ver⟩:=KiwiLean.P4b.fbm_continuous (by norm_num : (0:ℝ)<1/2) m g mean D
  have MY (i:ℝ): (∫ω,Y i ω ∂μ)=0 := (integral_congr_ae (ver i).symm).trans (mean i)
  refine ⟨Ω,ms,μ,prob,Y,meas,cont,g.congr ver,MY,?_⟩
  intro s t
  rw [covariance,MY,MY];simp only [sub_zero]
  exact (integral_congr_ae ((ver s).symm.mul (ver t).symm)).trans (gram s t)

theorem continuous_stationary_reference : ContinuousReference stationary := by
  apply continuous_of_increment _ stationary_reference
  intro s t;simpa only [show ∀z,stationary z z=1 from fun z=>by simp [stationary]] using
    (by linarith [sech_increment s t] : 1-2*stationary s t+1≤|s-t|)
#print axioms sech_increment
#print axioms continuous_stationary_reference
end KiwiLean.R033
