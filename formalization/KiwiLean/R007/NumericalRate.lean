import KiwiLean.R007.RateSlepian
import KiwiLean.R007.Exponents
import KiwiLean.P4b.FBMExistence
import KiwiLean.P4b.QuarterBenchmark
import KiwiLean.P4b.SlowKernel

/-! # Explicit bounds on the partition exponents via integrated Brownian motion -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open Set MeasureTheory ProbabilityTheory Filter Real Gaussian
open scoped ENNReal NNReal Classical Topology

private theorem quarter_law :
    ∃ L : KiwiLean.P4b.LampertiLaw.{0} (1/2), KiwiLean.P4b.HasRate L.samples L.μ (1/4) := by
  obtain ⟨θ,hθ⟩ := KiwiLean.P4b.exists_stationary_rates KiwiLean.P4b.exists_lamperti
  have hh : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  obtain ⟨F⟩ := KiwiLean.P4b.exists_fbm _ hh
  rw [←hθ.quarter F]
  exact hθ _ hh

theorem numerical_rate {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {G : ℝ → Ω → ℝ} (h : CuspProcess P G) :
    1/(4*√3) ≤ persistenceRate P G ∧ persistenceRate P G ≤ 1/4 := by
  obtain ⟨_,θ,D,_,_,_,hu,_⟩ := exponents
  obtain ⟨hpos,he,ht,_⟩ := hu h
  have hr : KiwiLean.P4b.HasRate (fun w t => -G t w) P θ := by
    simpa only [KiwiLean.P4b.HasRate,KiwiLean.P4b.survival,survival,neg_nonpos] using
      (show (∀ᶠ t in atTop, 0 < survival P G t) ∧
        Tendsto (fun t => -log (survival P G t)/t) atTop (𝓝 θ) from
          ⟨Eventually.of_forall hpos,ht⟩)
  obtain ⟨L,hs⟩ := quarter_law
  have hn := h.negative
  have hc : ∀ᵐ w ∂P, Continuous (fun t => -G t w) := Eventually.of_forall hn.cont
  have hv (t u : ℝ) : cov[fun w => -G t w,fun w => -G t w; P] =
      cov[L.X u,L.X u; L.μ] := by
    rw [hn.cov,L.covariance,KiwiLean.P4b.half_formula]
    norm_num
  rw [←he]
  constructor
  · have hp : (0:ℝ) < 1/√3 := by positivity
    rw [show (1:ℝ)/(4*√3) = 1/√3*(1/4) by ring]
    apply rate_slepian hp hn.gauss hn.meas hn.mean hc L.gaussian L.measurable L.centered
      L.paths hr hs (fun t => hv t _)
    intro s t
    rw [hn.cov,L.covariance,KiwiLean.P4b.half_formula,←mul_sub,abs_mul,abs_of_pos hp,abs_sub_comm s t]
    exact (brownian_sandwich (abs_nonneg _)).2
  suffices 1*θ ≤ 1/4 by simpa using this
  apply rate_slepian zero_lt_one L.gaussian L.measurable L.centered L.paths hn.gauss hn.meas
    hn.mean hc hs hr (fun t => (hv _ t).symm)
  intro s t
  rw [L.covariance,KiwiLean.P4b.half_formula,hn.cov,one_mul,one_mul,abs_sub_comm s t]
  exact (brownian_sandwich (abs_nonneg _)).1

#print axioms numerical_rate
end KiwiLean.R007
