import KiwiLean.R033.NoiseGram
import KiwiLean.P4a.IsonormalProcess
/-! Genuine finite and untruncated Gaussian reference fields, realized by
integrating the prescribed deterministic Kac pulse against isonormal noise.
Both the physical cut-off and its two discarded covariance tails are explicit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace
def GaussianReference (G:ℝ→ℝ→ℝ):Prop :=
  ∃ (Ω:Type) (_:MeasurableSpace Ω) (μ:Measure Ω), IsProbabilityMeasure μ ∧
    ∃ Z:ℝ→Ω→ℝ,(∀t,Measurable (Z t)) ∧ IsGaussianProcess Z μ ∧
      (∀t,(∫ω,Z t ω ∂μ)=0) ∧ (∀s t,(∫ω,Z s ω*Z t ω ∂μ)=G s t)

theorem realize_noise (ν:Measure ℝ) (L:∀t,MemLp (pulse t) 2 ν) :
    GaussianReference (fun s t=>∫y,pulse s y*pulse t y ∂ν) := by
  let v (t:ℝ):Lp ℝ 2 ν := (L t).toLp (pulse t)
  obtain ⟨Ω,ms,μ,prob,Z,meas,gauss,mean,gram⟩:=KiwiLean.P4a.Isonormal.exists_gaussian_family v
  refine ⟨Ω,ms,μ,prob,Z,meas,gauss,mean,?_⟩
  intro s t
  rw [gram,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(L s).coeFn_toLp,(L t).coeFn_toLp] with y hs ht
  change inner ℝ (((L s).toLp _) y) (((L t).toLp _) y) = _
  rw [hs,ht,Real.inner_apply]

private theorem pulse_cont (t:ℝ):Continuous (pulse t):=by unfold pulse;fun_prop

theorem stationary_reference : GaussianReference stationary := by
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  have L (t:ℝ):MemLp (pulse t) 2 ν := by
    apply (memLp_two_iff_integrable_sq (pulse_cont t).aestronglyMeasurable).2
    simpa only [sq,ν,IntegrableOn] using pulses_integrable t t 0
  simpa only [ν,full_pulse_gram] using realize_noise ν L

theorem window_reference (a b:ℝ) (ab:a≤b) :
    GaussianReference (fun s t=>stationary s t*(exp (-(decay s t)*a)-exp (-(decay s t)*b))) := by
  let ν:Measure ℝ:=volume.restrict (Ioc a b)
  have L (t:ℝ):MemLp (pulse t) 2 ν := by
    apply (memLp_two_iff_integrable_sq (pulse_cont t).aestronglyMeasurable).2
    simpa only [sq,ν,IntegrableOn] using (pulses_integrable t t a).mono_set (show Ioc a b⊆Ioi a from fun _ h=>h.1)
  have H (s t:ℝ):(∫y,pulse s y*pulse t y ∂ν)=_ :=
    (intervalIntegral.integral_of_le ab).symm.trans (window_gram s t a b)
  simpa only [H] using realize_noise ν L
#print axioms stationary_reference
#print axioms window_reference
end KiwiLean.R033
