import KiwiLean.R007.ActualGaussian
import KiwiLean.P4b.FBMContinuous
import Mathlib.Probability.Moments.Variance

/-! Cusp-smoothing is enough for the *actual* reference process to have a
continuous version on its own probability space, with no change in joint
laws with the two exterior white noises. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4a.Isonormal

theorem increment_control (s t:ℝ) : 2-2*covariance (t-s) ≤ |s-t|^2 := by
  let z:=|t-s|/2
  have pos : 0≤1+z:=by dsimp [z]; positivity
  have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) pos
  rw [abs_sub_comm s t]
  rw [covariance,show -|t-s|/2=-(|t-s|/2) by ring]
  change 2-2*((1+z)*exp (-z))≤|t-s|^2
  have he : |t-s|=2*z:=by dsimp [z];ring
  rw [he]
  nlinarith [sq_nonneg z]

variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} {X:ℝ→Ω→ℝ}

theorem continuous_version (hm:∀ t,Measurable (X t)) (hg:IsGaussianProcess X P)
    (hz:∀ t,(∫ω,X t ω ∂P)=0) (hc:∀ s t,(∫ω,X s ω*X t ω ∂P)=covariance (t-s)) :
    ∃ B:ℝ→Ω→ℝ,(∀t,Measurable (B t)) ∧ (∀ω,Continuous (fun t=>B t ω)) ∧ ∀t,X t=ᵐ[P] B t := by
  have := hg.isProbabilityMeasure
  have he (u v:ℝ) : cov[X u,X v;P]=covariance (v-u):=by
    simp only [ProbabilityTheory.covariance,hz,sub_zero,hc]
  have hv (u:ℝ) : Var[X u;P]=1:=by
    rw [←covariance_self (hg.aemeasurable u),he]
    simp [covariance]
  apply KiwiLean.P4b.fbm_continuous (h:=(1:ℝ)) zero_lt_one hm hg hz
  intro s t
  rw [variance_fun_sub (hg.hasGaussianLaw_eval s).memLp_two (hg.hasGaussianLaw_eval t).memLp_two,hv,hv,he]
  rw [mul_one,Real.rpow_two]
  linarith only [increment_control s t]

theorem continuous_white_field {J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law:∀ x,HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P) :
    ∃ B:ℝ→Ω→ℝ, (∀t,Measurable (B t)) ∧ (∀ω,Continuous (fun t=>B t ω)) ∧
      ∀t,⇑(J (load t))=ᵐ[P] B t :=
  continuous_version (fun _=>eval_meas J _) (eval_process law load) (fun _=>eval_mean law _)
    (fun s t=>(eval_inner J _ _).trans (load_inner s t))

#print axioms increment_control
#print axioms continuous_version
#print axioms continuous_white_field
end KiwiLean.R007.Gaussian
