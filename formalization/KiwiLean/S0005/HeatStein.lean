import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! S0005. One-coordinate Gaussian integration by parts.
The integrability form of the whole-line identity avoids imposing
pointwise boundary data at infinity. -/
noncomputable section
namespace KiwiLean.S0005.Heat
open ProbabilityTheory MeasureTheory
set_option autoImplicit false

abbrev γ := gaussianReal 0 1
def density (x : ℝ) : ℂ := gaussianPDFReal 0 1 x

theorem density_deriv (x : ℝ) : HasDerivAt density (-(x:ℂ)*density x) x := by
  have r : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one,sub_zero,mul_one]
    convert (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul
      (Real.sqrt (2*Real.pi))⁻¹) using 1
    simp only [Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  simpa only [density,Complex.ofReal_mul,Complex.ofReal_neg] using! r.ofReal_comp

theorem density_integrable {f : ℝ → ℂ} (h : Integrable f γ) : Integrable (density*f) := by
  rw [γ,gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa only [toReal_gaussianPDF,Complex.real_smul] using! h

theorem stein {f g : ℝ → ℂ} (d : ∀ x, HasDerivAt f (g x) x)
    (hf : Integrable f γ) (hg : Integrable g γ)
    (hx : Integrable (fun x : ℝ => (x:ℂ)*f x) γ) :
    ∫ x : ℝ, (x:ℂ)*f x ∂γ = ∫ x, g x ∂γ := by
  have e : (fun x : ℝ => -(x:ℂ)*density x) * f =
      -(density * (fun x : ℝ => (x:ℂ)*f x)) := by
    funext x
    simp only [Pi.mul_apply,Pi.neg_apply]
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => density_deriv x) (fun x _ => d x)
    (density_integrable hg) (by rw [e]; exact (density_integrable hx).neg) (density_integrable hf)
  change (∫ x, (density*g) x) = -∫ x, ((fun x : ℝ => -(x:ℂ)*density x) * f) x at h
  rw [e] at h
  simp only [Pi.neg_apply,integral_neg,neg_neg] at h
  rw [γ,integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [Complex.real_smul]
  exact h.symm

#print axioms stein
end KiwiLean.S0005.Heat
