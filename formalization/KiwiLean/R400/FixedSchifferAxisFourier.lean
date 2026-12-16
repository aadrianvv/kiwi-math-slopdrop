import KiwiLean.R400.FixedSchifferFourierWeight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact first-axis Fourier multiplier by integration by parts

For the actual negative-frequency kernel on an interval, the
normalized first derivative contributes exactly i n. With zero
endpoint values, (1+(2π)⁻¹∂) therefore multiplies the Fourier moment
by (1+i n), the exact axis factor used in the ℓ²-to-ℓ¹ estimate.
-/

namespace KiwiLean.R400.FixedSchifferAxisFourier

open Complex Set
open FixedSchifferFourierWeight
open scoped Interval
noncomputable section

def twoPi : ℂ := ((2*Real.pi:ℝ):ℂ)

theorem twoPi_ne_zero : twoPi≠0 :=
  ofReal_ne_zero.2 (ne_of_gt (mul_pos (by norm_num) Real.pi_pos))

def axisRate (n : ℤ) : ℂ := -twoPi*I*(n:ℂ)

def axisKernel (n : ℤ) (x : ℝ) : ℂ := exp (axisRate n*(x:ℂ))

def axisMoment (n : ℤ) (a b : ℝ) (f : ℝ→ℂ) : ℂ :=
  ∫ x in a..b, axisKernel n x*f x

theorem continuous_axisKernel (n : ℤ) : Continuous (axisKernel n) := by
  unfold axisKernel
  fun_prop

theorem axisKernel_deriv (n : ℤ) (x : ℝ) :
    HasDerivAt (axisKernel n) (axisRate n*axisKernel n x) x := by
  have d : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h := (d.const_mul (axisRate n)).cexp
  change HasDerivAt (axisKernel n) (axisKernel n x*(axisRate n*1)) x at h
  rwa [mul_one,mul_comm] at h

theorem axisMoment_derivative {n : ℤ} {a b : ℝ} {f f' : ℝ→ℂ}
    (cf : Continuous f) (cd : Continuous f') (d : ∀ x, HasDerivAt f (f' x) x)
    (zeroA : f a=0) (zeroB : f b=0) :
    axisMoment n a b f' = -(axisRate n)*axisMoment n a b f := by
  have kernel' : Continuous (fun x => axisRate n*axisKernel n x) :=
    continuous_const.mul (continuous_axisKernel _)
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (continuous_axisKernel n).continuousOn cf.continuousOn (fun x _ => axisKernel_deriv n x)
    (fun x _ => d x) (kernel'.intervalIntegrable a b) (cd.intervalIntegrable a b)
  simp only [zeroA,zeroB,mul_zero,sub_self,zero_sub,mul_assoc,
    intervalIntegral.integral_const_mul] at ibp
  unfold axisMoment
  rwa [neg_mul]

theorem axisMoment_weighted {n : ℤ} {a b : ℝ} {f f' : ℝ→ℂ}
    (cf : Continuous f) (cd : Continuous f') (d : ∀ x, HasDerivAt f (f' x) x)
    (zeroA : f a=0) (zeroB : f b=0) :
    axisMoment n a b (fun x => f x+twoPi⁻¹*f' x) =
      axisWeight n*axisMoment n a b f := by
  have hf : Continuous (fun x : ℝ => axisKernel n x*f x) := (continuous_axisKernel n).mul cf
  have hd : Continuous (fun x : ℝ => twoPi⁻¹*(axisKernel n x*f' x)) :=
    continuous_const.mul ((continuous_axisKernel n).mul cd)
  have divRate : twoPi⁻¹*(-axisRate n)=I*(n:ℂ) := by
    unfold axisRate
    field_simp [twoPi_ne_zero]
  calc
    _ = axisMoment n a b f + twoPi⁻¹*axisMoment n a b f' := by
      unfold axisMoment
      have pointEq (x : ℝ) : axisKernel n x*(f x+twoPi⁻¹*f' x)=
          axisKernel n x*f x+twoPi⁻¹*(axisKernel n x*f' x) := by ring
      simp_rw [pointEq]
      rw [intervalIntegral.integral_add (hf.intervalIntegrable a b) (hd.intervalIntegrable a b),
        intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [axisMoment_derivative cf cd d zeroA zeroB,← mul_assoc,divRate,axisWeight,add_mul,one_mul]

end
end KiwiLean.R400.FixedSchifferAxisFourier
