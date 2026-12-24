module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian tests for interval probabilities

Testing against a Gaussian at arbitrary positive scale only needs the
standard normal characteristic function. No inversion of the walk's
density is required. -/

@[expose] public section
namespace KiwiLean.P5a.Tiny
open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology ComplexConjugate

set_option maxHeartbeats 1000000
noncomputable section

def Z : ℝ := √(2*π)

theorem Z_pos : 0 < Z := by unfold Z; positivity

def bell (x : ℝ) : ℝ := exp (-x^2/2)

def wave (t x : ℝ) : ℂ := Complex.exp (↑(t*x) * Complex.I)

def heat (μ : Measure ℝ) (h z : ℝ) : ℝ := ∫ x, bell ((x-z)/h) ∂μ

theorem bell_pos (x : ℝ) : 0 < bell x := exp_pos _

theorem bell_le (x : ℝ) : bell x ≤ 1 :=
  exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])

@[fun_prop] theorem continuous_bell : Continuous bell := by unfold bell; fun_prop

theorem norm_wave (t x : ℝ) : ‖wave t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_add (t x y : ℝ) : wave t (x+y) = wave t x * wave t y := by
  simp only [wave,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem char_wave (μ : Measure ℝ) (t : ℝ) :
    charFun μ t = ∫ x, wave t x ∂μ := by
  rw [charFun_apply_real]
  simp only [wave,Complex.ofReal_mul]

theorem bell_int {h : ℝ} (hh : 0 < h) : Integrable (fun t : ℝ => bell (h*t)) := by
  have he : (fun t : ℝ => bell (h*t)) = (fun t : ℝ => exp (-(h^2/2)*t^2)) := by
    funext t
    unfold bell
    congr 1
    ring
  rw [he]
  exact integrable_exp_neg_mul_sq (by positivity)

theorem bell_fourier (x : ℝ) :
    (∫ t : ℝ, (bell t : ℂ)*wave t x) = (Z:ℂ)*bell x := by
  have h : charFun (gaussianReal 0 1) x = (bell x:ℂ) := by
    rw [charFun_gaussianReal,bell,Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  rw [charFun_apply_real,integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  have he (t : ℝ) : gaussianPDFReal 0 1 t • Complex.exp ((x:ℂ)*t*Complex.I) =
      (Z:ℂ)⁻¹*((bell t:ℂ)*wave t x) := by
    rw [Complex.real_smul]
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Z,bell,wave,
      Complex.ofReal_mul,Complex.ofReal_inv]
    rw [mul_comm (t:ℂ) (x:ℂ)]
    ring
  simp_rw [he] at h
  rw [integral_const_mul] at h
  have hz : (Z:ℂ) ≠ 0 := by exact_mod_cast Z_pos.ne'
  rw [← h,mul_inv_cancel_left₀ hz]

theorem scaled_fourier {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (∫ t : ℝ, (bell (h*t):ℂ)*wave t x) = ((Z/h:ℝ):ℂ)*bell (x/h) := by
  have he (t : ℝ) : wave t x = wave (h*t) (x/h) := by
    unfold wave
    rw [show h*t*(x/h) = t*x by field_simp]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left (fun t => (bell t:ℂ)*wave t (x/h)) h,
    bell_fourier,abs_of_pos (inv_pos.mpr hh),Complex.real_smul]
  push_cast
  ring

theorem heat_fourier (μ : Measure ℝ) [IsProbabilityMeasure μ] {h : ℝ} (hh : 0 < h) (z : ℝ) :
    (∫ t : ℝ, (bell (h*t):ℂ) * (wave t (-z) * charFun μ t)) = ((Z/h:ℝ):ℂ)*heat μ h z := by
  let f (t x : ℝ) := (bell (h*t):ℂ)*wave t (x-z)
  have hi : Integrable (Function.uncurry f) (volume.prod μ) := by
    refine ((bell_int hh).comp_fst μ).mono' ?_ (ae_of_all _ ?_)
    · unfold f Function.uncurry wave bell
      fun_prop
    · intro p
      simp only [Function.uncurry,f,norm_mul,norm_wave,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (bell_pos _)]
      exact le_rfl
  have hleft (t : ℝ) : (bell (h*t):ℂ) * (wave t (-z) * charFun μ t) = ∫ x, f t x ∂μ := by
    rw [char_wave,← integral_const_mul,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [f,sub_eq_neg_add,wave_add])
  simp_rw [hleft]
  rw [integral_integral_swap hi]
  have hright (x : ℝ) : (∫ t, f t x) = ((Z/h:ℝ):ℂ)*bell ((x-z)/h) :=
    scaled_fourier hh _
  simp_rw [hright]
  rw [integral_const_mul,integral_complex_ofReal]
  rfl

end
end KiwiLean.P5a.Tiny
