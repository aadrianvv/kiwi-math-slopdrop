import KiwiLean.R007.ExponentialTransform
/-! The exact independent exponential-clock law of a Laplace contrast.
No stopped Brownian assumption is used; this is a scalar distribution
identity, not by itself a strong path approximation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter

def clockContrast (z:ℝ×ℝ) : ℝ := Real.sqrt (2*z.1)*z.2
@[fun_prop] theorem measurable_clockContrast : Measurable clockContrast := by unfold clockContrast;fun_prop

theorem clock_fiber (u t:ℝ) (hu:0≤u) :
    (∫ g:ℝ,phase (t*(Real.sqrt (2*u)*g)) ∂gaussianReal 0 1) =
      Complex.exp (-((t:ℂ)^2)*(u:ℂ)) := by
  let c:=Real.sqrt (2*u)
  have S : (c:ℂ)^2=2*(u:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0≤2*u by positivity)
  calc
    _ = charFun (gaussianReal 0 1) (t*c) := by
      rw [charFun_apply_real]
      apply integral_congr_ae
      apply ae_of_all;intro g
      unfold phase;push_cast;congr 1;dsimp [c];ring
    _ = _ := by
      rw [charFun_gaussianReal]
      congr 1
      push_cast
      simp only [mul_zero,zero_mul,zero_sub,one_mul,mul_pow]
      rw [S];ring

theorem clock_char (t:ℝ) :
    charFun ((unitExp.prod (gaussianReal 0 1)).map clockContrast) t=(1+(t:ℂ)^2)⁻¹ := by
  rw [charFun_apply_real,integral_map measurable_clockContrast.aemeasurable (by fun_prop)]
  let F(z:ℝ×ℝ):=phase (t*clockContrast z)
  have HE : (fun z:ℝ×ℝ=>Complex.exp ((t:ℂ)*(clockContrast z:ℂ)*Complex.I))=F := by
    funext z;simp [F,phase]
  rw [HE]
  have HI : Integrable F (unitExp.prod (gaussianReal 0 1)) :=
    (integrable_const (1:ℝ)).mono' (by dsimp [F,phase];fun_prop)
      (ae_of_all _ fun z=>by dsimp [F];simp)
  rw [integral_prod F HI]
  calc
    _ = ∫u:ℝ,Complex.exp (-((t:ℂ)^2)*(u:ℂ)) ∂unitExp := integral_congr_ae
      (unitExp_nonnegative.mono fun u hu=>clock_fiber u t hu)
    _ = _ := by
      have ha:(-((t:ℂ)^2)).re<1 := by
        rw [←Complex.ofReal_pow,←Complex.ofReal_neg,Complex.ofReal_re];nlinarith [sq_nonneg t]
      rw [unitExp_transform _ ha];simp

theorem laplace_gaussian_clock_law :
    (unitExp.prod (gaussianReal 0 1)).map clockContrast = (unitExp.prod unitExp).map lap := by
  apply Measure.ext_of_charFun
  funext t;rw [clock_char,paired_exp_char]

#print axioms laplace_gaussian_clock_law
end KiwiLean.R007.BlockFourier
