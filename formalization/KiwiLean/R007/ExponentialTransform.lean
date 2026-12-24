import KiwiLean.R007.EndpointIsometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Real
/-! Exact transforms for the potential independent-clock coupling.
Paired exponential noise is Laplace rather than Gaussian. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

theorem unitExp_transform (a:ℂ) (ha:a.re<1) :
    (∫x:ℝ,Complex.exp (a*x) ∂unitExp)=(1-a)⁻¹ := by
  change (∫x:ℝ,Complex.exp (a*x) ∂volume.withDensity (gammaPDF 1 1))=_
  rw [integral_withDensity_eq_integral_toReal_smul (f:=gammaPDF 1 1)
    (measurable_gammaPDFReal 1 1).ennreal_ofReal (Eventually.of_forall fun x=>ENNReal.ofReal_lt_top)]
  have C : (fun x:ℝ=>(gammaPDF 1 1 x).toReal • Complex.exp (a*x)) =
      (Ici (0:ℝ)).indicator (fun x:ℝ=>Complex.exp ((a-1)*x)) := by
    funext x;by_cases hx:0≤x
    · have V : (gammaPDF 1 1 x).toReal=Real.exp (-x) := by rw [gammaPDF_of_nonneg hx];simp [(Real.exp_pos _).le]
      rw [indicator_of_mem (show x∈Ici (0:ℝ) from hx),V,Complex.real_smul,Complex.ofReal_exp,←Complex.exp_add]
      congr 1;push_cast;ring
    · rw [indicator_of_notMem (show x∉Ici (0:ℝ) from hx),gammaPDF_of_neg (lt_of_not_ge hx)]
      simp
  rw [C,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (show (a-1).re<0 by simpa using sub_neg.mpr ha)]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  rw [div_eq_mul_inv,show a-1=-(1-a) by ring,inv_neg];ring

theorem paired_exp_char (t:ℝ) : charFun ((unitExp.prod unitExp).map lap) t=(1+(t:ℂ)^2)⁻¹ := by
  rw [charFun_apply_real,integral_map measurable_lap.aemeasurable (by fun_prop)]
  have E:(fun z:ℝ×ℝ=>Complex.exp ((t:ℂ)*(lap z:ℂ)*Complex.I))=
      (fun z=>Complex.exp (((t:ℂ)*Complex.I)*z.1)*Complex.exp ((-((t:ℂ)*Complex.I))*z.2)) := by
    funext z;rw [←Complex.exp_add];congr 1;dsimp [lap];push_cast;ring
  rw [E,integral_prod_mul (fun x:ℝ=>Complex.exp (((t:ℂ)*Complex.I)*x)) (fun y:ℝ=>Complex.exp ((-((t:ℂ)*Complex.I))*y)),unitExp_transform _ (by simp),unitExp_transform _ (by simp),←mul_inv]
  congr 1;ring_nf;simp [Complex.I_sq]

#print axioms unitExp_transform
#print axioms paired_exp_char
end KiwiLean.R007.BlockFourier
