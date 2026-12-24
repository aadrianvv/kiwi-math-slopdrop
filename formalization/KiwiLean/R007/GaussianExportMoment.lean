import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! A uniform square moment for polynomial weights of TWO Gaussian
boundary exports, allowing completely arbitrary dependence between them. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped NNReal ENNReal
private theorem exp_abs_two (s x y:ℝ) (hs:0≤s) :
    exp (s*(|x|+|y|))≤exp ((2*s)*x)+exp (-(2*s)*x)+exp ((2*s)*y)+exp (-(2*s)*y) := by
  have one (a:ℝ):exp ((2*s)*|a|)≤exp ((2*s)*a)+exp (-(2*s)*a) := by
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha];exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos ha,show (2*s)* -a= -(2*s)*a by ring];exact le_add_of_nonneg_left (exp_pos _).le
  rcases le_total |x| |y| with xy|yx
  · have E:exp (s*(|x|+|y|))≤exp ((2*s)*|y|):=exp_le_exp.mpr (by nlinarith only [mul_nonneg hs (sub_nonneg.mpr xy)])
    linarith only [E,one y,(exp_pos ((2*s)*x)),(exp_pos (-(2*s)*x))]
  · have E:exp (s*(|x|+|y|))≤exp ((2*s)*|x|):=exp_le_exp.mpr (by nlinarith only [mul_nonneg hs (sub_nonneg.mpr yx)])
    linarith only [E,one x,(exp_pos ((2*s)*y)),(exp_pos (-(2*s)*y))]
theorem packet_weight_scalar (α A x y:ℝ) (ap:0≤α) (aa:0≤A) :
    ((1+A*(2+|x|+|y|))^α)^2 ≤ exp (2*α*(1+2*A))*
       (exp ((4*α*A)*x)+exp (-(4*α*A)*x)+exp ((4*α*A)*y)+exp (-(4*α*A)*y)) := by
  let v:=1+A*(2+|x|+|y|)
  have vp:0<v:=by dsimp [v];positivity
  have L:log v≤v:= (log_le_sub_one_of_pos vp).trans (sub_le_self _ (by norm_num))
  change (v^α)^2≤_
  rw [rpow_def_of_pos vp,pow_two,←exp_add]
  have E:exp (log v*α+log v*α)≤exp (2*α*(1+2*A)+(2*α*A)*(|x|+|y|)):=by
    apply exp_le_exp.mpr
    have H:=mul_le_mul_of_nonneg_right L ap
    dsimp [v] at H;nlinarith only [H]
  rw [exp_add (2*α*(1+2*A)) ((2*α*A)*(|x|+|y|))] at E
  have M:=exp_abs_two (2*α*A) x y (by positivity)
  rw [show 2*(2*α*A)=4*α*A by ring] at M
  exact E.trans (mul_le_mul_of_nonneg_left M (exp_pos _).le)

theorem gaussian_export_mgf {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω}
    {X:Ω→ℝ} {v:ℝ≥0} (law:HasLaw X (gaussianReal 0 v) P) (hv:(v:ℝ)≤1/2) (s:ℝ):
    (∫⁻x,ENNReal.ofReal (exp (s*X x)) ∂P) ≤ ENNReal.ofReal (exp (s^2/4)) := by
  have I:Integrable (fun x=>exp (s*X x)) P:=law.integrable_comp (integrable_exp_mul_gaussianReal s)
  rw [←ofReal_integral_eq_lintegral_ofReal I (Eventually.of_forall (fun _=>(exp_pos _).le))]
  apply ENNReal.ofReal_le_ofReal
  change mgf X P s ≤ _
  rw [mgf_gaussianReal law,zero_mul,zero_add]
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg s)]
#print axioms packet_weight_scalar
#print axioms gaussian_export_mgf
end KiwiLean.R007.Gaussian
