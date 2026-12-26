import KiwiLean.R033.HyperbolicGram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! An elementary bracket of the stationary Kac kernel by the integrated
Brownian Lamperti kernel at unit and half speed. The proof reduces to
two nonnegative factorizations on the unit interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Real
def integratedBrownianCov (u:ℝ):ℝ:=(3*exp (-(u/2))-(exp (-(u/2)))^3)/2
theorem sech_brownian_sandwich (s t:ℝ):
    integratedBrownianCov |s-t| ≤ stationary s t ∧
    stationary s t ≤ integratedBrownianCov (|s-t|/2):=by
  let u:=|s-t|
  let x:=exp (-(u/4))
  have hu:0 ≤ u:=abs_nonneg _
  have hx:0<x:=exp_pos _
  have x1:x ≤ 1:=exp_le_one_iff.mpr (show -(u/4) ≤ 0 by linarith only [hu])
  have E:exp (-(u/2))=x^2:=by
    dsimp only [x];rw [←exp_nat_mul];congr 1; push_cast; ring
  have E':exp (u/2)=(x^2)⁻¹:=by rw [←E,←exp_neg,neg_neg]
  have W:stationary s t=2*x^2/(1+x^4):=by
    change (cosh ((s-t)/2))⁻¹=_
    rw [←Real.cosh_abs ((s-t)/2),abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    change (cosh (u/2))⁻¹=_
    rw [Real.cosh_eq,E,E']
    field_simp [hx.ne',show (1+x^4)≠0 by positivity]
  rw [W]
  change integratedBrownianCov u ≤ _ ∧ _ ≤ integratedBrownianCov (u/2)
  rw [integratedBrownianCov,integratedBrownianCov,E,show -(u/2/2)= -(u/4) by ring]
  change (3*x^2-(x^2)^3)/2 ≤ 2*x^2/(1+x^4) ∧ 2*x^2/(1+x^4) ≤ (3*x-x^3)/2
  have den:0<1+x^4:=by positivity
  constructor
  · apply (le_div_iff₀ den).2
    nlinarith only [mul_nonneg (sq_nonneg x) (sq_nonneg (1-x^4))]
  · have P:0 ≤ 3+2*x-2*x^3-x^4:=by
      linarith only [hx.le,show x^3 ≤ 1 from pow_le_one₀ hx.le x1,show x^4 ≤ 1 from pow_le_one₀ hx.le x1]
    apply (div_le_iff₀ den).2
    nlinarith only [mul_nonneg (mul_nonneg hx.le (sq_nonneg (x-1))) P]
#print axioms sech_brownian_sandwich
end KiwiLean.R033
