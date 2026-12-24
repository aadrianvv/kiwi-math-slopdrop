import KiwiLean.R007.CuspKernel
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! The kernel has the locally absolutely continuous regularity actually
needed at its nondifferentiable point. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real MeasureTheory Set

private theorem exp_diff {a b:ℝ} (ha:0≤a) (hab:a≤b) :
    exp (-a)-exp (-b)≤b-a := by
  have E : exp (-b)=exp (-a)*exp (-(b-a)) := by rw [←exp_add];congr 1;ring
  have S : exp (-a)≤1 := (exp_le_one_iff).2 (by linarith)
  have B : exp (-(b-a))≤1 := (exp_le_one_iff).2 (by linarith)
  have A:=add_one_le_exp (-(b-a))
  rw [E]
  nlinarith [mul_nonneg (sub_nonneg.mpr S) (sub_nonneg.mpr B)]

private theorem cusp_order {x y:ℝ} (h:|x|≤|y|) :
    |cusp x-cusp y|≤|x-y| := by
  have hs : (1:ℝ)≤sqrt 2 := by norm_num
  have R : exp (-|y|/2)≤exp (-|x|/2) := exp_le_exp.mpr (by linarith)
  have D0 : 0≤exp (-|x|/2)-exp (-|y|/2) := sub_nonneg.mpr R
  have D : exp (-|x|/2)-exp (-|y|/2)≤|y|/2-|x|/2 := by
    simpa only [neg_div] using exp_diff (a:=|x|/2) (b:=|y|/2) (by positivity) (by linarith)
  have l : |y|-|x|≤|x-y| := by simpa [abs_sub_comm y x] using abs_sub_abs_le_abs_sub y x
  rw [cusp,cusp,←sub_div,abs_of_nonneg (div_nonneg D0 (sqrt_nonneg _))]
  exact le_trans (div_le_self D0 hs) (by linarith [abs_nonneg (x-y)])

theorem cusp_lipschitz : LipschitzWith 1 cusp := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total |x| |y| with h|h
  · exact cusp_order h
  · simpa only [abs_sub_comm (cusp y),abs_sub_comm y x] using cusp_order h

theorem cusp_ac (a b:ℝ) : AbsolutelyContinuousOnInterval cusp a b :=
  cusp_lipschitz.lipschitzOnWith.absolutelyContinuousOnInterval

theorem cusp_derivative_decay : ∀ᵐx:ℝ, |cusp x|+|deriv cusp x| ≤ 2*exp (-|x|/2) := by
  filter_upwards [cusp_ae_derivative] with x hx
  rw [hx,abs_of_pos (cusp_pos x)]
  have hs : (1:ℝ)≤sqrt 2 := by norm_num
  have h : cusp x ≤ exp (-|x|/2) := div_le_self (exp_pos _).le hs
  linarith [cusp_pos x]

#print axioms cusp_lipschitz
#print axioms cusp_ac
#print axioms cusp_derivative_decay
end KiwiLean.R007.Gaussian
