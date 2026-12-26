import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The third derivative of the reflection identity determines the variance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Gumbel
open Filter Real
open scoped Topology

lemma second_product {f : ℝ → ℝ} (h : ContDiffAt ℝ 2 f 0) (h0 : f 0 = 1) :
    iteratedDeriv 2 ((fun x => f (-x)) * f) 0 =
      2 * iteratedDeriv 2 f 0 - 2 * (iteratedDeriv 1 f 0)^2 := by
  have hn : ContDiffAt ℝ 2 (fun x => f (-x)) 0 := by
    exact (show ContDiffAt ℝ 2 f (-(0:ℝ)) by simpa).comp 0 contDiffAt_id.neg
  rw [iteratedDeriv_mul (n := 2) hn h]
  norm_num [Finset.sum_range_succ, iteratedDeriv_comp_neg, h0, Nat.choose]
  ring

lemma sine_product {g : ℝ → ℝ} (h : ContDiffAt ℝ 3 g 0) (h0 : g 0 = 1)
    (idn : (fun x => sin (π*x)) * g =ᶠ[𝓝 (0:ℝ)] fun x => π*x) :
    iteratedDeriv 2 g 0 = π^2/3 := by
  have e := idn.iteratedDeriv_eq 3
  have hs : ContDiffAt ℝ 3 (fun x : ℝ => sin (π*x)) 0 := by fun_prop
  have r : iteratedDeriv 3 (fun x : ℝ => π*x) 0 = 0 := by
    change iteratedDeriv 3 (fun x : ℝ => π * id x) 0 = _
    rw [iteratedDeriv_const_mul_field]
    norm_num [iteratedDeriv_id]
  have e3 : iteratedDeriv 3 Real.sin = (-1:ℝ→ℝ) * Real.cos := by
    simp
  have e2 : iteratedDeriv 2 Real.sin = (-1:ℝ→ℝ) * Real.sin := by
    simpa using Real.iteratedDeriv_even_sin 1
  rw [r,iteratedDeriv_mul (n := 3) hs h] at e
  norm_num [Finset.sum_range_succ, iteratedDeriv_comp_const_mul Real.contDiff_sin,
    e3,e2,Real.deriv_sin,h0,Nat.choose] at e
  apply mul_left_cancel₀ Real.pi_ne_zero
  linarith

end KiwiLean.S0003.Gumbel
