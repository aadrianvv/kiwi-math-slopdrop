import KiwiLean.S0003.SurvivalBudget
import KiwiLean.S0003.Exponentiation

/-! A uniform relative estimate with the additive capacity exponent.
The comparison is at the exponent level, avoiding any lower bound
on the exponentially small target probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Rayleigh
open Real Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {t x p δ : ι → ℝ} {V g C : ℝ}

theorem budget_limit (hg : 0 < g) (ht : Tendsto t l atTop)
    (hx : Tendsto x l (𝓝 0)) (hp : Tendsto p l (𝓝 0)) (V C : ℝ) :
    Tendsto (fun i => budget V g C (x i) (t i) (p i)) l (𝓝 0) := by
  have B := (tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.const_mul_atTop (show 0 < g/2 by positivity))).const_mul (exp g)
  have L := (B.const_mul (C * √V)).add
    ((((hx.rexp.sub_const 1).mul_const (C * √V)).add
      (((hx.const_mul V).div_const g).sqrt.const_mul C)).add hp)
  simp only [mul_zero,Real.exp_zero,sub_self,zero_mul,zero_div,Real.sqrt_zero,add_zero] at L
  refine L.congr fun i => ?_
  simp only [budget,Function.comp_apply,sub_eq_add_neg,Real.exp_add]

def relativeBudget (V g C x t p δ : ℝ) :=
  budget V g C x t p * exp δ + (exp δ - 1)

theorem relative_budget_limit (hg : 0 < g) (ht : Tendsto t l atTop)
    (hx : Tendsto x l (𝓝 0)) (hp : Tendsto p l (𝓝 0)) (hδ : Tendsto δ l (𝓝 0)) (V C : ℝ) :
    Tendsto (fun i => relativeBudget V g C (x i) (t i) (p i) (δ i)) l (𝓝 0) := by
  have B := ((budget_limit hg ht hx hp V C).mul hδ.rexp).add (hδ.rexp.sub_const 1)
  rw [exp_zero,zero_mul,sub_self,add_zero] at B
  exact B

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Q : Form F} {K : Submodule ℝ F} {h : Ground Q K} {A : Flow h}
  {P : ℝ → ℝ} (O : Observation A P C)

include O in
theorem Observation.relative_cost {s y z b ε : ℝ} (ht : 1 ≤ s)
    (bound : bottom Q K ≤ y) (small : y ≤ Q.g/2) (hit : |P 1-1| ≤ z)
    (cost : |bottom Q K*s - b| ≤ ε) :
    |P s / exp (-b) - 1| ≤ relativeBudget Q.V Q.g C y s z ε := by
  have H := Polar.relative_exp_error (O.relative_survival ht bound small hit)
    (b := b) (y := 0) (δ := ε) (by rwa [sub_zero]) (le_refl _)
  rw [neg_zero,exp_zero] at H
  exact H

end KiwiLean.S0003.Rayleigh
