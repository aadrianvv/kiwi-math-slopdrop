import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! The Cauchy--Schwarz marked shortage costs only half the exponential
rate, uniformly in the test. The exposed m boxes cost exp(κm), independent
of scale, frequency and location. -/
noncomputable section
namespace KiwiLean.R404.Shape
theorem sqrt_reservoir_charge {b s B K h L η κ γ : ℝ} (m : ℕ)
    (b0 : 0≤B) (k0 : 0≤K) (h0 : 0≤h) (l0 : 0≤L)
    (g0 : 0≤γ) (gr : γ≤κ*η)
    (bad : b≤B*h*Real.exp (-(γ*L))) (mass : s≤K*h) :
    Real.sqrt b + Real.sqrt s*Real.exp (κ*(m:ℝ))*Real.exp (-(κ*(η*L))) ≤
      (Real.sqrt B+Real.sqrt K*Real.exp (κ*(m:ℝ)))*Real.sqrt h*Real.exp (-((γ/2)*L)) := by
  have bnd := Real.sqrt_le_sqrt bad
  rw [Real.sqrt_mul (mul_nonneg b0 h0),Real.sqrt_mul b0,←Real.exp_half,
    show -(γ*L)/2 = -((γ/2)*L) by ring] at bnd
  have sb := Real.sqrt_le_sqrt mass
  rw [Real.sqrt_mul k0] at sb
  have ex : Real.exp (-(κ*(η*L))) ≤ Real.exp (-((γ/2)*L)) := by
    apply Real.exp_le_exp.mpr
    rw [←mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_right ((by linarith only [g0] : γ/2≤γ).trans gr) l0)
  have pay := mul_le_mul (mul_le_mul_of_nonneg_right sb (Real.exp_pos (κ*(m:ℝ))).le) ex
    (Real.exp_pos _).le (by positivity)
  exact (add_le_add bnd pay).trans_eq (by ring)
#print axioms sqrt_reservoir_charge
end KiwiLean.R404.Shape
end
