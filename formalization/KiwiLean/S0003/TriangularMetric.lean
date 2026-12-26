import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Block-triangular radial/tangential metric calculation. The radial
potential has derivative p and no tangential derivative. Under the
linear map (s,w) ↦ (a s + ⟪b,w⟫, c w), the transformed gradient
gets a tangential term whose squared energy is quadratic in b. -/
namespace KiwiLean.S0003
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radialGrad (a p : ℝ) : ℝ := p/a
def tangentialGrad (a c p : ℝ) (b : E) : E := (-(p/(a*c))) • b

theorem pulled_gradient_pairing (a c p : ℝ) (b w : E) (s : ℝ)
    (ha : a≠0) (hc : c≠0) :
    radialGrad a p * (a*s+⟪b,w⟫) +
      ⟪tangentialGrad a c p b,c • w⟫ = p*s := by
  unfold radialGrad tangentialGrad
  rw [real_inner_smul_left,real_inner_smul_right]
  field_simp [ha,hc]
  ring

theorem pulled_gradient_energy (a c p : ℝ) (b : E) (ha : a≠0) (hc : c≠0) :
    (radialGrad a p)^2 + ‖tangentialGrad a c p b‖^2 =
      (p/a)^2*(1+‖b‖^2/c^2) := by
  unfold radialGrad tangentialGrad
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq]
  field_simp [ha,hc]

theorem tangential_quadratic (a c p δ : ℝ) (g : E) (ha : a≠0) (hc : c≠0) :
    (radialGrad a p)^2+‖tangentialGrad a c p (δ • g)‖^2-(p/a)^2 =
      δ^2*((p/a)^2*‖g‖^2/c^2) := by
  rw [pulled_gradient_energy a c p (δ • g) ha hc,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  ring

#print axioms pulled_gradient_pairing
#print axioms pulled_gradient_energy
#print axioms tangential_quadratic
end
end KiwiLean.S0003
