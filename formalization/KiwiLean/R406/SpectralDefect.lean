import KiwiLean.R406.SpectralDefectDivide
import KiwiLean.R406.SpectralModulus

/-! Factorization of the pentagon defect. The entire multiplier is of
minimal exponential type and transforms by a nontrivial character of
the fifth roots of unity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData
variable {f C : ℂ → ℂ} (S : SpectralData α (π/5) f C)
include S

lemma defect_rotate {U : ℂ → ℂ} (du : Differentiable ℂ U)
    (e : ∀ z, defect C z = U z * (f (rot (2*α)*z) * f (rot (-(2*α))*z))) :
    ∀ z, U (rot α*z) = -rot (π/5) * U z := by
  have d : Differentiable ℂ (fun z => U (rot α*z)) := du.comp (differentiable_id.const_mul _)
  have l : Differentiable ℂ (fun z => -rot (π/5) * U z) := du.const_mul _
  have E : (fun z => U (rot α*z)) = (fun z => -rot (π/5) * U z) := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0)
      (d.differentiableOn.analyticOnNhd isOpen_univ) (l.differentiableOn.analyticOnNhd isOpen_univ)
    have K (a : ℝ) : ∀ᶠ z in 𝓝 (0:ℂ), f (rot a*z) ≠ 0 :=
      (S.entire.continuous.comp (continuous_id.const_mul (rot a))).continuousAt.eventually_ne
        (by simp [S.origin])
    filter_upwards [K (2*α),K (-(2*α)),K (-α)] with z hz p q
    have H := S.defect_step z
    rw [e,e,←mul_assoc (rot (2*α)),←mul_assoc (rot (-(2*α))),←rot_add,←rot_add (-(2*α)),
      show 2*α+α=3*α by ring,third,show -(2*α)+α = -α by ring] at H
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hz p) q)
    linear_combination H
  exact fun z => congrFun E z

theorem entire_defect :
    ∃ U : ℂ → ℂ, Differentiable ℂ U ∧
      (∀ z, defect C z = U z * (f (rot (2*α)*z) * f (rot (-(2*α))*z))) ∧
      (∀ z, U (rot α*z) = -rot (π/5) * U z) ∧
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ z, ‖U z‖ ≤ exp (M + ε*‖z‖)) := by
  obtain ⟨U,du,e⟩ := S.defect_divide
  refine ⟨U,du,e,S.defect_rotate du e,?_⟩
  let P z := f (rot (2*α)*z) * f (rot (-(2*α))*z)
  have dp : Differentiable ℂ P := (S.entire.comp (differentiable_id.const_mul _)).mul
    (S.entire.comp (differentiable_id.const_mul _))
  have b := Small.of_minimal S.growth
  have c := Small.of_minimal S.minimal
  apply Small.quotient du dp (by simp [P,S.origin]) _ ((b.turn _).mul (b.turn _))
  rw [show (fun z => U z * P z) = defect C from (funext e).symm]
  exact (((c.turn _).mul (c.turn _)).sub Small.one).sub c

#print axioms entire_defect
end SpectralData
end KiwiLean.R406
