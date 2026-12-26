import KiwiLean.R406.ThreeRays
import Mathlib.Algebra.Polynomial.Roots

/-! Any solution of the ray problem is automatically transcendental. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace ThreeRays
variable {a : ℝ} {g : ℂ → ℂ}

theorem transcendental (h : ThreeRays a g) :
    ¬ ∃ p : Polynomial ℂ, ∀ z, g z = p.eval z := by
  rintro ⟨p,hp⟩
  have E : p = 0 := p.eq_zero_of_infinite_isRoot (h.many.mono (fun z hz =>
    (hp z).symm.trans hz))
  obtain ⟨z,hz⟩ := h.ones.nonempty
  change g z = 1 at hz
  rw [hp,E,Polynomial.eval_zero] at hz
  exact zero_ne_one hz

#print axioms transcendental
end ThreeRays
end KiwiLean.R406
