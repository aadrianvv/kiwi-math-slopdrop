import KiwiLean.R406.SchottkyCentral
import KiwiLean.R406.FactorFromOrder
import KiwiLean.R406.OrderTransfer
import KiwiLean.R406.SchottkyFinite

/-! The open-gap classification and rigidity from the original ray conditions alone. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology


/-- The two value sets are infinite and carried by the three prescribed rays. -/
structure ThreeRays (a : ℝ) (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t
  many : Set.Infinite {z | g z = 0}
  pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t)
  ones : Set.Infinite {z | g z = 1}

namespace ThreeRays
variable {a : ℝ} {g f : ℂ → ℂ}

theorem exceptional (h : ThreeRays a g) (p : OpenGap a) :
    a = α ∧ PositivePentagon g := by
  have fin := Schottky.finite_order p.pos (by linarith [p.hi,Real.pi_pos]) h.entire h.axis h.pair
  have ord := order_of_central h.entire h.axis h.pair p fin
    (Schottky.central p h.entire h.axis h.pair)
  exact exceptional_of_order p h.entire h.axis h.many h.pair h.ones ord

theorem at_pentagon (h : ThreeRays α g) : PositivePentagon g :=
  (h.exceptional ⟨by unfold α;linarith [Real.pi_pos],by unfold α;linarith [Real.pi_pos]⟩).2

theorem unique (h : ThreeRays α g) (k : ThreeRays α f) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, g (c * z) = f z :=
  h.at_pentagon.unique k.at_pentagon

theorem origin (h : ThreeRays α g) :
    g 0 ≠ 0 ∧ g 0 ≠ 1 ∧ g 0 = ↑(-(1+Real.sqrt 5)/2 : ℝ) ∧ Pentagon g := by
  obtain ⟨_,_,_,e⟩ := h.at_pentagon.product
  have E := h.at_pentagon.equation
  refine ⟨E.nonzero,fun q => ?_,e,E⟩
  have b := E 0
  simp [q] at b

#print axioms exceptional
#print axioms unique
#print axioms origin
end ThreeRays
end KiwiLean.R406
