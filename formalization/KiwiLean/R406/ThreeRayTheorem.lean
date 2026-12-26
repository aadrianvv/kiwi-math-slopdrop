import KiwiLean.R406.VorosExceptional
import KiwiLean.R406.Necessity
import KiwiLean.R406.ThreeTranscendental

/-! Three rays for the zeros and one-points of an entire function. The equivalence includes existence, with rigidity and the functional equation at the isolated angle. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric
open scoped Topology


open Real

namespace ThreeRays

theorem attainable {a : ℝ} (ap : 0 < a) (al : a < π) :
    (∃ g, ThreeRays a g) ↔ a ≤ π/3 ∨ a = 2*π/5 := by
  constructor
  · rintro ⟨g,h⟩
    exact h.necessity ap al
  rintro (l|rfl)
  · exact Voros.acute_examples ap l
  exact Voros.exceptional_example

#print axioms attainable
#print axioms transcendental
#print axioms unique
#print axioms origin

end ThreeRays
end KiwiLean.R406
