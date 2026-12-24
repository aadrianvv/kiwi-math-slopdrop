import OAI.RepresentationTheory.Saxl.Main
import KiwiLean.S0047.CyclicOrthogonality

/-! The exact ordinary cyclic input yields at least one actual flip sign for every
staircase and every target; double cyclic support needs extra information. -/
namespace KiwiLean.S0047
open OAI.Saxl
theorem every_staircase_cyclic_some_sign (m : ℕ) (hm : 1 ≤ m) {μ : YoungDiagram}
    (t : Tableau (staircase m).card μ) : HasSignedCyclic t true ∨ HasSignedCyclic t false := by
  obtain ⟨f,hf⟩ := full_cyclic_support m hm μ t
  exact either_signed_cyclic t f hf
#print axioms OAI.Saxl.cyclic_saxl_conjecture
#print axioms every_staircase_cyclic_some_sign
end KiwiLean.S0047
