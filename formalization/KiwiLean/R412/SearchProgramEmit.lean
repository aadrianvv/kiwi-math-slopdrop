import KiwiLean.R412.SearchRawDeck

/-! No true returned Code is picked abstractly: the single public program
actually returns the indicated record on this input key. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 85000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Stretch.Cone.Run
variable {X V E : Type} {H : Diagram V E} [Fintype X] [DecidableEq X] {h : ℕ}
  (g : Adj X) (o : X) (xs : List X) (hx : ∀x,x∈xs) (i : Input h X)
  [Nonempty i.1.2.1.Cells]
  (p : Placement H i.1.2.1) (w : i.1.2.1.PreparedRow g xs i.1.2.2 i.1.1.val)

theorem emits_on_input (p₁ : placementBook H i.1.2.1=some p)
    (w₁ : i.1.2.1.prepareRow g xs i.1.2.2 i.1.1.val=some w) :
    program g o xs hx i=some (w.toCode p i.2 o hx) := by
  simp [program,p₁,w₁,show Nonempty i.1.2.1.Cells from inferInstance]

#print axioms emits_on_input
end KiwiLean.R412.Routing.Diagram.Search
