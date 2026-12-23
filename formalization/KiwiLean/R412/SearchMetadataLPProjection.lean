import KiwiLean.R412.SearchRawDeck

/-! The exact three LP fields of every prepared row's emitted program. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option quotPrecheck false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing
open Adaptive
namespace Diagram.Search.Shape.PreparedRow
open Markers Stretch.Cone.Run Stretch Spread
variable {X V E:Type} {h:ℕ} [Fintype X] [DecidableEq X] {H:Diagram V E} {b:Shape h}
  {g:Adj X} {xs:List X} {c:b.Clues X} {D:ℕ} (w:b.PreparedRow g xs c D)
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawWidth
theorem source_problem_projection (p:Placement H b) (s:b.Script) [Nonempty b.Cells] (o:X) (hx:∀x,x∈xs) :
    (w.toCode p s o hx).problem = w.printedMatrix b.standardPrint hx o := rfl
theorem source_order_projection (p:Placement H b) (s:b.Script) [Nonempty b.Cells] (o:X) (hx:∀x,x∈xs) :
    (w.toCode p s o hx).order = (w.listing b.standardPrint hx).visit := rfl
theorem source_bits_projection (p:Placement H b) (s:b.Script) [Nonempty b.Cells] (o:X) (hx:∀x,x∈xs) :
    (w.toCode p s o hx).bits = w.rawWidth := rfl
#print axioms source_problem_projection
#print axioms source_order_projection
#print axioms source_bits_projection
end Diagram.Search.Shape.PreparedRow
end KiwiLean.R412.Routing
