import KiwiLean.R412.SearchRawDeck
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Stretch Spread
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt Shape.PreparedRow.rawWidth
set_option smartUnfolding false
set_option maxHeartbeats 95000
variable {X V E:Type} [Fintype X] [DecidableEq X] {H:Diagram V E} {h D:ℕ} {b:Shape h}
  {g:Adj X} {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
theorem rawSite_eq [Nonempty b.Cells] (p:Placement H b) (scr:b.Script) (o:X) (hx:∀x,x∈xs) (e:b.Cells) (j:Fin (b.rowSteps g c D w.tag e+1)):w.rowMark ⟨e,j⟩=(w.toCode p scr o hx).scales.site e j:=rfl
#print axioms rawSite_eq
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
