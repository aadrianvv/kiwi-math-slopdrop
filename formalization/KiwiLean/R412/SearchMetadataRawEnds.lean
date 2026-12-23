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
theorem rawLeft_eq [Nonempty b.Cells] (p:Placement H b) (scr:b.Script) (o:X) (hx:∀x,x∈xs) (e:b.Cells):(.inr (b.ruledFrom e): b.Points (X:=X))=(w.toCode p scr o hx).scales.left e:=rfl
#print axioms rawLeft_eq
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
