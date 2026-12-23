import KiwiLean.R412.SearchMetadataRawSite
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Stretch Spread
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt Shape.PreparedRow.rawWidth
set_option smartUnfolding false
set_option maxHeartbeats 95000
variable {X V E:Type} [Fintype X] [DecidableEq X] {H:Diagram V E} {h D:ℕ} {b:Shape h}
  {g:Adj X} {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
theorem rawRight_eq [Nonempty b.Cells] (p:Placement H b) (scr:b.Script) (o:X) (hx:∀x,x∈xs) (e:b.Cells): (b.rowRuler g xs c D w.tag e).sites (Fin.last _)=(w.toCode p scr o hx).scales.right e:=w.rawSite_eq p scr o hx e (Fin.last _)
#print axioms rawRight_eq
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
