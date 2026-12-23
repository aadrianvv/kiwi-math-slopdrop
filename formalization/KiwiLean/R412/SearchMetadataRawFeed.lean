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
theorem rawFeed_eq [Nonempty b.Cells] (p:Placement H b) (scr:b.Script) (o:X) (hx:∀x,x∈xs) (e:b.Cells) (x:b.Points (X:=X)):w.feed e x=(w.toCode p scr o hx).chart.raw e x:=rfl
theorem rawRank_eq [Nonempty b.Cells] (p:Placement H b) (scr:b.Script) (o:X) (hx:∀x,x∈xs) (e:b.Cells):b.rowSteps g c D w.tag e=(w.toCode p scr o hx).n e:=rfl
#print axioms rawFeed_eq
#print axioms rawRank_eq
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
