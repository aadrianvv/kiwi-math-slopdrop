import KiwiLean.R412.SearchMetadataRawFeed
import KiwiLean.R412.SearchMetadataRawEnds
import KiwiLean.R412.SearchMetadataRawRight
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option smartUnfolding false
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Stretch Spread
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt
variable {X V E:Type} [Fintype X] [DecidableEq X] {H:Diagram V E} {h D:ℕ} {b:Shape h}
  {g:Adj X} {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
theorem rawRail_original [Nonempty b.Cells] (p:Placement H b) (scr:b.Script) (o:X) (hx:∀x,x∈xs)
    (e:b.Cells) (x:b.Points (X:=X)) (j:Fin (b.rowSteps g c D w.tag e+1)):
    let C:=w.toCode p scr o hx
    w.feed e x=C.chart.raw e x ∧ b.rowSteps g c D w.tag e=C.n e ∧
    w.rowMark ⟨e,j⟩=C.scales.site e j ∧
    w.rowMark ⟨e,Fin.last (b.rowSteps g c D w.tag e)⟩=C.scales.right e ∧
    (.inr (b.ruledFrom e): b.Points (X:=X))=C.scales.left e := ⟨w.rawFeed_eq p scr o hx e x,w.rawRank_eq p scr o hx e,w.rawSite_eq p scr o hx e j,
      w.rawRight_eq p scr o hx e,w.rawLeft_eq p scr o hx e⟩
#print axioms rawRail_original
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
