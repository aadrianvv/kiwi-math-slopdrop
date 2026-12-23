import KiwiLean.R412.SearchStaticAxisDegree
import KiwiLean.R412.SearchRawOutput
import KiwiLean.R412.SearchStaticAxisRadial
import KiwiLean.R412.SearchStaticAxisSites
/-! ## SearchStaticAcceptedRails -/
section
/-! Read any radial coordinate or marked point of an emitted row by
regenerating its rail and then reading the marked entry. Repeated reads
are charged repeated setup; there is no free geometry callback. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 140000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Stretch.Cone.Run Stretch ForestMeter Markers Spread
-- These are named coordinate arrays, not expressions to unfold while
-- elaborating equality of two finite ordinals.
attribute [local irreducible] rowAxis Shape.rowSteps Shape.ruledAt Shape.siteAt
variable {h n:ℕ} (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
  (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
  (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
def recomputeRadial (e:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n)) :=
  let v:=rowAxis rows o z t base e;let y:=v.1.2.rad x
  (y.1,v.2+y.2+4)
include tag in
theorem recomputeRadial_val (e:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n)) :
    (recomputeRadial rows o z t base e x).1.read=w.feed e x := by
  change ((rowAxis rows o z t base e).1.2.rad x).1.read=
    z.2.key.ruledAt (edgeVal (rowEdge rows)) (clues o z.2) (searchRadius h z.2.key.level.val z.1.val) w.tag e x
  exact (rowAxis_radial rows o z t base e x).trans (congrArg (fun colours=>
    z.2.key.ruledAt (edgeVal (rowEdge rows)) (clues o z.2) (searchRadius h z.2.key.level.val z.1.val) colours e x) (funext tag))
#print axioms recomputeRadial_val
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
