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
include tag in
theorem recordedDegree (e:z.2.key.Cells) :
    (rowAxis rows o z t base e).1.1=z.2.key.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag e :=
  (rowAxis_count rows o z t base e).trans (congrArg (fun colours=>
    z.2.key.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val colours e) (funext tag))
#print axioms recordedDegree
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
