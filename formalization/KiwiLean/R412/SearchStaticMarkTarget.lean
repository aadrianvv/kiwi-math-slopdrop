import KiwiLean.R412.SearchStaticRailOrdinal
import KiwiLean.R412.SearchStaticAxisSites
/-! Observe both sides at a plain natural index before any transport of
dependent orbit-of-a-ruler records. -/
set_option autoImplicit false
set_option maxHeartbeats 45000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Stretch.Cone.Run Stretch ForestMeter Markers Spread
variable {h n:ℕ} (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
def markLocation (f:z.2.key.Points (X:=Fin n)→z.2.key.Palette) (e:z.2.key.Cells) (j:ℕ) :=
  z.2.key.siteAt (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2)
    (searchRadius h z.2.key.level.val z.1.val) (distanceUnit h z.2.key.level.val z.1.val) f e j
theorem markLocation_index (t:TagTable z.2.key n) (base:z.2.key.Palette) (e:z.2.key.Cells)
    (j:Fin ((rowAxis rows o z t base e).1.1+1)):
    ((rowAxis rows o z t base e).1.2.site j).1=markLocation rows o z (fun x=>(readTagAt z.2.key t base x).1) e j.val :=
  rowAxis_site rows o z t base e j
theorem markLocation_target (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (j:w.Pins) : w.rowMark j=markLocation rows o z w.tag j.1 j.2.val := rfl
#print axioms markLocation_index
#print axioms markLocation_target
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
