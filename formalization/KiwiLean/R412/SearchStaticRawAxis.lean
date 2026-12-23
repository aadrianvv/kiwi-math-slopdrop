import KiwiLean.R412.SearchStaticAxisViewJoin
set_option autoImplicit false
set_option maxHeartbeats 45000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
theorem rowAxis_check (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) :
    (axisQ (rowAxis rows o z tb base a).1.2 (distanceUnit h z.2.key.level.val z.1.val) (z.2.key.points (List.finRange n))).1=true ↔ (z.2.key.rowRuler (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val (fun x=>(readTagAt z.2.key tb base x).1) a).Valid := checkedView rows o z tb base a
#print axioms rowAxis_check
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
