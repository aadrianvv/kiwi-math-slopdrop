import KiwiLean.R412.SearchStaticAxisFlags
import KiwiLean.R412.SearchStaticAxisDegree
import KiwiLean.R412.SearchStaticAxisRadial
import KiwiLean.R412.SearchStaticAxisSites
set_option autoImplicit false
set_option maxHeartbeats 45000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
def computedView (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) : Σ i,RulerRow (z.2.key.Points (X:=Fin n)) i (distanceUnit h z.2.key.level.val z.1.val) := ⟨(rowAxis rows o z tb base a).1.1,(rowAxis rows o z tb base a).1.2.mean (distanceUnit h z.2.key.level.val z.1.val)⟩
def incumbentView (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) : Σ i,RulerRow (z.2.key.Points (X:=Fin n)) i (distanceUnit h z.2.key.level.val z.1.val) := ⟨_,z.2.key.rowRuler (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val (fun x=>(readTagAt z.2.key tb base x).1) a⟩
def computedCheck (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) := (axisQ (rowAxis rows o z tb base a).1.2 (distanceUnit h z.2.key.level.val z.1.val) (z.2.key.points (List.finRange n))).1
theorem computedCheck_valid (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) : computedCheck rows o z tb base a=true ↔ (computedView rows o z tb base a).2.Valid := axisQ_true (rowAxis rows o z tb base a).1.2 (distanceUnit h z.2.key.level.val z.1.val) (z.2.key.points (List.finRange n)) (z.2.key.points_complete List.mem_finRange)
#print axioms computedCheck_valid
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
