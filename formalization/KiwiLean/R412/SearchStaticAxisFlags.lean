import KiwiLean.R412.SearchStaticAxisRead
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
theorem rowAxis_ends (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) :
    (rowAxis rows o z tb base a).1.2.left=Sum.inr (z.2.key.ruledFrom a) ∧
    (rowAxis rows o z tb base a).1.2.right=Sum.inr (z.2.key.ruledTo a) ∧ (rowAxis rows o z tb base a).1.2.norm=1000000*extent h:=⟨rfl,rfl,rfl⟩
theorem rowAxis_pair (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) (x y:z.2.key.Points (X:=Fin n)) :
    ((rowAxis rows o z tb base a).1.2.pair x y).1=(z.2.key.augmented (edgeVal (rowEdge rows)) (clues o z.2) x y && decide (z.2.key.active (readTagAt z.2.key tb base x).1 a ∧ z.2.key.active (readTagAt z.2.key tb base y).1 a)) := by
  have G:=hairProbe_actual z.2.key (clues o z.2) o rows z.2.pegs (fun _=>rfl)
  exact congrArg (fun g=>g && decide (z.2.key.active (readTagAt z.2.key tb base x).1 a ∧ z.2.key.active (readTagAt z.2.key tb base y).1 a)) (congrFun (congrFun G x) y)
#print axioms rowAxis_pair
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
