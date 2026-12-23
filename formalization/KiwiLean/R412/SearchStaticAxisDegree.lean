import KiwiLean.R412.SearchStaticAxisRead
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
theorem rowAxis_count (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) :
    (rowAxis rows o z tb base a).1.1=z.2.key.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val
      (fun x=>(readTagAt z.2.key tb base x).1) a := by
  let b:=z.2.key;let xs:=b.points (List.finRange n);let e:=hairProbe rows z.2.pegs o
  let M:=Fintype.card (b.Points (X:=Fin n));let c:=edgeToll M
  let tag:=fun x=>(readTagAt b tb base x).1;let p:=maskBit b a tb base
  let r:=searchRadius h b.level.val z.1.val;let D:=distanceUnit h b.level.val z.1.val
  let db:=buildRail e c xs p r
  have B:=buildRail_spec e c xs (b.points_complete List.mem_finRange) p r
  have he:edgeVal e=b.augmented (edgeVal (rowEdge rows)) (clues o z.2):=hairProbe_actual b _ o rows z.2.pegs (fun _=>rfl)
  have C:db.1.mask=b.maskFrom tag a := by
    refine B.1.trans ?_;apply Finset.filter_congr;intro x _;simp [p,maskBit,tag]
  change (intervalQ D ((deskDist db.1 (.inr (b.ruledFrom a)) (.inr (b.ruledTo a)) ).1)).1=_
  rw [intervalQ_val,show (deskDist db.1 (.inr (b.ruledFrom a)) (.inr (b.ruledTo a))).1= _ from B.2.2 _ _,C,he];rfl
#print axioms rowAxis_count
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
