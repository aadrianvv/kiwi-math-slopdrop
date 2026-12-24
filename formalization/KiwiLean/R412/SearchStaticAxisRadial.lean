import KiwiLean.R412.SearchStaticAxisRead
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
theorem rowAxis_radial (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n)) :
    ((rowAxis rows o z tb base a).1.2.rad x).1.read=
    z.2.key.ruledAt (edgeVal (rowEdge rows)) (clues o z.2) (searchRadius h z.2.key.level.val z.1.val) (fun u=>(readTagAt z.2.key tb base u).1) a x := by
  let b:=z.2.key;let xs:=b.points (List.finRange n);let e:=hairProbe rows z.2.pegs o;let c:=edgeToll (Fintype.card (b.Points (X:=Fin n)))
  let tag:=fun u=>(readTagAt b tb base u).1;let p:=maskBit b a tb base;let r:=searchRadius h b.level.val z.1.val
  let db:=buildRail e c xs p r;have hv:∀x,x∈xs:=b.points_complete List.mem_finRange
  have he:edgeVal e=b.augmented (edgeVal (rowEdge rows)) (clues o z.2):=hairProbe_actual b _ o rows z.2.pegs (fun _=>rfl)
  have C:db.1.mask=b.maskFrom tag a:=by refine (buildRail_spec e c xs hv p r).1.trans ?_;apply Finset.filter_congr;intro u _;simp [p,maskBit,tag]
  change (railHalf db.1 (.inr (b.ruledFrom a)) (.inr (b.ruledTo a)) x).1.read=_
  have V:=railHalf_read e c xs hv p r (Sum.inr (b.ruledFrom a)) (Sum.inr (b.ruledTo a)) x
  change _=((haloTable (edgeVal e) db.1.mask r _ _ _:ℚ)+_-_)/2 at V;rw [C,he] at V;exact V
#print axioms rowAxis_radial
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
