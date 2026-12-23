import KiwiLean.R412.SearchStaticAxisRead
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
theorem rowAxis_site (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells)
    (j:Fin ((rowAxis rows o z tb base a).1.1+1)) :
    ((rowAxis rows o z tb base a).1.2.site j).1=z.2.key.siteAt (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2)
      (searchRadius h z.2.key.level.val z.1.val) (distanceUnit h z.2.key.level.val z.1.val)
      (fun x=>(readTagAt z.2.key tb base x).1) a j.val := by
  let b:=z.2.key;let xs:=b.points (List.finRange n);let e:=hairProbe rows z.2.pegs o;let c:=edgeToll (Fintype.card (b.Points (X:=Fin n)))
  let tag:=fun u=>(readTagAt b tb base u).1;let p:=maskBit b a tb base;let r:=searchRadius h b.level.val z.1.val
  let G:=edgeVal (rowEdge rows);let C0:=clues o z.2;let d:=distanceUnit h b.level.val z.1.val
  let db:=buildRail e c xs p r;have hv:∀x,x∈xs:=b.points_complete List.mem_finRange
  have he:edgeVal e=b.augmented G C0:=hairProbe_actual b C0 o rows z.2.pegs (fun _=>rfl)
  have B:=buildRail_spec e c xs hv p r
  have C:db.1.mask=b.maskFrom tag a:=by refine B.1.trans ?_;apply Finset.filter_congr;intro u _;simp [p,maskBit,tag]
  have g : haloGraph (edgeVal e) db.1.mask r=b.routeGraph G C0 r tag a := by rw [he,C];rfl
  let l:=Sum.inr (α:=Fin n) (b.ruledFrom a);let v:=Sum.inr (α:=Fin n) (b.ruledTo a)
  have span:(deskDist db.1 l v).1=b.routeLength G C0 r tag a:=(B.2.2 v l).trans (congrArg (fun adj=>rank adj v l) g)
  change (railStop e db.1 xs l v d (deskDist db.1 l v).1 j.val).1=_
  have S:=railStop_val e c xs hv p r l v d (deskDist db.1 l v).1 j.val
  change _=Recovery.pathVertex (haloGraph (edgeVal e) db.1.mask r) xs v _ l at S
  rw [span,g] at S;rw [span];exact S
#print axioms rowAxis_site
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
